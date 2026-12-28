module

public import Core.Lang.M0a.Proofs.NonVacuous.Tidy.Calls

/-
  Legs of the list of a run on S that fail by what the first thread does with an answer: it stores a secret one in a
  region for public data, and it asks with one after a newer answer to the same question came.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

local macro "rows" T:term : tactic => `(tactic| (unfold rowsOfText; rw [Speaks.lines $T]; rfl))
local macro "said" T:term : tactic => `(tactic| (unfold Decl.ofText; dsimp only; rw [Speaks.lines $T]; rfl))
local macro "tidied" T:term : tactic => `(tactic|
  exact Speaks.tidied $T (by rows $T) (Nat.le_of_ble_eq_true rfl) (by said $T))

section old

variable {tr : S.STrace} {img : S.SImage} {i a j : Nat} {s : S.SState} {t : S.Thread} {d q : S.GReg}

/-- Register `q` of the first thread holds the answer to question `0` that came at step `j`, and the newest one came at
    step `n`. -/
structure Old (tr : S.STrace) (img : S.SImage) (i : Nat) (q : S.GReg) (j : Nat) (n : Option Nat) : Prop where
  holds : (0, j) ∈ (tr.taint img i).ans 0 q
  newest : (tr.taint img i).taken 0 0 = n

theorem Old.keep {n : Option Nat} (H : Old tr img i q j n) (h : tr[i]? = some (s, .exec 0 a))
    (ht : s.threads 0 = some t) {w : Nat} (hc : img.code a = some (.movRI d w)) (hq : q ≠ d) :
    Old tr img (i + 1) q j n := by
  constructor <;> rw [OnS.taint_succ h]
  · show (0, j) ∈ (S.Taint.step0 img _ (s, .exec 0 a)).ans 0 q
    unfold S.Taint.step0
    dsimp only
    rw [ht, hc]
    dsimp only
    rw [if_neg fun h => hq h.2]
    exact H.holds
  · show (S.Taint.step0 img _ (s, .exec 0 a)).taken 0 0 = n
    unfold S.Taint.step0
    dsimp only
    rw [ht, hc]
    exact H.newest

theorem Old.copy {n : Option Nat} {r : S.GReg} (H : Old tr img i r j n) (h : tr[i]? = some (s, .exec 0 a))
    (ht : s.threads 0 = some t) (hc : img.code a = some (.movRR d r)) : Old tr img (i + 1) d j n := by
  constructor <;> rw [OnS.taint_succ h]
  · show (0, j) ∈ (S.Taint.step0 img _ (s, .exec 0 a)).ans 0 d
    unfold S.Taint.step0
    dsimp only
    rw [ht, hc]
    dsimp only
    rw [if_pos ⟨rfl, rfl⟩]
    exact List.mem_append.mpr (.inl H.holds)
  · show (S.Taint.step0 img _ (s, .exec 0 a)).taken 0 0 = n
    unfold S.Taint.step0
    dsimp only
    rw [ht, hc]
    exact H.newest

theorem Old.other {n : Option Nat} {r : S.GReg} (H : Old tr img i q j n) (h : tr[i]? = some (s, .exec 0 a))
    (ht : s.threads 0 = some t) (hc : img.code a = some (.movRR d r)) (hq : q ≠ d) : Old tr img (i + 1) q j n := by
  constructor <;> rw [OnS.taint_succ h]
  · show (0, j) ∈ (S.Taint.step0 img _ (s, .exec 0 a)).ans 0 q
    unfold S.Taint.step0
    dsimp only
    rw [ht, hc]
    dsimp only
    rw [if_neg fun h => hq h.2]
    exact H.holds
  · show (S.Taint.step0 img _ (s, .exec 0 a)).taken 0 0 = n
    unfold S.Taint.step0
    dsimp only
    rw [ht, hc]
    exact H.newest

/-- The labels count the steps. -/
theorem taint_now (tr : S.STrace) (img : S.SImage) : ∀ i, i ≤ tr.length → (tr.taint img i).now = i
  | 0, _ => rfl
  | i + 1, h => by
    rw [OnS.taint_succ (List.getElem?_eq_getElem h)]
    exact congrArg (· + 1) (taint_now tr img i (Nat.le_of_lt h))

theorem took {n r : Nat} {as : List Nat} {ps : List S.Pending} (h : tr[i]? = some (s, .call 0 n as r ps))
    (hi : img.io.input n as = some 0) : (tr.taint img (i + 1)).taken 0 0 = some i := by
  rw [OnS.taint_succ h]
  show (S.Taint.step0 img _ (s, .call 0 n as r ps)).taken 0 0 = _
  unfold S.Taint.step0
  dsimp only
  rw [if_pos ⟨rfl, hi⟩, taint_now tr img i (Nat.le_of_lt (List.getElem?_eq_some_iff.mp h).1)]

/-- An answer is the newest one when it comes. -/
theorem old_answer {n r : Nat} {as : List Nat} {ps : List S.Pending} (h : tr[i]? = some (s, .call 0 n as r ps))
    (hi : img.io.input n as = some 0) : Old tr img (i + 1) .rax i (some i) := by
  refine ⟨?_, took h hi⟩
  rw [OnS.taint_succ h]
  show _ ∈ (S.Taint.step0 img _ (s, .call 0 n as r ps)).ans 0 .rax
  unfold S.Taint.step0
  dsimp only
  rw [if_pos ⟨rfl, rfl⟩, hi]
  refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl ?_)))))
  show (0, i) ∈ [(0, (tr.taint img i).now)]
  rw [taint_now tr img i (Nat.le_of_lt (List.getElem?_eq_some_iff.mp h).1)]
  exact .head _

/-- A newer one comes. -/
theorem Old.newer {m : Option Nat} {n r : Nat} {as : List Nat} {ps : List S.Pending} (H : Old tr img i .rbx j m)
    (h : tr[i]? = some (s, .call 0 n as r ps)) (ht : s.threads 0 = some t) (hi : img.io.input n as = some 0)
    (hk : img.io.keeps .rbx = true) : Old tr img (i + 1) .rbx j (some i) := by
  refine ⟨?_, took h hi⟩
  rw [OnS.taint_succ h]
  show _ ∈ (S.Taint.step0 img _ (s, .call 0 n as r ps)).ans 0 .rbx
  unfold S.Taint.step0
  dsimp only
  rw [if_neg (fun h => Bool.noConfusion h.2), if_neg nofun, if_neg nofun, if_neg (by
    rw [ht, hk]
    rintro (⟨-, h⟩ | h) <;> cases h)]
  exact H.holds

end old

/-- Two answers to one question, and another question with the first. -/
def staleTree : KCode := .atom (.take 0 1) <| .atom (.take 2 1) <| .atom (.take 3 0) .done

theorem stale_named : namedOk idleDecls staleTree = true := rfl

theorem stale_walk : Sees staleTree 34 (fun _ ms => Foot.tail 21 ms) [.call 0 9 [0, 0, 1, 0, 0, 0] 1 [], .exec 0 22,
    .exec 0 23, .exec 0 24, .exec 0 25, .exec 0 26, .call 0 9 [0, 0, 1, 0, 0, 0] 1 [], .exec 0 28, .exec 0 29,
    .exec 0 30, .exec 0 31, .exec 0 32, .call 0 9 [1, 0, 1, 0, 0, 0] 1 []] := rfl

theorem contract_keeps (p : String) : (contractOf p).io.keeps = S.genericContract.io.keeps := by
  unfold contractOf
  match osOfText p with
  | 0 | 1 | _ + 2 => rfl

theorem stale_run {p : String} (T : Speaks idleDecls staleTree p) : TidyRefuted 26 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees stale_walk
  obtain ⟨s1, t1, g1, f1⟩ := M.behind h2 (i := 0) rfl
  obtain ⟨s2, t2, g2, f2⟩ := M.behind h2 (i := 1) rfl
  obtain ⟨s3, t3, g3, f3⟩ := M.behind h2 (i := 2) rfl
  obtain ⟨s4, t4, g4, f4⟩ := M.behind h2 (i := 3) rfl
  obtain ⟨s5, t5, g5, f5⟩ := M.behind h2 (i := 4) rfl
  obtain ⟨s6, t6, g6, f6⟩ := M.behind h2 (i := 5) rfl
  obtain ⟨s7, t7, g7, f7⟩ := M.behind h2 (i := 6) rfl
  obtain ⟨s8, t8, g8, f8⟩ := M.behind h2 (i := 7) rfl
  obtain ⟨s9, t9, g9, f9⟩ := M.behind h2 (i := 8) rfl
  obtain ⟨sa, ta, ga, fa⟩ := M.behind h2 (i := 9) rfl
  obtain ⟨sb, tb, gb, fb⟩ := M.behind h2 (i := 10) rfl
  obtain ⟨sc, tc, gc, fc⟩ := M.behind h2 (i := 11) rfl
  obtain ⟨sd, td, gd, fd⟩ := M.behind h2 (i := 12) rfl
  have k1 := old_answer g1 (image_takes p _ _)
  have k2 := k1.copy g2 f2 (T.at_line (a := 22) rfl).1
  have k3 := k2.other g3 f3 (T.at_line (a := 23) rfl).1 nofun
  have k4 := k3.keep g4 f4 (T.at_line (a := 24) rfl).1 nofun
  have k5 := k4.keep g5 f5 (T.at_line (a := 25) rfl).1 nofun
  have k6 := k5.keep g6 f6 (T.at_line (a := 26) rfl).1 nofun
  have k7 := k6.newer g7 f7 (image_takes p _ _) (congrFun (contract_keeps p) _)
  have k8 := k7.other g8 f8 (T.at_line (a := 28) rfl).1 nofun
  have k9 := k8.copy g9 f9 (T.at_line (a := 29) rfl).1
  have ka := k9.keep ga fa (T.at_line (a := 30) rfl).1 nofun
  have kb := ka.keep gb fb (T.at_line (a := 31) rfl).1 nofun
  have kc := kb.keep gc fc (T.at_line (a := 32) rfl).1 nofun
  have thr : ∀ i k, tr.thread i = some k → k = 0 := fun i k h => by
    unfold S.STrace.thread at h
    obtain ⟨⟨st, e⟩, h3, h4⟩ := Option.bind_eq_some_iff.mp h
    have h5 := M.plain _ (List.mem_of_getElem? h3)
    cases e with
    | exec k' _ => cases k' with
      | zero => exact (Option.some.inj h4).symm
      | succ => cases h5
    | call k' _ _ _ _ => cases k' with
      | zero => exact (Option.some.inj h4).symm
      | succ => cases h5
    | drain => cases h4
    | _ => cases h5
  refine .of_inner (by tidied T) H M fun h => ?_
  obtain ⟨k', h3, h4⟩ := ((show S.AnswersCurrent _ _ from h) 33 0 (by
    unfold S.STrace.thread
    rw [gd]
    rfl) 0 21 (by
    rw [gd]
    refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inl ?_)))
    refine List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨.rdi, .tail _ (.head _), kc.holds⟩)))).resolve_right
      (newest_only T.lines rfl 0)
  obtain rfl := thr _ _ h3
  cases h4.symm.trans kc.newest

/-- The place of a lock is made; then a secret answer goes there. -/
def spillTree : KCode := .atom (.more (.allocL 1 2 0 0 0 1) rfl) <| .atom (.take 0 1) <| .atom (.store 1 3 0) <|
  .atom (.more (.lock 1 1) rfl) .done

theorem spill_named : namedOk tellDecls spillTree = true := rfl

theorem spill_walk : Sees spillTree 39 (fun u ms => (marksAt 0 ms, Foot.tail 36 ms, ms.length, u.rip,
      u.addr ⟨.rax, 0⟩))
    ([(27, .alloc roomAt 8 0 0 1 (S.layoutBytes 8)), (28, .shared)], [.call 0 9 [0, 0, 1, 0, 0, 0] 1 [], .exec 0 36,
      .exec 0 37, .exec 0 38], 40, 39, roomAt) := rfl

theorem spill_run {p : String} (T : Speaks tellDecls spillTree p) : TidyRefuted 25 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees spill_walk
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  obtain ⟨h4, h3⟩ := Prod.mk.inj h3
  obtain ⟨hl, h3⟩ := Prod.mk.inj h3
  obtain ⟨hr, hx⟩ := Prod.mk.inj h3
  replace h2 : marksAt 0 ms = _ := h2
  obtain ⟨s1, t1, g1, f1⟩ := M.behind h4 (i := 0) rfl
  obtain ⟨s2, t2, g2, f2⟩ := M.behind h4 (i := 1) rfl
  obtain ⟨s3, t3, g3, f3⟩ := M.behind h4 (i := 2) rfl
  obtain ⟨s4, t4, g4, f4⟩ := M.behind h4 (i := 3) rfl
  have k1 := hot_answer g1 (image_takes p _ _) (told_label T)
  have k2 := k1.copy g2 f2 (T.at_line (a := 36) rfl).1
  have k3 := k2.keep g3 f3 (T.at_line (a := 37) rfl).1 nofun
  have k4 := k3.copy g4 f4 (T.at_line (a := 38) rfl).1
  obtain ⟨hc, hm⟩ := T.at_line (a := 39) (i := .store ⟨.rax, 0⟩ .rcx) (o := some .shared) rfl
  rw [← hr] at hc hm
  obtain ⟨s', s'', M', H'⟩ := H.stores hc rfl (by rw [hx]; rfl)
  have hn : tr.length = 40 := M.length.trans hl
  have N := M.append M'
  rw [hm] at N
  generalize hy : tr ++ _ = tr' at H' N
  have fr : ∀ i, i < 40 → tr'[i]? = tr[i]? := fun i hi => by
    rw [← hy, List.getElem?_append_left (by omega)]
  have e0 : tr'[40]? = some (s, .exec 0 u.rip) := by
    rw [← hy, List.getElem?_append_right (by omega), hn]
    rfl
  have e1 : tr'.op (stage.simage p) 27 = some (.alloc roomAt 8 0 0 1 (S.layoutBytes 8)) := by
    rw [op_local, fr _ (by omega), ← op_local]
    exact M.has (by rw [h2]; exact .head _)
  have e2 : tr'.op (stage.simage p) 40 = some .shared := by
    rw [op_exec e0 H.first, hm]
    rfl
  have ha : tr'.access (stage.simage p) 40 = some ⟨0, roomAt, true, u.reg .rcx, false, false⟩ := by
    unfold S.STrace.access
    rw [e0]
    dsimp only
    rw [H.first, Option.bind_some, hc]
    dsimp only
    rw [hm, hx]
    rfl
  have hends : ∀ f a, ¬ S.EndsRegion tr' (stage.simage p) f a := fun f a hf => by
    have : ∃ x, tr'.op (stage.simage p) f = some x ∧ ((∃ r, x = .finishRegion a r) ∨ x = .revoke a ∨
        x = .finishPrivate a) := by
      rcases hf with ⟨r, h⟩ | h | h
      · exact ⟨_, h, .inl ⟨r, rfl⟩⟩
      · exact ⟨_, h, .inr (.inl rfl)⟩
      · exact ⟨_, h, .inr (.inr rfl)⟩
    obtain ⟨x, h5, h6⟩ := this
    by_cases hf : f < 40
    · rw [op_local, fr _ hf, ← op_local] at h5
      have h7 := M.only h5
      rw [h2] at h7
      rcases List.mem_cons.mp h7 with h7 | h7
      · cases h7
        rcases h6 with ⟨_, h6⟩ | h6 | h6 <;> cases h6
      · cases List.mem_singleton.mp h7
        rcases h6 with ⟨_, h6⟩ | h6 | h6 <;> cases h6
    · have h7 := N.op f
      rw [h5, List.getElem?_append_right (by omega), hl] at h7
      generalize f - 40 = g at h7
      match g, h7 with
      | 0, h7 =>
        cases h7
        rcases h6 with ⟨_, h6⟩ | h6 | h6 <;> cases h6
      | 1, h7 => cases h7
      | _ + 2, h7 => cases h7
  refine .of_inner (by tidied T) H' N fun h => ?_
  have h5 := (show S.StoresWithinLabel _ _ from h).1 40 _ ha rfl 27 roomAt 8 0 ⟨_, _, _, e1⟩ (Nat.le_refl _)
    (Nat.le_refl _) ⟨_, _, _, ⟨_, _, _, e1⟩, .po (by omega) (N.thread e1) (N.thread e2) (N.calm _ _), N.calm _ _,
      fun f _ hf => absurd hf (hends f _)⟩
  have h6 : (tr'.writeLabel (stage.simage p) 40).testBit 0 = true := by
    unfold S.STrace.writeLabel
    rw [e0]
    dsimp only
    rw [H.first, hc]
    dsimp only
    rw [← hy, ← hn, taint_front rfl, Nat.testBit_or, Nat.testBit_or, hn,
      show ((tr.taint (stage.simage p) 40).reg 0 .rcx).testBit 0 = true from k4]
    rfl
  rw [← show _ &&& 0 = tr'.writeLabel (stage.simage p) 40 from h5, Nat.and_zero, Nat.zero_testBit] at h6
  cases h6

end Gabbro.Core.Lang.M0a
