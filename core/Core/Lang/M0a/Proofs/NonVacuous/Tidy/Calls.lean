module

public import Core.Lang.M0a.Proofs.NonVacuous.Tidy.First
public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Flow
public import Core.Lang.M0a.Proofs.Image.Taint.Walked

/-
  Legs of the list of a run on S that fail by a call of the first thread: a message on a channel the text does not
  declare and whose protocol has no step, the end of a thread that holds a lock, the end of a thread that has a secret
  in a register, a question that depends on a secret.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

local macro "rows" T:term : tactic => `(tactic| (unfold rowsOfText; rw [Speaks.lines $T]; rfl))
local macro "said" T:term : tactic => `(tactic| (unfold Decl.ofText; dsimp only; rw [Speaks.lines $T]; rfl))
local macro "tidied" T:term : tactic => `(tactic|
  exact Speaks.tidied $T (by rows $T) (Nat.le_of_ble_eq_true rfl) (by said $T))

section hot

variable {tr : S.STrace} {img : S.SImage} {i a : Nat} {s : S.SState} {t : S.Thread} {d q : S.GReg}

/-- Register `q` of the first thread holds data of the first label at step `i`. -/
def Hot (tr : S.STrace) (img : S.SImage) (i : Nat) (q : S.GReg) : Prop :=
  ((tr.taint img i).reg 0 q).testBit 0 = true

theorem Hot.keep (H : Hot tr img i q) (h : tr[i]? = some (s, .exec 0 a)) (ht : s.threads 0 = some t) {w : Nat}
    (hc : img.code a = some (.movRI d w)) (hq : q ≠ d) : Hot tr img (i + 1) q := by
  unfold Hot
  rw [OnS.taint_succ h, taint_move ht hc hq]
  exact H

theorem Hot.copy {r : S.GReg} (H : Hot tr img i r) (h : tr[i]? = some (s, .exec 0 a)) (ht : s.threads 0 = some t)
    (hc : img.code a = some (.movRR d r)) : Hot tr img (i + 1) d := by
  unfold Hot
  rw [OnS.taint_succ h]
  show ((S.Taint.step0 img _ (s, .exec 0 a)).reg 0 d).testBit 0 = true
  unfold S.Taint.step0
  dsimp only
  rw [ht, hc]
  dsimp only
  rw [if_pos ⟨rfl, rfl⟩, Nat.testBit_or, show ((tr.taint img i).reg 0 r).testBit 0 = true from H]
  rfl

theorem taint_fence {τ : S.Taint} (ht : s.threads 0 = some t) (hc : img.code a = some .mfence) :
    (S.Taint.step img τ (s, .exec 0 a)).reg 0 q = τ.reg 0 q := by
  show (S.Taint.step0 img τ (s, .exec 0 a)).reg 0 q = _
  unfold S.Taint.step0
  dsimp only
  rw [ht, hc]

theorem Hot.fence (H : Hot tr img i q) (h : tr[i]? = some (s, .exec 0 a)) (ht : s.threads 0 = some t)
    (hc : img.code a = some .mfence) : Hot tr img (i + 1) q := by
  unfold Hot
  rw [OnS.taint_succ h, taint_fence ht hc]
  exact H

/-- The answer to a question of the first label. -/
theorem hot_answer {n r u : Nat} {as : List Nat} {ps : List S.Pending} (h : tr[i]? = some (s, .call 0 n as r ps))
    (hi : img.io.input n as = some u) (hl : (img.decl.qlabel u).testBit 0 = true) : Hot tr img (i + 1) .rax := by
  unfold Hot
  rw [OnS.taint_succ h]
  show ((S.Taint.step0 img _ (s, .call 0 n as r ps)).reg 0 .rax).testBit 0 = true
  unfold S.Taint.step0
  dsimp only
  rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, hi, Option.map_some, Option.getD_some]
  simp only [Nat.testBit_or, hl, Bool.true_or]

/-- The labels at a step do not see what follows. -/
theorem taint_front {tr' : S.STrace} (h : tr.length = i) : (tr ++ tr').taint img tr.length = tr.taint img i := by
  subst h
  unfold S.STrace.taint
  rw [List.take_append_of_le_length (Nat.le_refl _)]

theorem Hot.dark (H : Hot tr img i q) (h : (tr.taint img i).reg 0 q % 2 ^ 64 = 0) : False := by
  have h1 : ((tr.taint img i).reg 0 q).testBit 0 = true := H
  rw [Nat.testBit_zero, decide_eq_true_iff,
    Nat.mod_eq_zero_of_dvd ((dvd_pow_self 2 (Nat.succ_ne_zero 63)).trans (Nat.dvd_of_mod_eq_zero h))] at h1
  cases h1

/-- The arguments of a call hold what each of them holds. -/
theorem Hot.asked (H : Hot tr img i .rdi) (h : S.LFlows ((tr.taint img i).args 0) 0) : False := by
  have h1 : ((tr.taint img i).args 0).testBit 0 = true := by
    unfold S.Taint.args
    simp only [List.foldl_cons, List.foldl_nil, Nat.testBit_or,
      show ((tr.taint img i).reg 0 .rdi).testBit 0 = true from H, Bool.or_true, Bool.true_or]
  rw [← show (tr.taint img i).args 0 &&& 0 = _ from h, Nat.and_zero, Nat.zero_testBit] at h1
  cases h1

end hot

theorem contract_input (p : String) : (contractOf p).io.input = S.genericContract.io.input := by
  unfold contractOf
  match osOfText p with
  | 0 | 1 | _ + 2 => rfl

theorem image_takes (p : String) (n : Nat) (args : List Nat) :
    (stage.simage p).io.input n args = S.genericContract.io.input n args :=
  congrFun (congrFun (contract_input p) _) _

theorem image_says (p : String) (n : Nat) (args : List Nat) :
    (stage.simage p).io.output n args = S.genericContract.io.output n args :=
  congrFun (congrFun (contract_output p) _) _

/-- A message on a channel the text does not declare, and whose protocol allows none. -/
def sendDecls : List DeclLine := [.protocol 0 []]
def sendTree : KCode := .atom (.send 0 0 0) .done

theorem send_named : namedOk sendDecls sendTree = true := rfl

theorem send_walk : Sees sendTree 22 (fun _ ms => ms[21]?) (some (.call 0 1 [0, 0, 0, 0, 0, 0] 0 [], none)) := rfl

theorem walks_none {st : Nat} : ∀ {l : List Nat}, S.walks [] st l = true → l = []
  | [], _ => rfl
  | _ :: _, h => by cases h

theorem send_runs {p : String} (T : Speaks sendDecls sendTree p) : TidyRefuted 19 ∧ TidyRefuted 20 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees send_walk
  obtain ⟨s₁, _, h3, -⟩ := M.at h2
  refine ⟨.of_inner (by tidied T) H M fun h => ?_, .of_inner (by tidied T) H M fun h => ?_⟩
  · have hd : (stage.simage p).decl.protocol 0 = some [] := by
      show (Decl.ofText p).protocol 0 = _
      said T
    have h4 := walks_none (((show S.ProtocolsKept _ _ from h) 0 [] hd).1 0 22 (.inl rfl) (M.calm _ _))
    have h5 : 0 ∈ S.sentKinds tr (stage.simage p) 0 0 22 := by
      refine List.mem_filterMap.mpr ⟨21, List.mem_range.mpr (by omega), ?_⟩
      rw [Nat.zero_add, h3]
      dsimp only
      rw [image_output]
      rfl
    rw [h4] at h5
    cases h5
  · have hd : (stage.simage p).decl.channel 0 = none := by
      show channelOfText p 0 = _
      unfold channelOfText
      rw [T.lines]
      rfl
    have h4 := (show S.ReachKept _ _ from h).1 21 0 0 _ _ ⟨_, _, _, _, _, h3, image_output p _⟩
    rw [hd] at h4
    cases h4

/-- A question whose answer has the first label, and what comes of it: the text ends with it in a register, or asks
    another question with it. -/
def tellDecls : List DeclLine := [.label 0 1]
def quitTree : KCode := .atom (.take 0 1) .done
def nosyTree : KCode := .atom (.take 0 1) <| .atom (.take 2 0) .done

theorem quit_named : namedOk tellDecls quitTree = true := rfl
theorem nosy_named : namedOk tellDecls nosyTree = true := rfl

/-- The steps behind the first `n` of a run. -/
def Foot.tail (n : Nat) (ms : List Foot) : List S.SEv := (ms.drop n).map Prod.fst

theorem Trodden.behind {img : S.SImage} {tr : S.STrace} {ms : List Foot} (h : Trodden img tr ms) {n i : Nat}
    {l : List S.SEv} {e : S.SEv} (hl : Foot.tail n ms = l) (hi : l[i]? = some e) :
    ∃ s t, tr[n + i]? = some (s, e) ∧ s.threads 0 = some t := by
  subst hl
  rw [Foot.tail, List.getElem?_map, List.getElem?_drop] at hi
  obtain ⟨⟨e', o⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hi
  cases h2
  exact h.at h1

theorem nosy_walk : Sees nosyTree 28 (fun _ ms => Foot.tail 21 ms) [.call 0 9 [0, 0, 1, 0, 0, 0] 1 [], .exec 0 22,
    .exec 0 23, .exec 0 24, .exec 0 25, .exec 0 26, .call 0 9 [1, 0, 1, 0, 0, 0] 1 []] := rfl

theorem told_label {p : String} {k : KCode} (T : Speaks tellDecls k p) :
    ((stage.simage p).decl.qlabel 0).testBit 0 = true := by
  have h : (stage.simage p).decl.qlabel 0 = 1 := by
    show labelOfText p 0 = _
    unfold labelOfText channelOfText
    rw [T.lines]
    rfl
  rw [h]
  rfl

theorem quit_walk : Sees quitTree 27 (fun u ms => (Foot.tail 21 ms, ms.length, u.rip, u.reg .rax))
    ([.call 0 9 [0, 0, 1, 0, 0, 0] 1 [], .exec 0 22, .exec 0 23, .exec 0 24, .exec 0 25, .exec 0 26], 27, 27, 4) := rfl

/-- The end of the first thread, for the legs that speak of it. -/
theorem ends_last {tr : S.STrace} {s s' : S.SState} {t u : S.Thread} {as : List Nat} (ht : s.threads 0 = some t)
    (hd : t.done = false) (hu : s'.threads 0 = some u) (hd' : u.done = true) :
    S.STrace.endsEnd (tr ++ [(s, .call 0 4 as 0 [])]) s' tr.length 0 :=
  .inl ⟨0, 4, as, 0, [], s, List.getElem?_concat_length .., by rw [ht]; exact congrArg some hd,
    by rw [List.length_append]; rfl, by rw [hu]; exact congrArg some hd'⟩

theorem quit_run {p : String} (T : Speaks tellDecls quitTree p) : TidyRefuted 7 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees quit_walk
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  obtain ⟨hl, h3⟩ := Prod.mk.inj h3
  obtain ⟨hr, hx⟩ := Prod.mk.inj h3
  have hc := (T.at_line (a := 27) (i := .syscall) (o := none) rfl).1
  rw [← hr] at hc
  obtain ⟨s', u', M', R, hu, hd⟩ := H.leaves hc hx
  have N := M.append M'
  obtain ⟨s1, t1, g1, f1⟩ := M.behind h2 (i := 0) rfl
  obtain ⟨s2, t2, g2, f2⟩ := M.behind h2 (i := 1) rfl
  obtain ⟨s3, t3, g3, f3⟩ := M.behind h2 (i := 2) rfl
  obtain ⟨s4, t4, g4, f4⟩ := M.behind h2 (i := 3) rfl
  obtain ⟨s5, t5, g5, f5⟩ := M.behind h2 (i := 4) rfl
  obtain ⟨s6, t6, g6, f6⟩ := M.behind h2 (i := 5) rfl
  have k1 := hot_answer g1 (image_takes p _ _) (told_label T)
  have k2 := k1.copy g2 f2 (T.at_line (a := 22) rfl).1
  have k3 := k2.keep g3 f3 (T.at_line (a := 23) rfl).1 nofun
  have k4 := k3.keep g4 f4 (T.at_line (a := 24) rfl).1 nofun
  have k5 := k4.keep g5 f5 (T.at_line (a := 25) rfl).1 nofun
  have k6 := k5.keep g6 f6 (T.at_line (a := 26) rfl).1 nofun
  have hn : tr.length = 27 := M.length.trans hl
  refine .of_run (by tidied T) R (inner_keeps N.inner) fun h => k6.dark ?_
  have h3 := ((show S.Erasure _ _ _ from h).2.2.1 tr.length s 0 4 _ 0 [] (List.getElem?_concat_length ..)
    (.inr (ends_last H.first H.runs hu hd))).1 .rbx
  rw [taint_front hn] at h3
  exact h3

/-- A thread that ends with a lock. -/
def keepTree : KCode := .atom (.more (.lock 1 1) rfl) .done

theorem keep_named : namedOk idleDecls keepTree = true := rfl

theorem keep_walk : Sees keepTree 30 (fun u ms => (marksAt 0 ms, ms.length, u.rip, u.reg .rax))
    ([(24, .acquire 1 1)], 30, 30, 4) := rfl

theorem keep_run {p : String} (T : Speaks idleDecls keepTree p) : TidyRefuted 6 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees keep_walk
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  obtain ⟨hl, h3⟩ := Prod.mk.inj h3
  obtain ⟨hr, hx⟩ := Prod.mk.inj h3
  obtain ⟨hc, hm⟩ := T.at_line (a := 30) (i := .syscall) (o := none) rfl
  rw [← hr] at hc hm
  obtain ⟨s', u', M', R, hu, hd⟩ := H.leaves hc hx
  rw [hm] at M'
  have N := M.append M'
  have hn : tr.length = 30 := M.length.trans hl
  have e : tr.op (stage.simage p) 24 = some (.acquire 1 1) := M.has (by rw [h2]; exact .head _)
  have e' : S.STrace.op (tr ++ [(s, .call 0 4 u.args 0 [])]) (stage.simage p) 24 = some (.acquire 1 1) := by
    rw [op_local, List.getElem?_append_left (by omega), ← op_local]
    exact e
  refine .of_run (by tidied T) R (inner_keeps N.inner) fun h => ?_
  refine (show S.NoLeak _ _ _ from h).2 tr.length 0 (.inr (.inl (ends_last H.first H.runs hu hd))) 1 24 1
    ⟨by omega, N.thread e', e', N.calm _ _, fun i h3 h4 _ h5 => ?_⟩
  rw [op_local, List.getElem?_append_left h4, ← op_local] at h5
  have h6 := M.only h5
  rw [h2] at h6
  cases List.mem_singleton.mp h6

theorem nosy_run {p : String} (T : Speaks tellDecls nosyTree p) : TidyRefuted 9 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees nosy_walk
  obtain ⟨s1, t1, g1, f1⟩ := M.behind h2 (i := 0) rfl
  obtain ⟨s2, t2, g2, f2⟩ := M.behind h2 (i := 1) rfl
  obtain ⟨s3, t3, g3, f3⟩ := M.behind h2 (i := 2) rfl
  obtain ⟨s4, t4, g4, f4⟩ := M.behind h2 (i := 3) rfl
  obtain ⟨s5, t5, g5, f5⟩ := M.behind h2 (i := 4) rfl
  obtain ⟨s6, t6, g6, f6⟩ := M.behind h2 (i := 5) rfl
  obtain ⟨s7, t7, g7, f7⟩ := M.behind h2 (i := 6) rfl
  have k1 := hot_answer g1 (image_takes p _ _) (told_label T)
  have k2 := k1.copy g2 f2 (T.at_line (a := 22) rfl).1
  have k3 := k2.copy g3 f3 (T.at_line (a := 23) rfl).1
  have k4 := k3.keep g4 f4 (T.at_line (a := 24) rfl).1 nofun
  have k5 := k4.keep g5 f5 (T.at_line (a := 25) rfl).1 nofun
  have k6 := k5.keep g6 f6 (T.at_line (a := 26) rfl).1 nofun
  exact .of_inner (by tidied T) H M fun h =>
    k6.asked ((show S.NoDownFlow _ _ from h).1.2.1 27 _ 0 9 _ 1 [] g7 (by rw [image_says]; rfl))

end Gabbro.Core.Lang.M0a
