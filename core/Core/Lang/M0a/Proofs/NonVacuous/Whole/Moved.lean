module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Text

/-
  On hardware without row 24 an undeclared party sets the address and a register of a running thread, without a fault
  of the processor (`On.pull`). So the small text makes a call no contract knows, acts in two ways though it declares
  that it acts in one, and does what it does on no hardware with the row.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section pull

variable {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {t : S.Thread} {a : Nat}

/-- The thread at another address, with another value in register `r`. -/
def pulled (t : S.Thread) (r : S.GReg) (v a : Nat) : S.Thread := S.Thread.set { t with rip := a } r v

theorem On.pull (U : On s t a) (r : S.GReg) {v b : Nat} (hv : v < 2 ^ 64) (hh : hw.noUndeclaredAccess = false)
    {tr : S.STrace} {s' : S.SState} (h : S.SRun img os hw (putT s (pulled t r v b)) tr s') :
    S.SRun img os hw s ((s, .undRip 0 b) :: (putT s { t with rip := b }, .undSet 0 r v) :: tr) s' := by
  refine .cons (.undRip hh U.first U.runs U.calm) (.cons ?_ h)
  have h1 := S.SStep.undSet (code := img.code) (os := os) (r := r) hh hv (s := putT s { t with rip := b }) (k := 0) rfl
    U.runs U.calm
  have e : putT s (pulled t r v b) = ⟨fun j => if j = 0 then some (S.Thread.set { t with rip := b } r v)
      else (putT s { t with rip := b }).threads j, s.mem, s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped,
      s.offer, s.hist, s.stopping, s.aliases⟩ := by
    unfold putT
    congr 1
    funext j
    dsimp only
    split <;> rfl
  rw [e]
  exact h1

theorem On.pulled (U : On s t a) (r : S.GReg) (v b : Nat) : On (putT s (pulled t r v b)) (pulled t r v b) b :=
  U.put rfl rfl rfl U.room

end pull

theorem image_io (p : String) : (stage.simage p).io = S.genericContract.io ∨
    (stage.simage p).io = S.blindContract.io := by
  show (contractOf p).io = _ ∨ (contractOf p).io = _
  unfold contractOf
  match osOfText p with
  | 0 => exact .inl rfl
  | 1 => exact .inr rfl
  | _ + 2 => exact .inl rfl

namespace Spins

variable {p : String} (T : Spins spinDecls p)

/-- The first thread where an undeclared party moved it: at the call `n`. -/
def caller (p : String) (n : Nat) : S.Thread := pulled (first p) .rax n 27

theorem caller_rax (p : String) {n : Nat} (h : n < 2 ^ 64) : (caller p n).reg .rax = n := Nat.mod_eq_of_lt h

/-- The run in which it makes the call `n`. -/
def calling (p : String) (n : Nat) (args : List Nat) (r : Nat) (ps : List S.Pending) : S.STrace :=
  [(S.SState.start (textHost p), .undRip 0 27),
    (putT (S.SState.start (textHost p)) { first p with rip := 27 }, .undSet 0 .rax n),
    (putT (S.SState.start (textHost p)) (caller p n), .call 0 n args r ps)]

include T

theorem calls {n : Nat} (hn : n < 2 ^ 64) (h0 : n ≠ 0) (h3 : n ≠ 3) (h8 : n ≠ 8) (h11 : n ≠ 11) {r : Nat}
    {ps : List S.Pending}
    (h : ∀ hist args view mapped, (textHost p).answer hist n args view mapped r ps) :
    S.RunsWithin (stage.simage p) (textHost p) (someHw false false false true false)
      (calling p n (caller p n).args r ps) := by
  have U := on_start (textHost p)
  exact T.runs (runs_inner (U.pull .rax hn rfl
    (.cons ((U.pulled .rax n 27).answered T.call (caller_rax p hn) h0 h3 h8 h11 (h _ _ _ _)) (.nil _))) rfl) rfl

/-- The outside does not know the call `20`. -/
theorem effect_broken :
    ¬ S.EffectsFaithful (stage.simage p) (textHost p) (someHw false false false true false) := by
  intro h
  have h1 := h _
    (T.calls (n := 20) (small_word (Nat.le_of_ble_eq_true rfl)) (by omega) (by omega) (by omega) (by omega) (r := 0)
      (ps := []) fun _ _ _ _ => ⟨rfl, rfl⟩) 2 _ 0 20 _ 0 [] rfl
  rcases image_io p with hi | hi <;> rw [hi] at h1 <;>
    rcases h1 with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩ <;>
    first | (rcases h with h | h <;> cases h; done) | cases h

theorem no_effect : WRefuted 11 := T.refuted false false false true false nofun T.effect_broken

open Classical in
/-- What a run with an unknown call is told does not depend on its number. -/
theorem told {n : Nat} (h1 : 20 ≤ n) (h2 : n ≤ 21) (args : List Nat) (tr : S.STrace) (c : Nat) :
    S.toldIn (stage.simage p) (calling p n args 0 []) tr c 0 = if 0 = c then [some (0, [], 0, [])] else [] := by
  unfold S.toldIn
  rw [show (calling p n args 0 []).length = 3 from rfl, show List.range 3 = [0, 1, 2] from rfl,
    List.filterMap_cons_none rfl, List.filterMap_cons_none rfl]
  have e : (stage.simage p).io.spawns n = false ∧ ¬ (stage.simage p).io.mapsKind n args := by
    obtain rfl | rfl : n = 20 ∨ n = 21 := by omega
    all_goals rcases image_io p with hi | hi <;> rw [hi] <;> exact ⟨rfl, fun h => by rcases h with h | h <;> cases h⟩
  have x : (some (caller p n)).bind (fun t => (stage.simage p).decl.ctxOf t.entry) = some 0 := T.starts
  by_cases h : 0 = c
  · rw [if_pos h]
    suffices hi : S.inputIn (stage.simage p) (calling p n args 0 []) tr c 0 2 = some (0, [], 0, []) from
      (List.filterMap_cons_some (b := some (0, [], 0, [])) (by rw [hi])).trans rfl
    show (if (some (caller p n)).bind (fun t => (stage.simage p).decl.ctxOf t.entry) = some c then
      some (0, [], if (stage.simage p).io.spawns n = true then _ else if _ ∧ (stage.simage p).io.mapsKind n args then _
        else 0, _) else none) = _
    rw [if_pos (x.trans (congrArg some h)), e.1, if_neg Bool.false_ne_true, if_neg fun h => e.2 h.2]
    rfl
  · rw [if_neg h]
    have hi : S.inputIn (stage.simage p) (calling p n args 0 []) tr c 0 2 = none := by
      show (if (some (caller p n)).bind (fun t => (stage.simage p).decl.ctxOf t.entry) = some c then _ else none) = _
      rw [if_neg fun y => h (Option.some.inj (x.symm.trans y))]
    have hr : S.recordIn (stage.simage p) (calling p n args 0 []) tr c 0 2 = none := by
      have hc : (calling p n args 0 []).ctx (stage.simage p) 2 0 = some 0 := x
      unfold S.recordIn
      rw [if_pos (show (calling p n args 0 []).startOf 2 = 0 from rfl),
        show (calling p n args 0 []).thread 2 = some 0 from rfl]
      dsimp only
      rw [hc]
      exact if_neg fun y => h (Option.some.inj y)
    exact (List.filterMap_cons_none (by rw [hi, hr]; rfl)).trans rfl

omit T in
theorem filterMap_one {α β : Type} {f : α → Option β} {a : α} {P : β → Prop} (h : ∃ b, f a = some b ∧ P b) :
    ∃ b, [a].filterMap f = [b] ∧ P b := by
  obtain ⟨b, h1, h2⟩ := h
  exact ⟨b, List.filterMap_cons_some h1, h2⟩

/-- What it does names the number. -/
theorem acts (n : Nat) (args : List Nat) (tr : S.STrace) : ∃ b,
    S.behaviourIn (stage.simage p) (calling p n args 0 []) tr 0 0 = [b] ∧ b.2.1 = n := by
  unfold S.behaviourIn
  rw [show (calling p n args 0 []).length = 3 from rfl, show List.range 3 = [0, 1, 2] from rfl,
    List.filterMap_cons_none rfl, List.filterMap_cons_none rfl]
  exact filterMap_one ⟨_, if_pos (show (some (caller p n)).bind (fun t => (stage.simage p).decl.ctxOf t.entry) = some 0
    from T.starts), rfl⟩

/-- A run with an unknown call maps nothing, so what a key store keeps it keeps at the same address. -/
theorem no_key {n : Nat} {args : List Nat} {tr : S.STrace} {k : Nat → Nat → Nat} :
    S.KeysAgree (stage.simage p) (calling p n args 0 []) tr k k 0 := by
  intro i b size l q ly _ h
  have e : (calling p n args 0 []).op (stage.simage p) i = none ∨ i = 2 := by
    match i with
    | 0 => exact .inl rfl
    | 1 => exact .inl rfl
    | 2 => exact .inr rfl
    | i + 3 => exact .inl rfl
  rcases e with e | rfl
  · exact nomatch e.symm.trans h
  · have e : S.mappedRanges (stage.simage p) (calling p n args 0 []) 0 2 = [] := rfl
    unfold S.placed
    rw [e]
    rfl

/-- A text that says it always acts alike makes two different calls, told the same. -/
theorem no_single : WRefuted 4 := by
  refine T.refuted false false false true false nofun fun h => ?_
  have C : ∀ n, 20 ≤ n → n ≤ 21 → S.RunsWithin (stage.simage p) (textHost p) (someHw false false false true false)
      (calling p n (caller p n).args 0 []) := fun n h1 h2 =>
    T.calls (small_word (Nat.le_trans h2 (Nat.le_of_ble_eq_true rfl))) (by omega) (by omega) (by omega) (by omega)
      fun _ _ _ _ => by
        obtain rfl | rfl : n = 20 ∨ n = 21 := by omega
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
  have h1 := (show S.Deterministic _ _ _ _ _ from h) T.deterministic rfl rfl rfl rfl _ _
    (C 20 (Nat.le_refl _) (by omega)) (C 21 (by omega) (Nat.le_refl _)) 0 T.no_key (fun c => .inl (by
      rw [T.told (Nat.le_refl _) (by omega), T.told (by omega) (Nat.le_refl _)]))
  obtain ⟨b, h2, e2⟩ := T.acts 20 (caller p 20).args (calling p 21 (caller p 21).args 0 [])
  obtain ⟨b', h3, e3⟩ := T.acts 21 (caller p 21).args (calling p 21 (caller p 21).args 0 [])
  have h4 := (h1 0).1
  rw [h2, h3] at h4
  have h5 : b = b' := by
    rcases h4 with h | h
    · exact (List.cons_prefix_cons.mp h).1
    · exact (List.cons_prefix_cons.mp h).1.symm
  rw [h5, e3] at e2
  cases e2

end Spins

end Gabbro.Core.Lang.M0a
