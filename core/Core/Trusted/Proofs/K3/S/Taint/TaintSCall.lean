module

public import Core.Trusted.Proofs.K3.S.RunsLegsS
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The taint invariant of a run of the image of `p0` on S (assignment A8): every data label is `0`,
  no register, flag, buffer or byte depends on an answer, control carries no label and no answers,
  and no thread has taken an input. The image's only instructions are register moves and the jump
  back, its only call is the output call `1`, which is no input and reads an empty range, faults and
  glitches do not occur, and the outside declares no label. Hence `NoDownFlow` and `AnswersCurrent`
  hold for every run.
-/

/-- The call classification of the image of `p0` at the stop field: call `1` stops no thread. -/
theorem p0_io_stops_one : (M0.simage p0).io.stops 1 = false := by
  rw [p0_simage.2.2.1]
  rfl

/-- A fold of bitwise-or over a list whose entries all map to `0` is `0`. -/
theorem or_fold_zero {α : Type} (l : List α) (f : α → Nat) (hf : ∀ x ∈ l, f x = 0) :
    l.foldl (fun a x => a ||| f x) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons, hf x List.mem_cons_self, Nat.zero_or]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem x hy))

/-- A flatMap over a list whose entries all map to the empty list is empty. -/
theorem flatMap_nil_of_forall {α β : Type} (l : List α) (f : α → List β)
    (hf : ∀ x ∈ l, f x = []) : l.flatMap f = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons, hf x List.mem_cons_self, List.nil_append]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem x hy))

/-- The party label of every party for the image of `p0` is `0`: it declares no device and no
    clearance. -/
theorem p0_partyLabel_zero (party : Nat) : (M0.simage p0).decl.partyLabel party = 0 := by
  have hclear : ∀ c, (M0.sdeclOf p0).clearance c = 0 := p0_sdeclOf.2.2.2.2.1
  have hdevice : ∀ c, (M0.sdeclOf p0).device c = false :=
    p0_sdeclOf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [p0_simage_decl]
  simp only [SDecl.partyLabel, hdevice party, ↓reduceIte]
  exact hclear party

/-- The taint invariant after any number of steps of a run of the image of `p0`: all labels are
    `0`, all answer lists are empty, control carries neither label nor answers, no buffer entry
    carries a label or answers, and no input has been taken. -/
def taintInv (τ : S.Taint) : Prop :=
  (∀ k q, τ.reg k q = 0) ∧ (∀ k, τ.flag k = 0) ∧
  (∀ k e, e ∈ τ.pcs k → e.1 = 0 ∧ e.2.1 = []) ∧
  (∀ k x, x ∈ τ.buf k → x = 0) ∧ (∀ k x, x ∈ τ.bufAns k → x = []) ∧
  (∀ x, τ.mem x = 0) ∧ (∀ x, τ.dur x = 0) ∧
  (∀ k q, τ.ans k q = []) ∧ (∀ k, τ.flagAns k = []) ∧
  (∀ x, τ.memAns x = []) ∧ (∀ x, τ.durAns x = []) ∧
  (∀ k q, τ.taken k q = none) ∧ τ.shape = 0

/-- The zero taint satisfies the invariant. -/
theorem taintInv_zero : taintInv S.Taint.zero := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩
  · intro k e he
    exact (List.not_mem_nil he).elim
  · intro k x hx
    exact (List.not_mem_nil hx).elim
  · intro k x hx
    exact (List.not_mem_nil hx).elim

/-- Under the invariant, control labels and control answers vanish. -/
theorem taintInv_pc {τ : S.Taint} (hτ : taintInv τ) (k : Nat) :
    τ.pc k = 0 ∧ τ.pcAns k = [] := by
  obtain ⟨-, -, hpcs, -⟩ := hτ
  constructor
  · show (τ.pcs k).foldl (fun l e => l ||| e.1) 0 = 0
    exact or_fold_zero _ _ (fun e he => (hpcs k e he).1)
  · show (τ.pcs k).flatMap (fun e => e.2.1) = []
    exact flatMap_nil_of_forall _ _ (fun e he => (hpcs k e he).2)

/-- Under the invariant, the whole register file and its answers carry neither label nor answers. -/
theorem taintInv_whole {τ : S.Taint} (hτ : taintInv τ) (k : Nat) :
    τ.whole k = 0 ∧ τ.wholeAns k = [] := by
  obtain ⟨hpc0, hpcAns0⟩ := taintInv_pc hτ k
  obtain ⟨hreg, hflag, -, -, -, -, -, hans, hflagAns, -, -, -⟩ := hτ
  constructor
  · show ([GReg.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13,
      .r14, .r15].foldl (fun l r => l ||| τ.reg k r) (τ.pc k ||| τ.flag k)) = 0
    rw [hpc0, hflag k, Nat.zero_or]
    exact or_fold_zero _ _ (fun q _ => hreg k q)
  · show ([GReg.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13,
      .r14, .r15].flatMap (τ.ans k) ++ τ.flagAns k ++ τ.pcAns k) = []
    rw [flatMap_nil_of_forall _ _ (fun q _ => hans k q), hflagAns k, hpcAns0]
    rfl

/-- Under the invariant, the argument labels and argument answers of a call vanish. -/
theorem taintInv_args {τ : S.Taint} (hτ : taintInv τ) (k : Nat) :
    τ.args k = 0 ∧ τ.argsAns k = [] := by
  obtain ⟨hpc0, hpcAns0⟩ := taintInv_pc hτ k
  obtain ⟨hreg, -, -, -, -, -, -, hans, -, -, -, -⟩ := hτ
  constructor
  · show ([GReg.rdi, .rsi, .rdx, .r10, .r8, .r9].foldl (fun l r => l ||| τ.reg k r)
      (τ.pc k ||| τ.reg k .rax)) = 0
    rw [hpc0, hreg k .rax, Nat.zero_or]
    exact or_fold_zero _ _ (fun q _ => hreg k q)
  · show ([GReg.rax, .rdi, .rsi, .rdx, .r10, .r8, .r9].flatMap (τ.ans k) ++ τ.pcAns k) = []
    rw [flatMap_nil_of_forall _ _ (fun q _ => hans k q), hpcAns0]
    rfl


/-- One classified call step preserves the taint invariant: the image's only call is
    the output call `1`, which is no input and reads an empty range. -/
theorem taintInv_step_call {s : S.SState} {k n r : Nat} {args : List Nat} {ps : List S.Pending}
    (hinv : p0Inv s) (hex : (s.threads 0).isSome = true)
    (hclass : sClassP0 (.call k n args r ps)) {τ : S.Taint} (hτ : taintInv τ) :
    taintInv (S.Taint.step (M0.simage p0) τ (s, .call k n args r ps)) := by
  obtain ⟨hreg, hflag, hpcs, hbuf, hbufAns, hmem, hdur, hans, hflagAns, hmemAns, hdurAns,
    htaken, hshape⟩ := hτ

  obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.1 hex
  obtain ⟨rfl, rfl, rfl, -, -, -, hg4⟩ := hclass
  have hinput1 : (M0.simage p0).io.input 1 args = none := congrFun p0_io_one.2.1 args
  have hmaps1 : (M0.simage p0).io.maps 1 args r = none := p0_io_one.2.2.2.2.2.2.1 args r
  have hmk1 : ¬ (M0.simage p0).io.mapsKind 1 args := p0_io_one.2.2.2.2.2.2.2.2.2 args
  have hreads1 : (M0.simage p0).io.reads 1 args = some (args.getD 3 0, 0) := by
    rw [p0_io_one.2.2.2.2.2.2.2.1 args, hg4]
  obtain ⟨hpc0, hpcAns0⟩ := taintInv_pc ⟨hreg, hflag, hpcs, hbuf, hbufAns, hmem, hdur, hans,
    hflagAns, hmemAns, hdurAns, htaken, hshape⟩ 0
  obtain ⟨hargs0, hargsAns0⟩ := taintInv_args ⟨hreg, hflag, hpcs, hbuf, hbufAns, hmem, hdur,
    hans, hflagAns, hmemAns, hdurAns, htaken, hshape⟩ 0
  obtain ⟨hwhole0, hwholeAns0⟩ := taintInv_whole ⟨hreg, hflag, hpcs, hbuf, hbufAns, hmem, hdur,
    hans, hflagAns, hmemAns, hdurAns, htaken, hshape⟩ 0
  have hrange0 : ∀ (t : S.Thread) a, (τ.range t 0 a 0) = 0 := by
    intro t a
    show (List.range 0).foldl (fun l i => l ||| τ.byte t 0 (a + i)) 0 = 0
    rfl
  have hrangeAns0 : ∀ (t : S.Thread) a, (τ.rangeAns t 0 a 0) = [] := by
    intro t a
    show (List.range 0).flatMap (fun i => τ.byteAns t 0 (a + i)) = []
    rfl
  have hrev1 : (M0.simage p0).io.revokes 1 args = none := by rw [p0_simage.2.2.1]; rfl
  have hl0 : ((Option.map (M0.simage p0).decl.qlabel (none : Option Nat)).getD 0 |||
      τ.args 0 ||| τ.range t0 0 (args.getD 3 0) 0) = 0 := by
    simp only [Option.map_none, Option.getD_none, hargs0, hrange0, Nat.or_zero, Nat.zero_or]
  have has0 : ((Option.map (fun q => (q, τ.now)) (none : Option Nat)).toList ++
      τ.argsAns 0 ++ τ.rangeAns t0 0 (args.getD 3 0) 0) = [] := by
    simp only [Option.map_none, Option.toList_none, hargsAns0, hrangeAns0,
      List.nil_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k' q
    simp only [S.Taint.step, S.Taint.step0, ht0, hinput1, hmaps1, hreads1, p0_io_stops_one, hmk1,
      Bool.false_eq_true, false_and, ↓reduceIte, hg4, Option.isSome_none, Nat.or_zero, List.append_nil]
    by_cases h1 : k' = 0 ∧ q = GReg.rax
    · rw [if_pos h1]
      exact hl0
    · rw [if_neg h1]
      by_cases h2 : k' = 0 ∧ q = GReg.rcx
      · rw [if_pos h2]
        exact hpc0
      · rw [if_neg h2]
        by_cases h3 : k' = 0 ∧ q = GReg.r11
        · rw [if_pos h3]
          rw [hflag 0, hpc0]
          rfl
        · rw [if_neg h3]
          by_cases h4 : (k' = 0 ∧ (M0.simage p0).io.keeps q = false) ∨
              (s.threads k').isNone = true
          · rw [if_pos h4]
            exact hwhole0
          · rw [if_neg h4]
            exact hreg k' q
  · intro k'
    simp only [S.Taint.step, S.Taint.step0, ht0, hinput1, hmaps1, hreads1, p0_io_stops_one, hmk1,
      Bool.false_eq_true, false_and, ↓reduceIte, hg4, Option.isSome_none, Nat.or_zero, List.append_nil]
    by_cases h1 : (k' = 0 ∧ (M0.simage p0).io.keepsFlags = false) ∨ (s.threads k').isNone = true
    · rw [if_pos h1]
      exact hwhole0
    · rw [if_neg h1]
      exact hflag k'
  · intro k' e he
    simp only [S.Taint.step, S.Taint.step0, ht0, hinput1, hmaps1, hreads1, p0_io_stops_one, hmk1,
      Bool.false_eq_true, false_and, ↓reduceIte, hg4, Option.isSome_none, Nat.or_zero, List.append_nil] at he
    by_cases h1 : (s.threads k').isNone = true
    · rw [if_pos h1] at he
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨hwhole0, hwholeAns0⟩
    · rw [if_neg h1] at he
      exact hpcs k' e he
  · intro k' x hx
    simp only [S.Taint.step, S.Taint.step0, ht0, hinput1, hmaps1, hreads1, p0_io_stops_one, hmk1,
      Bool.false_eq_true, false_and, ↓reduceIte, ↓reduceCtorEq, Option.map_none,
      Option.isSome_none, hg4, List.map_nil, List.append_nil] at hx
    by_cases hk' : k' = 0
    · subst hk'
      rw [if_pos rfl] at hx
      exact hbuf 0 x hx
    · rw [if_neg hk'] at hx
      exact hbuf k' x hx
  · intro k' x hx
    simp only [S.Taint.step, S.Taint.step0, ht0, hinput1, hmaps1, hreads1, p0_io_stops_one, hmk1,
      Bool.false_eq_true, false_and, ↓reduceIte, ↓reduceCtorEq, Option.map_none,
      Option.isSome_none, hg4, List.map_nil, List.append_nil] at hx
    by_cases hk' : k' = 0
    · subst hk'
      rw [if_pos rfl] at hx
      exact hbufAns 0 x hx
    · rw [if_neg hk'] at hx
      exact hbufAns k' x hx
  · intro x
    simp only [S.Taint.step, S.Taint.step0, ht0, hinput1, hmaps1, hreads1, p0_io_stops_one, hmk1,
      Bool.false_eq_true, false_and, ↓reduceIte, hg4, Option.isSome_none, Nat.or_zero, List.append_nil]
    exact hmem x
  · intro x
    simp only [S.Taint.step, S.Taint.step0, ht0, hinput1, hmaps1, hreads1, p0_io_stops_one, hmk1,
      Bool.false_eq_true, false_and, ↓reduceIte, hg4, Option.isSome_none, Nat.or_zero, List.append_nil]
    exact hdur x
  · intro k' q
    simp only [S.Taint.step, S.Taint.step0, ht0, hinput1, hmaps1, hreads1, p0_io_stops_one, hmk1,
      Bool.false_eq_true, false_and, ↓reduceIte, hg4, Option.isSome_none, Nat.or_zero, List.append_nil]
    by_cases h1 : k' = 0 ∧ q = GReg.rax
    · rw [if_pos h1]
      exact has0
    · rw [if_neg h1]
      by_cases h2 : k' = 0 ∧ q = GReg.rcx
      · rw [if_pos h2]
        exact hpcAns0
      · rw [if_neg h2]
        by_cases h3 : k' = 0 ∧ q = GReg.r11
        · rw [if_pos h3]
          rw [hflagAns 0, hpcAns0]
          rfl
        · rw [if_neg h3]
          by_cases h4 : (k' = 0 ∧ (M0.simage p0).io.keeps q = false) ∨
              (s.threads k').isNone = true
          · rw [if_pos h4]
            exact hwholeAns0
          · rw [if_neg h4]
            exact hans k' q
  · intro k'
    simp only [S.Taint.step, S.Taint.step0, ht0, hinput1, hmaps1, hreads1, p0_io_stops_one, hmk1,
      Bool.false_eq_true, false_and, ↓reduceIte, hg4, Option.isSome_none, Nat.or_zero, List.append_nil]
    by_cases h1 : (k' = 0 ∧ (M0.simage p0).io.keepsFlags = false) ∨ (s.threads k').isNone = true
    · rw [if_pos h1]
      exact hwholeAns0
    · rw [if_neg h1]
      exact hflagAns k'
  · intro x
    simp only [S.Taint.step, S.Taint.step0, ht0, hinput1, hmaps1, hreads1, p0_io_stops_one, hmk1,
      Bool.false_eq_true, false_and, ↓reduceIte, hg4, Option.isSome_none, Nat.or_zero, List.append_nil]
    exact hmemAns x
  · intro x
    simp only [S.Taint.step, S.Taint.step0, ht0, hinput1, hmaps1, hreads1, p0_io_stops_one, hmk1,
      Bool.false_eq_true, false_and, ↓reduceIte, hg4, Option.isSome_none, Nat.or_zero, List.append_nil]
    exact hdurAns x
  · intro k' q
    simp only [S.Taint.step, S.Taint.step0, ht0, hinput1, hmaps1, hreads1, p0_io_stops_one, hmk1,
      Bool.false_eq_true, false_and, ↓reduceIte, hg4, Option.isSome_none, Nat.or_zero, List.append_nil]
    by_cases h1 : k' = 0 ∧ (none : Option Nat) = some q
    · obtain ⟨-, h2⟩ := h1
      cases h2
    · rw [if_neg h1]
      by_cases h2 : (s.threads k').isNone = true
      · rw [if_pos h2]
        exact htaken 0 q
      · rw [if_neg h2]
        exact htaken k' q
  · simp only [S.Taint.step, S.Taint.step0, ht0, hinput1, hmaps1, hreads1, p0_io_stops_one, hmk1,
      Bool.false_eq_true, false_and, ↓reduceIte, hg4, Option.isSome_none, hrev1, hshape, Nat.or_zero]

end Gabbro.Core.Goal
