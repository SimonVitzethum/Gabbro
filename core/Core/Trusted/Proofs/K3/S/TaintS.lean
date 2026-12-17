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

/-- One classified step preserves the taint invariant. -/
theorem taintInv_step {s : S.SState} {e : S.SEv} (hinv : p0Inv s)
    (hex : (s.threads 0).isSome = true)
    (hclass : sClassP0 e) {τ : S.Taint} (hτ : taintInv τ) :
    taintInv (S.Taint.step (M0.simage p0) τ (s, e)) := by
  obtain ⟨hreg, hflag, hpcs, hbuf, hbufAns, hmem, hdur, hans, hflagAns, hmemAns, hdurAns,
    htaken, hshape⟩ := hτ
  have hann : ∀ r, (M0.simage p0).ann r = none := by
    intro r
    show ((srules0.code p0)[r]?).bind Prod.snd = none
    rw [srules0_code_p0]
    by_cases hr : r < 8
    · interval_cases r <;> rfl
    · have hnone : p0Template[r]? = none :=
        List.getElem?_eq_none_iff.mpr (by
          simp only [p0Template, List.length_cons, List.length_nil]; omega)
      rw [hnone]
      rfl
  obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.1 hex
  cases e with
  | exec k rip =>
      obtain ⟨rfl, hclass2⟩ := hclass
      rcases hclass2 with ⟨d, imm, hcode⟩ | ⟨-, hcode⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          · first
            | (intro k' q; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann];
                by_cases h1 : k' = 0 ∧ q = d <;> (first | rw [if_pos h1] | rw [if_neg h1]) <;>
                (first
                  | (show ((τ.pcs 0).filter (fun e => e.2.2.1 != some rip)).foldl
                      (fun l e => l ||| e.1) 0 = 0;
                      exact or_fold_zero _ _ (fun e he => (hpcs 0 e (List.mem_filter.mp he).1).1))
                  | exact hreg k' q))
            | (intro k' q; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann];
                by_cases h1 : k' = 0 ∧ q = d <;> (first | rw [if_pos h1] | rw [if_neg h1]) <;>
                (first
                  | (show ((τ.pcs 0).filter (fun e => e.2.2.1 != some rip)).flatMap
                      (fun e => e.2.1) = [];
                      exact flatMap_nil_of_forall _ _ (fun e he => (hpcs 0 e (List.mem_filter.mp he).1).2))
                  | exact hans k' q))
            | (intro k' e he; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann] at he;
                by_cases hk' : k' = 0 <;> first
                  | (subst hk'; rw [if_pos rfl] at he; exact hpcs 0 e (List.mem_filter.mp he).1)
                  | (rw [if_neg hk'] at he; exact hpcs k' e he))
            | (intro k'; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hflag k')
            | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann] at hx;
                exact hbuf k' x hx)
            | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann] at hx;
                exact hbufAns k' x hx)
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hmem x)
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hdur x)
            | (intro k'; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hflagAns k')
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hmemAns x)
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hdurAns x)
            | (intro k' q; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann];
                exact htaken k' q)
            | (simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hshape)
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          · first
            | (intro k' e he; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann] at he;
                by_cases hk' : k' = 0 <;> first
                  | (subst hk'; rw [if_pos rfl] at he; exact hpcs 0 e (List.mem_filter.mp he).1)
                  | (rw [if_neg hk'] at he; exact hpcs k' e he))
            | (intro k' q; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hreg k' q)
            | (intro k'; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hflag k')
            | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann] at hx;
                exact hbuf k' x hx)
            | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann] at hx;
                exact hbufAns k' x hx)
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hmem x)
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hdur x)
            | (intro k' q; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hans k' q)
            | (intro k'; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hflagAns k')
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hmemAns x)
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hdurAns x)
            | (intro k' q; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann];
                exact htaken k' q)
            | (simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hshape)
  | call k n args r ps =>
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
  | spec k sc obs =>
      have hspec : ∀ (τ' : S.Taint), τ'.reg = τ.reg → τ'.flag = τ.flag → τ'.pcs = τ.pcs →
          τ'.buf = τ.buf → τ'.bufAns = τ.bufAns → τ'.mem = τ.mem → τ'.dur = τ.dur →
          τ'.ans = τ.ans → τ'.flagAns = τ.flagAns → τ'.memAns = τ.memAns →
          τ'.durAns = τ.durAns → τ'.taken = τ.taken → τ'.shape = τ.shape → taintInv τ' := by
        intro τ' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
        unfold taintInv
        rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
        exact ⟨hreg, hflag, hpcs, hbuf, hbufAns, hmem, hdur, hans, hflagAns, hmemAns, hdurAns,
          htaken, hshape⟩
      by_cases hcond : (obs.any fun o => o.1 == 1) = true
      · simp only [S.Taint.step, S.Taint.step0, if_pos hcond]
        exact hspec _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · simp only [S.Taint.step, S.Taint.step0, if_neg hcond]
        exact hspec _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | sampled src v =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · first
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hreg k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflag k')
          | (intro k' e he; simp only [S.Taint.step, S.Taint.step0] at he; exact hpcs k' e he)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbuf k' x hx)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbufAns k' x hx)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmem x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdur x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hans k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflagAns k')
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmemAns x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdurAns x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact htaken k' q)
          | (simp only [S.Taint.step, S.Taint.step0]; exact hshape)
  | crash =>
      have hdur_none : (M0.simage p0).decl.durable = none := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable, -, -⟩ :=
          p0_sdeclOf
        rw [p0_simage_decl]
        exact hdurable
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k' q
        simp only [S.Taint.step, S.Taint.step0]
        rfl
      · intro k'
        simp only [S.Taint.step, S.Taint.step0]
        rfl
      · intro k' e he
        simp only [S.Taint.step, S.Taint.step0] at he
        cases he
      · intro k' x hx
        simp only [S.Taint.step, S.Taint.step0] at hx
        cases hx
      · intro k' x hx
        simp only [S.Taint.step, S.Taint.step0] at hx
        cases hx
      · intro x
        simp only [S.Taint.step, S.Taint.step0, S.Taint.inDurable, hdur_none, ↓reduceIte]
        rfl
      · intro x
        simp only [S.Taint.step, S.Taint.step0]
        exact hdur x
      · intro k' q
        simp only [S.Taint.step, S.Taint.step0]
        rfl
      · intro k'
        simp only [S.Taint.step, S.Taint.step0]
        rfl
      · intro x
        simp only [S.Taint.step, S.Taint.step0, S.Taint.memAnsCrash, hdur_none]
      · intro x
        simp only [S.Taint.step, S.Taint.step0, S.Taint.memAnsCrash, hdur_none]
      · intro k' q
        simp only [S.Taint.step, S.Taint.step0]
        rfl
      · simp only [S.Taint.step, S.Taint.step0]
        exact hshape
  | outside party a v =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · first
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hreg k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflag k')
          | (intro k' e he; simp only [S.Taint.step, S.Taint.step0] at he; exact hpcs k' e he)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbuf k' x hx)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbufAns k' x hx)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmem x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdur x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hans k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflagAns k')
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmemAns x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdurAns x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact htaken k' q)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; by_cases hx : x = a <;>
              (first | rw [if_pos hx] | rw [if_neg hx]) <;>
              (first | exact p0_partyLabel_zero party | exact hmem x))
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; by_cases hx : x = a <;>
              (first | rw [if_pos hx] | rw [if_neg hx]) <;> (first | rfl | exact hmemAns x))
          | (simp only [S.Taint.step, S.Taint.step0]; exact hshape)
  | outsideRead party a =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · first
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hreg k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflag k')
          | (intro k' e he; simp only [S.Taint.step, S.Taint.step0] at he; exact hpcs k' e he)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbuf k' x hx)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbufAns k' x hx)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmem x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdur x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hans k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflagAns k')
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmemAns x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdurAns x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact htaken k' q)
          | (simp only [S.Taint.step, S.Taint.step0]; exact hshape)
  | evict w =>
      have hdur_none : (M0.simage p0).decl.durable = none := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable, -, -⟩ :=
          p0_sdeclOf
        rw [p0_simage_decl]
        exact hdurable
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · first
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hreg k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflag k')
          | (intro k' e he; simp only [S.Taint.step, S.Taint.step0] at he; exact hpcs k' e he)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbuf k' x hx)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbufAns k' x hx)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmem x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdur x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hans k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflagAns k')
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmemAns x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdurAns x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact htaken k' q)
          | (simp only [S.Taint.step, S.Taint.step0]; exact hshape)
          | (intro x; simp only [S.Taint.step, S.Taint.step0, S.Taint.inDurable, hdur_none];
              rw [if_neg (fun hc => by simp only [Bool.false_eq_true] at hc; exact hc.2.2.elim)];
              exact hdur x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0, S.Taint.inDurable, hdur_none];
              rw [if_neg (fun hc => by simp only [Bool.false_eq_true] at hc; exact hc.2.2.elim)];
              exact hdurAns x)
  | _ =>
      simp only [sClassP0] at hclass

/-- Every prefix of a run of the image of `p0` from its start satisfies the taint invariant. -/
theorem taintInv_take {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) (i : Nat) :
    taintInv (tr.taint (M0.simage p0) i) := by
  induction i with
  | zero => exact taintInv_zero
  | succ i ih =>
      have htake : tr.take (i + 1) = tr.take i ++ (tr[i]?).toList := List.take_succ
      cases hi : tr[i]? with
      | none =>
          show taintInv ((tr.take (i + 1)).foldl (S.Taint.step (M0.simage p0)) S.Taint.zero)
          rw [htake, hi]
          simp only [Option.toList_none, List.append_nil]
          exact ih
      | some p =>
          obtain ⟨st, e⟩ := p
          obtain ⟨hinvst, hclass⟩ := (s_trace_class hos hhw hrun).2 i st e hi
          have hexst : (st.threads 0).isSome = true :=
            (s_trace_thread0 hos hhw hrun).2 i st e hi
          show taintInv ((tr.take (i + 1)).foldl (S.Taint.step (M0.simage p0)) S.Taint.zero)
          rw [htake, hi]
          simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact taintInv_step hinvst hexst hclass ih

end Gabbro.Core.Goal
