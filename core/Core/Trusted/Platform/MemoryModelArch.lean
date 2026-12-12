module

public import Core.Trusted.Platform.MemoryModelDRFSc

/-
  Hardware models over B executions (PERFECT-MODEL §8 step M3): the TSO order and its
  consistency (store-buffer relaxation of exactly the write-to-read program-order edges),
  the AArch64/RISC-V placeholder aliases with their named divergences, and the
  satisfiability of the DRF-SC premise bundle at the empty execution. Split from
  `MemoryModelDRFSc` at the line limit.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- One step of the TSO order: program order with write-to-read edges relaxed (the store
    buffer), plus `rf`, `co` and `rb`. -/
def TsoStep (x : Execution) (co : Nat → Nat → Prop) (a b : Nat) : Prop :=
  (x.po a b ∧ ¬ (IsWrite x a ∧ IsRead x b)) ∨ Rf x a b ∨ co a b ∨ Rb x co a b

/-- TSO consistency over a B execution: RC11-shaped consistency plus acyclicity of the TSO
    order. The store-buffer relaxation is exactly the write-to-read program-order edges. -/
def TsoConsistentB (x : Execution) (co : Nat → Nat → Prop) : Prop :=
  Rc11ConsistentB x co ∧ Acyclic (TsoStep x co)

/-- Reachability is monotone in the step relation. -/
theorem Reach_mono {r s : Nat → Nat → Prop} (h : ∀ a b, r a b → s a b) {a b : Nat} :
    Reach r a b → Reach s a b := by
  intro huv
  induction huv with
  | step hstep => exact Reach.step (h _ _ hstep)
  | trans _ _ ih1 ih2 => exact Reach.trans ih1 ih2

/-- Every TSO step is an SC step. -/
theorem tsoStep_scStep {x : Execution} {co : Nat → Nat → Prop} {a b : Nat} :
    TsoStep x co a b → ScStep x co a b := by
  intro h
  cases h with
  | inl h => exact Or.inl h.1
  | inr h => exact Or.inr h

/-- Sequential consistency implies TSO consistency. -/
theorem tso_of_sc {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hsc : ScConsistentB x co) : TsoConsistentB x co :=
  ⟨hk, fun a ha => hsc a (Reach_mono (fun _ _ h => tsoStep_scStep h) ha)⟩

/-- Placeholder for AArch64 consistency in this fragment: definitionally `Rc11ConsistentB`,
    NOT the published Armv8 axiomatic model. Named divergences in this fragment: `noLoadBuffering`
    forbids load buffering without dependencies, which Armv8 allows (its preserved program
    order does not preserve a plain cross-location read→write edge); coherence is stated over
    B's `Hb`, whose hand-off edges Armv8's happens-before does not have in this form; and
    `psc` imposes Lahav's `seq_cst` order, which Armv8 does not have. The alias records the
    fragment boundary until dependencies and fences enter with the timed and low-level
    forms; the exhibits below satisfy it because they satisfy `Rc11ConsistentB`.
    Non-multi-copy-atomic outcomes such as WRC are allowed here exactly as in
    `Rc11ConsistentB`; `Hw.mca` in `Platform.supports` is a hardware-choice fact, not this
    execution predicate. -/
def ArmConsistentB (x : Execution) (co : Nat → Nat → Prop) : Prop :=
  Rc11ConsistentB x co

/-- Placeholder for RISC-V 64 consistency in this fragment: definitionally
    `Rc11ConsistentB`, NOT the published RVWMO model, with the same named divergences as
    AArch64 (RVWMO's preserved program order likewise does not preserve a plain
    cross-location read→write edge without a dependency, so load buffering is allowed
    there and forbidden here by `noLoadBuffering`). -/
def RiscVConsistentB (x : Execution) (co : Nat → Nat → Prop) : Prop :=
  Rc11ConsistentB x co

theorem arm_of_rc11 {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) : ArmConsistentB x co :=
  hk

theorem riscv_of_rc11 {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) : RiscVConsistentB x co :=
  hk

/-- The empty execution: no events, no program order, no hand-overs. -/
def emptyEx : Execution where
  size := 0
  event := fun _ => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem emptyEx_hb_false {i j : Nat} (h : Hb emptyEx i j) : False := by
  induction h with
  | po h => exact h
  | sw h =>
      cases h with
      | inl h =>
          obtain ⟨_, _, _, _, _, _, _, _, hev, _, _, _, _, _⟩ := h
          cases hev
      | inr h =>
          cases h with
          | inl h => exact h.elim
          | inr h =>
              cases h with
              | inl hsp =>
                  obtain ⟨_, _, _, _, _, hev, _, _, _⟩ := hsp
                  cases hev
              | inr h =>
                  cases h with
                  | inl hj =>
                      obtain ⟨_, _, hev, _, _⟩ := hj
                      cases hev
                  | inr hp =>
                      obtain ⟨-, hp⟩ := hp
                      cases hp with
                      | inl hp1 =>
                          obtain ⟨_, _, _, _, hev, _, _, _⟩ := hp1
                          cases hev
                      | inr hp2 =>
                          obtain ⟨_, _, _, _, hev, _, _⟩ := hp2
                          cases hev
  | trans _ _ ih1 _ => exact ih1

/-- The DRF-SC premise bundle is satisfiable: the empty execution at the empty write order is
    RC11-shaped consistent, has only `seq_cst` atomics vacuously, and is race-free over `hbR`
    vacuously. -/
theorem drf_sc_erfuellbar : ∃ (x : Execution) (co : Nat → Nat → Prop),
    Rc11ConsistentB x co ∧ NurScB x ∧ RaceFreeR x := by
  refine ⟨emptyEx, fun _ _ => False, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      constructor
      · intro h
        cases h
      · intro h
        exact absurd h (Nat.not_lt_zero i)
    · intro i j _ _ h
      exact h.elim
    · intro i h
      exact h.elim
    · intro i j k h
      exact h.elim
    · intro i j _ _ _ hev
      cases hev
    · intro i j _ _ _ hev
      cases hev
    · intro _ _ h
      exact h.elim
    · intro _ _ h
      exact (emptyEx_hb_false h).elim
  · intro j _ _ _ _ _ hev _
    cases hev
  · intro _w _r hrf
    obtain ⟨_, _, _, _, hev, _⟩ := hrf
    cases hev
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _a _b h
      exact h.elim
    · intro _a _b h
      exact h.elim
    · intro _a _b _c h
      exact h.elim
    · intro _a h
      exact h.elim
    · intro _a _b _l hla
      obtain ⟨_, _, _, _, hev, _⟩ := hla
      cases hev
  · intro _a _b h
    exact (emptyEx_hb_false h).elim
  · intro _w _u _w' hrf
    obtain ⟨_, _, _, _, hev, _⟩ := hrf
    cases hev
  · have key : ∀ {u v : Nat}, Reach (Psc emptyEx (fun _ _ => False)) u v →
        IsSc emptyEx u := by
      intro u v huv
      induction huv with
      | step hstep => exact hstep.1
      | trans _ _ ih1 _ih2 => exact ih1
    intro a ha
    obtain ⟨_, _, _, _, hev, _⟩ := key ha
    cases hev
  · have key : ∀ {u v : Nat}, Reach (PoRf emptyEx) u v → False := by
      intro u v huv
      induction huv with
      | step hstep =>
          cases hstep with
          | inl h => exact h.elim
          | inr h =>
              obtain ⟨_, _, _, _, hev, _⟩ := h
              cases hev
      | trans _ _ ih1 _ih2 => exact ih1
    intro a ha
    exact key ha
  · intro i _ _ _ _ hev
    cases hev
  · intro _a _b hkon _
    obtain ⟨_, ⟨_, hla, -⟩, -⟩ := hkon
    obtain ⟨_, _, _, _, hev, _⟩ := hla
    cases hev

end Gabbro.Core.Ref
