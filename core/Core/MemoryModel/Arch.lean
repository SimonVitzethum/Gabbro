module

public import Core.MemoryModel.DRFSc

/-
  Hardware models over B executions (PERFECT-MODEL §2.3, §8.6 item 3): the TSO order and its
  consistency (store-buffer relaxation of exactly the write-to-read program-order edges)
  and the satisfiability of the DRF-SC premise bundle at the empty execution. AArch64 and
  RVWMO enter as their published axiomatic models with dependencies and fences, never as
  aliases of RC11-shaped consistency. Split from `MemoryModelDRFSc` at the line limit.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- One step of the TSO order: program order with write-to-read edges relaxed (the store
    buffer), plus `rf`, `co` and `rb`. -/
def TsoEdge (x : Execution) (co : Nat → Nat → Prop) (a b : Nat) : Prop :=
  (x.po a b ∧ ¬ (IsWrite x a ∧ IsRead x b)) ∨ Rf x a b ∨ co a b ∨ Rb x co a b

/-- TSO consistency over a B execution: RC11-shaped consistency plus acyclicity of the TSO
    order. The store-buffer relaxation is exactly the write-to-read program-order edges. -/
def TsoConsistentB (x : Execution) (co : Nat → Nat → Prop) : Prop :=
  Rc11ConsistentB x co ∧ Acyclic (TsoEdge x co)

/-- Reachability is monotone in the step relation. -/
theorem Reach_mono {r s : Nat → Nat → Prop} (h : ∀ a b, r a b → s a b) {a b : Nat} :
    Reach r a b → Reach s a b := by
  intro huv
  induction huv with
  | step hstep => exact Reach.step (h _ _ hstep)
  | trans _ _ ih1 ih2 => exact Reach.trans ih1 ih2

/-- Every TSO step is an SC step. -/
theorem tsoEdge_scEdge {x : Execution} {co : Nat → Nat → Prop} {a b : Nat} :
    TsoEdge x co a b → ScEdge x co a b := by
  intro h
  cases h with
  | inl h => exact Or.inl h.1
  | inr h => exact Or.inr h

/-- Sequential consistency (with RC11-shaped consistency) implies TSO consistency. -/
theorem tso_of_sc {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hsc : ScConsistentB x co) : TsoConsistentB x co :=
  ⟨hk, fun a ha => hsc a (Reach_mono (fun _ _ h => tsoEdge_scEdge h) ha)⟩

/-- The empty execution: no events, no program order, no hand-overs. Distinct from
    `Axiomatic.emptyEx` (`Proofs`, not tier 1): tier-1 modules may not import it
    (`Waechter.Package` import rule), hence a second empty execution here. -/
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
                      obtain ⟨_, _, _, hev, _, _⟩ := hj
                      cases hev
                  | inr hp =>
                      rcases hp with ⟨-, hp1 | hp2⟩ | hrv | hrv | hrv | hrv | hrv | hrv
                      · obtain ⟨_, _, _, _, _, hev, _, _⟩ := hp1
                        cases hev
                      · obtain ⟨_, _, _, _, _, hev, _⟩ := hp2
                        cases hev
                      · obtain ⟨_, _, _, _, _, _, _, hev, -⟩ := hrv
                        cases hev
                      · obtain ⟨_, _, _, _, _, hev, -⟩ := hrv
                        cases hev
                      · obtain ⟨_, _, _, _, _, _, _, _, hev, -⟩ := hrv
                        cases hev
                      · obtain ⟨_, _, _, _, _, _, _, hev, -⟩ := hrv
                        cases hev
                      · obtain ⟨_, _, _, hpdr, -⟩ := hrv
                        cases hpdr.1
                      · rcases hrv with ⟨_, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _, _⟩ |
                          ⟨_, _, _, _, _, _, _, _, _, _, hi, _⟩ <;> cases hi
  | trans _ _ ih1 _ => exact ih1

/-- The DRF-SC premise bundle is satisfiable: the empty execution at the empty write order is
    RC11-shaped consistent, has only `seq_cst` atomics vacuously, and is race-free over `hbR`
    vacuously. -/
theorem drf_sc_satisfiable : ∃ (x : Execution) (co : Nat → Nat → Prop),
    Rc11ConsistentB x co ∧ OnlyScB x ∧ RaceFreeR x := by
  refine ⟨emptyEx, fun _ _ => False, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · intro k i hk _; rcases hk with hk | hk <;> cases hk
    · intro k j hk _ _; rcases hk with hk | hk <;> cases hk
    · intro _ _ h
      exact (emptyEx_hb_false h).elim
    · intro _ _ h
      exact h.elim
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
  · intro i _ _ _ _ hev
    cases hev
  · intro _a _b hkon _
    obtain ⟨_, ⟨_, hla, -⟩, -⟩ := hkon
    obtain ⟨_, _, _, _, hev, _⟩ := hla
    cases hev

end Gabbro.Core.Ref
