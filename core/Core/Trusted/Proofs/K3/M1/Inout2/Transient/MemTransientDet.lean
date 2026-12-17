module

public import Core.Trusted.Proofs.K3.M1.Inout2.Transient.MemTransientDetStep
public import Core.Trusted.Proofs.K3.M1.Inout2.Transient.MemTransientDetSmall

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Transient determinacy for `p_mem` (assignment K3-W2b): a transient run is
  determined by its script, up to the label of register `3`, by induction on
  the run; the step case is `transient_det_mem_step` in
  `MemTransientDetStep.lean` and the stale, forward, allocation and current
  cases are in `MemTransientDetSmall.lean`.
-/

/-- A transient run of `p_mem` is determined by its script, up to the label of
    register `3`: the only instructions it can meet are the nine body forms, whose
    executions are unique given the control off that label (an allocation runs by
    its own rule, at the base its script names), a choice that does not fit ends
    it, and every other choice is given by its head. -/
theorem transient_det_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {hw : Hw} {s : State} {c : Ctx} {tl : List (Ctx × Nat)} :
    ∀ {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {sc : List TChoice},
      Transient (M.code txt) hw s c tl done fw n l w w' ds sc →
      ∀ {done2 : List (Ctx × Nat)} {n2 : Nat} {l2 : Ctl} {w2' ds2 : Nat},
      Transient (M.code txt) hw s c tl done2 fw n2 l2 w w2' ds2 sc →
      l.pc = l2.pc → (∀ r, l.reg r = l2.reg r) → (∀ r, l.cap r = l2.cap r) →
      l.ctl = l2.ctl → (∀ r, r ≠ 3 → l.lab r = l2.lab r) →
      n = n2 ∧ w' = w2' ∧ ds = ds2 := by
  intro done fw n l0 w w' ds sc h1
  induction h1 with
  | stop =>
      intro done2 n2 l2 w2' ds2 h2 _ _ _ _ _
      cases h2
      exact ⟨rfl, rfl, rfl⟩
  | step hinstr htrans hpass hnotclock hexec htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      exact transient_det_mem_step F hinstr htrans hpass hnotclock hexec htail ih h2 hpc hreg hcap hctl hlab
  | clock hinstr _ _ _ _ =>
      intro done2 n2 l2 w2' ds2 _ _ _ _ _ _
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
        ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        simp only [reduceCtorEq] at hi
  | stale idx hinstr hcond hbypass htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      exact transient_det_mem_stale F hinstr hcond hbypass htail ih h2 hpc hreg hcap hctl hlab
  | redirect pc' hcond htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      cases h2 with
      | redirect _ _ htail2 =>
          exact ih htail2 rfl hreg hcap hctl hlab
      | squash hnotfits2 =>
          exact (hnotfits2 (fun hsf => by
            have h := hcond hsf
            rwa [hpc] at h)).elim
  | forward idx hinstr hfw hcond htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      exact transient_det_mem_forward F hinstr hfw hcond htail ih h2 hpc hreg hcap hctl hlab
  | pass hinstr hpass htail ih =>
      intro done2 n2 l2 w2' ds2 _ _ _ _ _
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
        ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
  | alloc base1 hinstr htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      exact transient_det_mem_alloc F hinstr htail ih h2 hpc hreg hcap hctl hlab
  | allocS base1 hinstr htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      exact transient_det_mem_allocS F hinstr htail ih h2 hpc hreg hcap hctl hlab
  | allocP base1 hinstr htail ih =>
      intro done2 n2 l2 w2' ds2 _ _ _ _ _
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
        ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        simp only [reduceCtorEq] at hi
  | squash hnotfits =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      cases h2 with
      | squash => exact ⟨rfl, rfl, rfl⟩
      | step hinstr2 htrans2 hpass2 _ _ _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits ⟨_, hinstr2, htrans2, hpass2⟩).elim
      | clock hinstr2 htrans2 hpass2 _ _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits ⟨_, hinstr2, htrans2, hpass2⟩).elim
      | stale idx2 hinstr2 hcond2 hbypass2 _ =>
          rw [← hpc] at hinstr2
          refine (hnotfits ⟨_, _, _, _, _, _, _, _, _, _, hinstr2, hbypass2, ?_⟩).elim
          rcases hcond2 with ⟨hc', ha', hb', hf'⟩ | hb'
          · refine Or.inl ⟨hc', ?_, hb', hf'⟩
            rw [ha']
            simp only [Ctl.addr, ← hcap, ← hreg]
          · exact Or.inr hb'
      | redirect pc2 hcond2 _ =>
          exact (hnotfits (fun hsf => by
            have h := hcond2 hsf
            rwa [← hpc] at h)).elim
      | forward idx2 hinstr2 hfw2 hcond2 _ =>
          rw [← hpc] at hinstr2
          refine (hnotfits ⟨_, _, _, _, _, _, _, _, hinstr2, hfw2, ?_⟩).elim
          rcases hcond2 with ha2 | hb2
          · refine Or.inl ?_
            rw [ha2]
            simp only [Ctl.addr, ← hcap, ← hreg]
          · exact Or.inr hb2
      | pass hinstr2 hpass2 _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits ⟨_, hinstr2, hpass2⟩).elim
      | alloc base2 hinstr2 _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits (Or.inl ⟨_, _, _, _, _, _, _, hinstr2⟩)).elim
      | allocS base2 hinstr2 _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, hinstr2⟩))).elim
      | allocP base2 hinstr2 _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits (Or.inr (Or.inr ⟨_, _, _, _, _, hinstr2⟩))).elim
      | current a2 hinstr2 hcond2 _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits ⟨⟨_, _, _, _, _, _, hinstr2⟩, hcond2⟩).elim
  | current a hinstr hcond htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      exact transient_det_mem_current F hinstr hcond htail ih h2 hpc hreg hcap hctl hlab

end Gabbro.Core.Goal.M1.Inout
