module
public import Core.Trusted.Proofs.K3.M1.Big4.RunsA
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
public import Core.Trusted.Goal.Statement
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  The A-guarantees leg of `p_big` is false for the repaired header (assignment K3-W3,
  step 3): with context `1` declared outside and no catalogue row confining it, an
  outside access step of context `1` from the start state, on hardware with
  `confined = fail` everywhere, is a legal environment step whose emitted access
  names a handle nobody holds, so `MemorySafe` fails. Every other component of the
  leg is unaffected by the declaration; the repair belongs to the header (a
  confinement row for context `1`), not to this classification.
-/

/-- Every row `p_big` selects lies in the list the reference hardware satisfies. -/
theorem pBig_rowsOf_subset {M : CodeModel} {i : Nat} (hi : i ∈ M.rowsOf p_big) :
    i ∈ ([3, 5, 7, 10, 12, 15] : List Nat) := by
  unfold CodeModel.rowsOf at hi
  rw [pBig_text.2.1] at hi
  simp only [List.nil_append] at hi
  rcases List.mem_append.mp hi with hi | hi
  · by_cases hc : (∃ pc r k d pu, (M.code p_big).instr pc = some (.mac r k d pu)) ∨
        (∃ pc k n pu al, (M.code p_big).instr pc = some (.crypto k n pu al)) ∨
        (∃ pc k d, (M.code p_big).instr pc = some (.wrap k d)) ∨
        (∃ pc k sz lb pu ly ex, (M.code p_big).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
        ∃ pc k st sz lb pu ly ex, (M.code p_big).instr pc = some (.allocS k st sz lb 1 pu ly ex)
    · rw [if_pos hc] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    · rw [if_neg hc] at hi
      cases hi
  rcases List.mem_append.mp hi with hi | hi
  · by_cases hc : ∃ pc r a b, (M.code p_big).instr pc = some (.ctEq r a b)
    · rw [if_pos hc] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    · rw [if_neg hc] at hi
      cases hi
  rcases List.mem_append.mp hi with hi | hi
  · by_cases hc : ((S.osCatalogue (osOfText p_big)).map fun c => c.io.blind).getD false = true
    · rw [if_pos hc] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    · rw [if_neg hc] at hi
      cases hi
  rcases List.mem_append.mp hi with hi | hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    tauto
  · by_cases hc : (M.decl p_big).faults = none
    · rw [if_pos hc] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    · rw [if_neg hc] at hi
      cases hi

/-- The A-guarantees leg for `p_big` fails: there is a hardware choice satisfying the
    selected rows, fault-free and cpu-fault-free, and a one-step outside run from the
    start whose emitted access violates `MemorySafe`. -/
theorem pBig_aGuarantees_false {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_big h ∧ h.faults = false ∧ h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p_big h) (M.init p_big) es u ∧
        ¬ M.AGuarantees p_big h es := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdomains, hdurable, -⟩ := pBig_declAt
  obtain ⟨h0, hplat, hf0, hcf0, hcr0, hb0, -, -, -, -, -, -, -, -, -, -, hrows0⟩ :=
    RefNamed.refHwExists
  set h : Hw := { h0 with confined := fun _ => false } with hhdef
  have hplat' : h.PlatformOk := by
    obtain ⟨hc, hpage, hdur, hwall0, hwall, hdma, hflush, hpersist⟩ := hplat
    exact ⟨hc, hpage, hdur, hwall0, hwall, hdma, hflush, hpersist⟩
  have hblind : ((S.osCatalogue (osOfText p_big)).map fun c => c.io.blind).getD false = false := by
    rw [pBig_text.2.2.1]
    rfl
  have hrows : M.rowsHold p_big h := by
    refine ⟨?_, hplat', hb0.trans hblind.symm⟩
    intro i hi
    have hi' := pBig_rowsOf_subset hi
    have hhi := hrows0 i hi'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hhi
  have hinit : M.init p_big =
      codeInit (elaborateText p_big) (domainsOfText p_big) none := by
    simp only [CodeModel.init, pBig_code_eq hM, CodeModel.initDom, hdurable]
  have hnc : ¬ CodeFinal (M.decl p_big) (M.init p_big) := by
    intro hfin
    have h0 := hfin 0 (by rw [hinit]; decide) (pBig_declAt.1.2 0 (by decide))
    rw [hinit] at h0
    exact absurd h0 (by decide)
  have hout : OutsideStep (Decl.ofText p_big) h h.confined h.faults h.crashes (M.init p_big).ref
      (.access 1 noCap ⟨1, .write, 0, .rlx, 0, none, 1, 0, 0⟩ none 0) := by
    refine ⟨pBig_declAt.1.1, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, pow_pos (by decide) 64⟩
    intro hconf
    have hconf1 : h.confined 1 = false := rfl
    rw [hconf1] at hconf
    cases hconf
  refine ⟨h, hrows, hf0, hcf0,
    [some (.env (.access 1 noCap ⟨1, .write, 0, .rlx, 0, none, 1, 0, 0⟩ none 0))],
    ⟨Step.apply (M.init p_big).ref (.access 1 noCap ⟨1, .write, 0, .rlx, 0, none, 1, 0, 0⟩ none 0),
      afterOutside (M.code p_big) (.access 1 noCap ⟨1, .write, 0, .rlx, 0, none, 1, 0, 0⟩ none 0)
        (M.init p_big).ctl, (M.init p_big).uarch, (M.init p_big).timeline⟩, ?_, ?_⟩
  · exact ReachesBy.cons _ (CStep.env (Or.inl hnc) hout) (ReachesBy.refl _)
  · intro hag
    have hmem := hag.1.memorySafe 0 (.access 1 noCap ⟨1, .write, 0, .rlx, 0, none, 1, 0, 0⟩ none 0)
      (by simp [emitted, CEv.emit])
    obtain ⟨husable, -⟩ := hmem
    obtain ⟨hmem1, -⟩ := husable
    change noCap ∈ (M.init p_big).ref.held 1 at hmem1
    rw [hinit] at hmem1
    change noCap ∈ ([] : List Cap) at hmem1
    cases hmem1

end Gabbro.Core.Goal.M1
