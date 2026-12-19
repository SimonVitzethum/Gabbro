module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.Templates
public import Core.Trusted.Proofs.K3.HardwareChoice

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Declaration, row and hardware facts for the probabilistic programs on S (assignment K3-W9):
  the fields of their images under the (E) and (S) assumptions, the rows they select, and the
  hardware witnesses of `hwOkS` for the nonvacuous witnesses.
-/

/-- Every instruction of a printed header/body text stands at a body line, as the elaboration
    of that body's statement. -/
theorem instr_cases_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) :
    ∀ pc i, (elaborateText (printTextOf ds ss)).instr pc = some i →
      ∃ s ∈ ss, ∃ j, pc = ds.length + j ∧
        i = elaborateStmt (namedRegs (printTextOf ds ss)) s := by
  intro pc i hi
  have hplaced := placed_printTextOf hss hne
  have hlen : (placed (printTextOf ds ss)).length = ds.length + ss.length := by
    rw [hplaced]
    simp only [List.length_map, List.length_range]
  have hlt : pc < ds.length + ss.length := by
    by_contra hge
    have hnone : (placed (printTextOf ds ss))[pc]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [hlen]; omega)
    simp only [elaborateText, hnone, Option.bind_none] at hi
    cases hi
  by_cases hhead : pc < ds.length
  · have hnone : (placed (printTextOf ds ss))[pc]? =
        some ((none, none) : Option Instr × Option Nat) := by
      rw [hplaced, List.getElem?_map, List.getElem?_range hlt]
      simp only [hhead, ↓reduceIte, Option.map_some]
    simp only [elaborateText, hnone, Option.bind_none] at hi
    cases hi
  · obtain ⟨s, hs, hseq⟩ : ∃ s ∈ ss, ss[pc - ds.length]? = some s := by
      have hj : pc - ds.length < ss.length := by omega
      exact ⟨ss[pc - ds.length]'hj, List.getElem_mem hj, List.getElem?_eq_getElem hj⟩
    have hget : (placed (printTextOf ds ss))[pc]? =
        some (some (elaborateStmt (namedRegs (printTextOf ds ss)) s), some pc) := by
      rw [hplaced, List.getElem?_map, List.getElem?_range hlt]
      simp only [Option.map_some, hhead, ↓reduceIte, hseq, Option.getD_some]
    simp only [elaborateText, hget, Option.bind_some, Option.some.injEq] at hi
    exact ⟨s, hs, pc - ds.length, by omega, hi.symm⟩

/-- The rows of a printed program with no declared rows: none are selected, and none are
    added for it. -/
theorem rowsOf_printTextOf {M : CodeModel} {p : String} {ds : List DeclLine} {ss : List Stmt}
    (hE : M.elaborate = elaborateText) (hp : p = printTextOf ds ss)
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0)
    (hdev : devicesOfText p = []) (hrows : rowsOfText p = [])
    (hfaults : (Decl.ofText p).faults = none) (hblind : osOfText p = 0)
    (hspec : ∀ s ∈ ss, ∀ names, ∀ i, elaborateStmt names s = i →
      (∀ r k d pu, i ≠ .mac r k d pu) ∧ (∀ k n pu al, i ≠ .crypto k n pu al) ∧
      (∀ k d, i ≠ .wrap k d) ∧ (∀ k sz lb pu ly ex, i ≠ .alloc k sz lb 1 pu ly ex) ∧
      (∀ k st sz lb pu ly ex, i ≠ .allocS k st sz lb 1 pu ly ex) ∧
      (∀ r a b, i ≠ .ctEq r a b)) :
    M.rowsOf p = [] := by
  simp only [CodeModel.rowsOf, hrows]

/-- `p_ends` declares no device, whatever its model. -/
theorem ends_devices : devicesOfText p_ends = [] := by
  simp only [p_ends, devicesOfText_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- `p_term` declares no device, whatever its model. -/
theorem term_devices : devicesOfText p_term = [] := by
  simp only [p_term, devicesOfText_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
  simp only [pTermD]
  rfl

/-- `p_priv` declares no device, whatever its model. -/
theorem priv_devices : devicesOfText p_priv = [] := by
  simp only [p_priv, devicesOfText_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
  simp only [pPrivD]
  rfl

/-- `p_guess` declares no device, whatever its model. -/
theorem guess_devices : devicesOfText p_guess = [] := by
  simp only [p_guess, devicesOfText_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
  simp only [pGuessD]
  rfl

/-- The fault declaration of `p_ends` is none. -/
theorem ends_faults : (Decl.ofText p_ends).faults = none := by
  simp only [p_ends, decl_faults_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- The fault declaration of `p_term` is none. -/
theorem term_faults : (Decl.ofText p_term).faults = none := by
  simp only [p_term, decl_faults_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
  simp only [pTermD]
  rfl

/-- The fault declaration of `p_priv` is none. -/
theorem priv_faults : (Decl.ofText p_priv).faults = none := by
  simp only [p_priv, decl_faults_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
  simp only [pPrivD]
  rfl

/-- The fault declaration of `p_guess` is none. -/
theorem guess_faults : (Decl.ofText p_guess).faults = none := by
  simp only [p_guess, decl_faults_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
  simp only [pGuessD]
  rfl

/-- No statement of `p_ends` elaborates to a keyed, wrap, layout-allocation or comparison
    instruction. -/
theorem ends_nospec : ∀ s ∈ pEndsS, ∀ names, ∀ i, elaborateStmt names s = i →
    (∀ r k d pu, i ≠ .mac r k d pu) ∧ (∀ k n pu al, i ≠ .crypto k n pu al) ∧
    (∀ k d, i ≠ .wrap k d) ∧ (∀ k sz lb pu ly ex, i ≠ .alloc k sz lb 1 pu ly ex) ∧
    (∀ k st sz lb pu ly ex, i ≠ .allocS k st sz lb 1 pu ly ex) ∧
    (∀ r a b, i ≠ .ctEq r a b) := by
  intro s hs names i hi
  simp only [pEndsS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [elaborateStmt, elaborateOperand] at hi <;>
    subst hi <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact fun _ _ _ _ _ _ _ h => by cases h
      | exact fun _ _ _ _ _ _ h => by cases h
      | exact fun _ _ _ _ h => by cases h
      | exact fun _ _ _ h => by cases h
      | exact fun _ _ h => by cases h

/-- No statement of `p_term` elaborates to a keyed, wrap, layout-allocation or comparison
    instruction. -/
theorem term_nospec : ∀ s ∈ pTermS, ∀ names, ∀ i, elaborateStmt names s = i →
    (∀ r k d pu, i ≠ .mac r k d pu) ∧ (∀ k n pu al, i ≠ .crypto k n pu al) ∧
    (∀ k d, i ≠ .wrap k d) ∧ (∀ k sz lb pu ly ex, i ≠ .alloc k sz lb 1 pu ly ex) ∧
    (∀ k st sz lb pu ly ex, i ≠ .allocS k st sz lb 1 pu ly ex) ∧
    (∀ r a b, i ≠ .ctEq r a b) := by
  intro s hs names i hi
  simp only [pTermS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [elaborateStmt, elaborateOperand] at hi <;>
    subst hi <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact fun _ _ _ _ _ _ _ h => by cases h
      | exact fun _ _ _ _ _ _ h => by cases h
      | exact fun _ _ _ _ h => by cases h
      | exact fun _ _ _ h => by cases h
      | exact fun _ _ h => by cases h

end Gabbro.Core.Goal.M1
