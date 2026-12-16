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

/-- The rows of a printed program with no declared rows, no keyed or comparison instruction,
    a non-blind contract and no fault declaration: `7` and `3` are forced. -/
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
    M.rowsOf p = [7, 3] := by
  have hcode : M.code p = elaborateText p := by
    simp only [CodeModel.code, hE, hdev, LibAB.withDevices]
  have hnotspec : ∀ pc i, (M.code p).instr pc = some i →
      (∀ r k d pu, i ≠ .mac r k d pu) ∧ (∀ k n pu al, i ≠ .crypto k n pu al) ∧
      (∀ k d, i ≠ .wrap k d) ∧ (∀ k sz lb pu ly ex, i ≠ .alloc k sz lb 1 pu ly ex) ∧
      (∀ k st sz lb pu ly ex, i ≠ .allocS k st sz lb 1 pu ly ex) ∧
      (∀ r a b, i ≠ .ctEq r a b) := by
    intro pc i hi
    rw [hcode, hp] at hi
    obtain ⟨s, hs, j, -, hsi⟩ := instr_cases_printTextOf hss hne pc i hi
    exact hspec s hs (namedRegs (printTextOf ds ss)) i hsi.symm
  have hmac : ¬ ((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩)
    · exact (hnotspec pc _ hpc).1 r k d pu rfl
    · exact (hnotspec pc _ hpc).2.1 k n pu al rfl
    · exact (hnotspec pc _ hpc).2.2.1 k d rfl
    · exact (hnotspec pc _ hpc).2.2.2.1 k sz lb pu ly ex rfl
    · exact (hnotspec pc _ hpc).2.2.2.2.1 k st sz lb pu ly ex rfl
  have hct : ¬ ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    exact (hnotspec pc _ hpc).2.2.2.2.2 r a b rfl
  have hblind' : ¬ ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false = true := by
    rw [hblind]
    exact Bool.false_ne_true
  have hf2 : (M.decl p).faults = none := hfaults
  simp only [CodeModel.rowsOf, hrows, if_neg hmac, if_neg hct, if_neg hblind', if_pos hf2,
    List.append_nil, List.cons_append, List.nil_append]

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
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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

/-- No statement of `p_priv` elaborates to a keyed, wrap, layout-allocation or comparison
    instruction. -/
theorem priv_nospec : ∀ s ∈ pPrivS, ∀ names, ∀ i, elaborateStmt names s = i →
    (∀ r k d pu, i ≠ .mac r k d pu) ∧ (∀ k n pu al, i ≠ .crypto k n pu al) ∧
    (∀ k d, i ≠ .wrap k d) ∧ (∀ k sz lb pu ly ex, i ≠ .alloc k sz lb 1 pu ly ex) ∧
    (∀ k st sz lb pu ly ex, i ≠ .allocS k st sz lb 1 pu ly ex) ∧
    (∀ r a b, i ≠ .ctEq r a b) := by
  intro s hs names i hi
  simp only [pPrivS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [elaborateStmt, elaborateOperand] at hi <;>
    subst hi <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact fun _ _ _ _ _ _ _ h => by cases h
      | exact fun _ _ _ _ _ _ h => by cases h
      | exact fun _ _ _ _ h => by cases h
      | exact fun _ _ _ h => by cases h
      | exact fun _ _ h => by cases h

/-- No statement of `p_guess` elaborates to a keyed, wrap, layout-allocation or comparison
    instruction. -/
theorem guess_nospec : ∀ s ∈ pGuessS, ∀ names, ∀ i, elaborateStmt names s = i →
    (∀ r k d pu, i ≠ .mac r k d pu) ∧ (∀ k n pu al, i ≠ .crypto k n pu al) ∧
    (∀ k d, i ≠ .wrap k d) ∧ (∀ k sz lb pu ly ex, i ≠ .alloc k sz lb 1 pu ly ex) ∧
    (∀ k st sz lb pu ly ex, i ≠ .allocS k st sz lb 1 pu ly ex) ∧
    (∀ r a b, i ≠ .ctEq r a b) := by
  intro s hs names i hi
  simp only [pGuessS, List.mem_cons, List.not_mem_nil, or_false] at hs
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

/-- The rows `p_ends` selects, under (E): `7` and `3`. -/
theorem ends_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_ends = [7, 3] :=
  rowsOf_printTextOf hE rfl pEnds_textOk pEnds_ne ends_devices pEnds_text.2.1 ends_faults
    pEnds_text.2.2.1 ends_nospec

/-- The rows `p_term` selects, under (E): `7` and `3`. -/
theorem term_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_term = [7, 3] :=
  rowsOf_printTextOf hE rfl pTerm_textOk pTerm_ne term_devices pTerm_text.2.1 term_faults
    pTerm_text.2.2.1 term_nospec

/-- The rows `p_priv` selects, under (E): `7` and `3`. -/
theorem priv_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_priv = [7, 3] :=
  rowsOf_printTextOf hE rfl pPriv_textOk pPriv_ne priv_devices pPriv_text.2.1 priv_faults
    pPriv_text.2.2.1 priv_nospec

/-- The rows `p_guess` selects, under (E): `7` and `3`. -/
theorem guess_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_guess = [7, 3] :=
  rowsOf_printTextOf hE rfl pGuess_textOk pGuess_ne guess_devices pGuess_text.2.1 guess_faults
    pGuess_text.2.2.1 guess_nospec

end Gabbro.Core.Goal.M1
