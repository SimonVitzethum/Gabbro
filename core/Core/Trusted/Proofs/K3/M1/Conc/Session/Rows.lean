module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.Decl
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The catalogue rows of the session pair and a hardware choice holding them
  (assignment K3-W5): rows `[7, 3]` (reliable compute, reliable), as at `p0`; the hardware
  is the fault-free choice of `RefNamed.Common.refHwExists`, whose rows `3, 5, 7, 10, 12, 15`
  all hold. The S rows are `[7, 3, 18]` by definition.
-/

/-- The generic contract is not blind. -/
theorem sess_generic_blind_false :
    ((S.osCatalogue 0).map fun c => c.io.blind).getD false = false := rfl

/-- Row `7` holding forces no cpu faults. -/
theorem sess_rowsHold_cpuFaults {M : CodeModel} {p : String} {h : Hw}
    (hrows : M.rowsHold p h) (h7 : 7 ∈ M.rowsOf p) : h.cpuFaults = false :=
  hrows.1 7 h7

/-- Row `3` holding forces no memory faults. -/
theorem sess_rowsHold_faults {M : CodeModel} {p : String} {h : Hw}
    (hrows : M.rowsHold p h) (h3 : 3 ∈ M.rowsOf p) : h.faults = false :=
  hrows.1 3 h3

/-- The rows of `p_sessA`: rows `7`, `3`, `18`, `20` and the selected rows. -/
theorem pSessA_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_sessA = [7, 3, 18, 20] ++ m1Rows := by
  show rowsOfText p_sessA = [7, 3, 18, 20] ++ m1Rows
  rw [pSessA_text.2.1]
  rfl

/-- The rows of `p_sessB`: rows `7`, `3`, `18`, `20` and the selected rows. -/
theorem pSessB_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_sessB = [7, 3, 18, 20] ++ m1Rows := by
  show rowsOfText p_sessB = [7, 3, 18, 20] ++ m1Rows
  rw [pSessB_text.2.1]
  rfl

/-- The rows of `p_sessA` on S: row `7` twice and row `3`. -/
theorem pSessA_rowsOfS {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOfS p_sessA = [7, 3, 18, 20] ++ m1Rows := by
  simp only [CodeModel.rowsOfS, pSessA_rowsOf hE]

/-- The rows of `p_sessB` on S: row `7` twice and row `3`. -/
theorem pSessB_rowsOfS {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOfS p_sessB = [7, 3, 18, 20] ++ m1Rows := by
  simp only [CodeModel.rowsOfS, pSessB_rowsOf hE]

/-- Holding the rows of `p_sessA` forces fault-free hardware. -/
theorem pSessA_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hr : M.rowsHold p_sessA h) : h.faults = false ∧ h.cpuFaults = false := by
  have h3 : 3 ∈ M.rowsOf p_sessA := by
    rw [pSessA_rowsOf hE]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have h7 : 7 ∈ M.rowsOf p_sessA := by
    rw [pSessA_rowsOf hE]; exact List.mem_cons_self
  exact ⟨sess_rowsHold_faults hr h3, sess_rowsHold_cpuFaults hr h7⟩

/-- Holding the rows of `p_sessB` forces fault-free hardware. -/
theorem pSessB_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hr : M.rowsHold p_sessB h) : h.faults = false ∧ h.cpuFaults = false := by
  have h3 : 3 ∈ M.rowsOf p_sessB := by
    rw [pSessB_rowsOf hE]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have h7 : 7 ∈ M.rowsOf p_sessB := by
    rw [pSessB_rowsOf hE]; exact List.mem_cons_self
  exact ⟨sess_rowsHold_faults hr h3, sess_rowsHold_cpuFaults hr h7⟩

"/-- One fault-free hardware choice holds the selected rows of both session texts. -/
theorem sess_rowsHold_exists {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_sessA h ∧ M.rowsHold p_sessB h ∧ h.faults = false ∧
      h.cpuFaults = false ∧ h.crashes = false ∧ h.pageWords = 512 ∧ h.specWindow = 0 ∧
      h.storeBypass = false ∧ h.bufferSampling = false ∧ h.specBarrier = true ∧
      h.specFollowsCode = true ∧ h.dur = (fun _ _ _ => 1) ∧ h.touch = (fun _ _ _ => 0) := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, storeBypass := false,
    bufferSampling := false, specBarrier := true, specFollowsCode := true,
    cpuFaults := false, faults := false, crashes := false, dmaCoherent := true,
    iommuFlushOnRevoke := true, persistAtomic8 := true, blindHost := false,
    specWindow := 0, imageIntact := true, fair := true, fairBound := 1,
    authenticLink := true, noUndeclaredAccess := true, residentPrivate := true,
    noPhysicalObservation := true, noRestore := true } with hhdef
  have hplat : h.PlatformOk := by
    refine ⟨hh0, ⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
  have hholds : ∀ i ∈ [7, 3, 18, 20] ++ m1Rows, (catalogue i).holds h := by
    intro i hi
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      at hi
    rcases hi with rfl | rfl | rfl | rfl | hi
    · show h.cpuFaults = false
      rfl
    · show h.faults = false
      rfl
    · show h.imageIntact = true
      rfl
    · show h.authenticLink = true
      rfl
    · simp only [m1Rows, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, Nat.zero_lt_one⟩
      · rfl
      · rfl
      · rfl
      · rfl
  have hA : M.rowsHold p_sessA h := by
    refine ⟨fun i hi => ?_, hplat, ?_⟩
    · rw [pSessA_rowsOf hE] at hi
      exact hholds i hi
    · rw [pSessA_text.2.2.1]
      exact sess_generic_blind_false.symm
  have hB : M.rowsHold p_sessB h := by
    refine ⟨fun i hi => ?_, hplat, ?_⟩
    · rw [pSessB_rowsOf hE] at hi
      exact hholds i hi
    · rw [pSessB_text.2.2.1]
      exact sess_generic_blind_false.symm
  exact ⟨h, hA, hB, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Goal.M1.Session
