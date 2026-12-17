module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.RunsA
public import Core.Trusted.Proofs.Platform.Hardware

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The ground facts of the five F1 programs: code and entry from the transport, the
  declaration fields the machine-A legs read, the selected catalogue rows and joint
  hardware witnesses.  `p_det`, `p_fault`, `p_share`, `p_secret` have their head at line
  `1` and send label `0` on channel `0`; `p_blind` has its head at line `2`, send label `1`
  on channel `1`.
-/

/-- The declaration fields of an F1 program the A legs read, at the given question-label
    and level functions. -/
def F1DeclFacts (decl : Decl) (qlab lev : Nat → Nat) : Prop :=
  (∀ c, decl.outside c = false) ∧ (∀ q, decl.qlabel q = qlab q) ∧
  (∀ ch, decl.protocol ch = none) ∧ (∀ c, decl.reach c = none) ∧
  (∀ d, decl.budget d = none) ∧ (∀ d, decl.memLimit d = none) ∧
  (∀ l, decl.holdLimit l = none) ∧ (∀ w, decl.recover w = true) ∧
  decl.constDuration = none ∧ (∀ q, decl.random q = []) ∧ decl.ends = [] ∧
  (∀ c, decl.terminates c = false) ∧ (∀ c, decl.expected c = none) ∧
  (∀ q, decl.privacy q = none) ∧ (∀ q, decl.guess q = none) ∧
  (∀ d, decl.level d = lev d) ∧ (∀ c, decl.clearance c = 0) ∧
  (∀ c ch, decl.release c ch = false)

/-- The instruction formula of a two-line sending-loop body under a printed header:
    the send at the head, the jump back just past it, nothing else. -/
theorem f1_instr_formula {ds : List DeclLine} {ss : List Stmt} {Ls K Ch : Nat}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0)
    (hK : ds.length = K) (hlen : ss.length = 2)
    (h0 : ss[0]? = some (.send (.num 0) (.num 0) Ls Ch false none))
    (h1 : ss[1]? = some (.jump K)) :
    ∀ pc, (elaborateText (printTextOf ds ss)).instr pc =
      if pc = K then some (.send 0 0 Ls Ch false none)
      else if pc = K + 1 then some (.jump K) else none := by
  intro pc
  by_cases hpc : pc = K
  · subst hpc
    have h := elaborateText_printTextOf_instr hss hne h0
    simp only [Nat.add_zero, hK, ↓reduceIte] at h ⊢
    exact h
  · by_cases hpc1 : pc = K + 1
    · subst hpc1
      have h := elaborateText_printTextOf_instr hss hne h1
      have hne0 : ¬ (K + 1 = K) := by omega
      simp only [hne0, ↓reduceIte] at h ⊢
      rw [hK] at h
      exact h
    · simp only [hpc, hpc1, ↓reduceIte]
      by_cases hlt : pc < ds.length
      · exact elaborateText_printTextOf_instr_header hss hne hlt
      · have hge : ds.length + 2 ≤ pc := by omega
        have hnone : (placed (printTextOf ds ss))[pc]? = none := by
          rw [placed_printTextOf hss hne]
          apply List.getElem?_eq_none_iff.mpr
          simp only [List.length_map, List.length_range, hlen]
          omega
        simp only [elaborateText, hnone, Option.bind_none]

/-- Every instruction of a two-line sending-loop body is the send or the jump. -/
theorem f1_instr_cases_of_formula {code : Code} {K Ls Ch : Nat}
    (hf : ∀ pc, code.instr pc =
      if pc = K then some (.send 0 0 Ls Ch false none)
      else if pc = K + 1 then some (.jump K) else none) :
    ∀ pc i, code.instr pc = some i →
      (pc = K ∧ i = .send 0 0 Ls Ch false none) ∨ (pc = K + 1 ∧ i = .jump K) := by
  intro pc i hi
  rw [hf pc] at hi
  by_cases h0 : pc = K
  · subst h0
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h1 : pc = K + 1
    · subst h1
      simp only [h0, ↓reduceIte, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr ⟨rfl, hi.symm⟩
    · simp only [h0, h1, ↓reduceIte] at hi
      cases hi

/-- The head of `p_det` supplies no entry declaration, so every context enters at `1`. -/
theorem pDet_entry : ∀ c, (elaborateText p_det).entry c = 1 := by
  intro c
  have h := entry_printTextOf_default pDet_declPrintable pDet_textOk pDet_ne c (by rfl)
  show (elaborateText (printTextOf pDetD pDetS)).entry c = 1
  exact h

/-- The head of `p_fault` supplies no entry declaration, so every context enters at `1`. -/
theorem pFault_entry : ∀ c, (elaborateText p_fault).entry c = 1 := by
  intro c
  have h := entry_printTextOf_default pFault_declPrintable pFault_textOk pFault_ne c
    (by rfl)
  show (elaborateText (printTextOf pFaultD pFaultS)).entry c = 1
  exact h

/-- The head of `p_share` supplies no entry declaration, so every context enters at `1`. -/
theorem pShare_entry : ∀ c, (elaborateText p_share).entry c = 1 := by
  intro c
  have h := entry_printTextOf_default pShare_declPrintable pShare_textOk pShare_ne c
    (by rfl)
  show (elaborateText (printTextOf pShareD pShareS)).entry c = 1
  exact h

/-- The head of `p_secret` supplies no entry declaration, so every context enters at `1`. -/
theorem pSecret_entry : ∀ c, (elaborateText p_secret).entry c = 1 := by
  intro c
  have h := entry_printTextOf_default pSecret_declPrintable pSecret_textOk pSecret_ne c
    (by rfl)
  show (elaborateText (printTextOf pSecretD pSecretS)).entry c = 1
  exact h

/-- The head of `p_blind` supplies no entry declaration, so every context enters at `2`. -/
theorem pBlind_entry : ∀ c, (elaborateText p_blind).entry c = 2 := by
  intro c
  have h := entry_printTextOf_default pBlind_declPrintable pBlind_textOk pBlind_ne c
    (by rfl)
  show (elaborateText (printTextOf pBlindD pBlindS)).entry c = 2
  exact h

/-- The instructions of `p_det`. -/
theorem pDet_instr : ∀ pc, (elaborateText p_det).instr pc =
    if pc = 1 then some (.send 0 0 0 0 false none)
    else if pc = 2 then some (.jump 1) else none :=
  f1_instr_formula pDet_textOk pDet_ne rfl rfl (by rfl) (by rfl)

/-- The instructions of `p_fault`. -/
theorem pFault_instr : ∀ pc, (elaborateText p_fault).instr pc =
    if pc = 1 then some (.send 0 0 0 0 false none)
    else if pc = 2 then some (.jump 1) else none :=
  f1_instr_formula pFault_textOk pFault_ne rfl rfl (by rfl) (by rfl)

/-- The instructions of `p_share`. -/
theorem pShare_instr : ∀ pc, (elaborateText p_share).instr pc =
    if pc = 1 then some (.send 0 0 0 0 false none)
    else if pc = 2 then some (.jump 1) else none :=
  f1_instr_formula pShare_textOk pShare_ne rfl rfl (by rfl) (by rfl)

/-- The instructions of `p_secret`. -/
theorem pSecret_instr : ∀ pc, (elaborateText p_secret).instr pc =
    if pc = 1 then some (.send 0 0 0 0 false none)
    else if pc = 2 then some (.jump 1) else none :=
  f1_instr_formula pSecret_textOk pSecret_ne rfl rfl (by rfl)
    (by rfl)

/-- The instructions of `p_blind`. -/
theorem pBlind_instr : ∀ pc, (elaborateText p_blind).instr pc =
    if pc = 2 then some (.send 0 0 1 1 false none)
    else if pc = 3 then some (.jump 2) else none :=
  f1_instr_formula pBlind_textOk pBlind_ne rfl rfl (by rfl) (by rfl)

/-- The code of an F1 program under a model with the trusted elaboration is its
    elaboration: no devices are declared. -/
theorem f1_code_eq_elaborate {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {p : String} (hdev : devicesOfText p = []) : M.code p = elaborateText p := by
  simp only [CodeModel.code, hE p, hdev, Gabbro.Core.LibAB.withDevices]

/-- No F1 program declares devices. -/
theorem pDet_devices : devicesOfText p_det = [] := by
  simp only [p_det, devicesOfText_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
  simp only [pDetD]
  rfl

theorem pFault_devices : devicesOfText p_fault = [] := by
  simp only [p_fault, devicesOfText_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
  simp only [pFaultD]
  rfl

theorem pShare_devices : devicesOfText p_share = [] := by
  simp only [p_share, devicesOfText_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
  simp only [pShareD]
  rfl

theorem pSecret_devices : devicesOfText p_secret = [] := by
  simp only [p_secret, devicesOfText_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
  simp only [pSecretD]
  rfl

theorem pBlind_devices : devicesOfText p_blind = [] := by
  simp only [p_blind, devicesOfText_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
  simp only [pBlindD]
  rfl

/-- Every context of each F1 program starts in domain `0`. -/
theorem pDet_domains : ∀ c, domainsOfText p_det c = 0 := by
  intro c
  simp only [p_det, domainsOfText_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
  simp only [pDetD]
  rfl

theorem pFault_domains : ∀ c, domainsOfText p_fault c = 0 := by
  intro c
  simp only [p_fault, domainsOfText_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
  simp only [pFaultD]
  rfl

theorem pShare_domains : ∀ c, domainsOfText p_share c = 0 := by
  intro c
  simp only [p_share, domainsOfText_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
  simp only [pShareD]
  rfl

theorem pSecret_domains : ∀ c, domainsOfText p_secret c = 0 := by
  intro c
  simp only [p_secret, domainsOfText_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
  simp only [pSecretD]
  rfl

theorem pBlind_domains : ∀ c, domainsOfText p_blind c = 0 := by
  intro c
  simp only [p_blind, domainsOfText_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
  simp only [pBlindD]
  rfl

/-- The selected rows of an F1 program: the text rows (none for the five programs), the
    keyed-operation and comparison rows (absent: the body is a send and a jump), the blind
    rows when the host contract is blind, row `7` always, and row `3` when no faults are
    declared. -/
theorem f1_rowsOf {M : CodeModel} {p : String} {K Ls Ch : Nat} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hdev : devicesOfText p = [])
    (hcode : ∀ pc i, (M.code p).instr pc = some i →
      (pc = K ∧ i = .send 0 0 Ls Ch false none) ∨ (pc = K + 1 ∧ i = .jump K))
    (hrowsText : rowsOfText p = []) :
    M.rowsOf p = (if ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false = true
        then [5, 15] else []) ++ [7] ++ (if (M.decl p).faults = none then [3] else []) := by
  have hcode' := hcode
  have hmac : ¬ ((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := hcode' pc _ hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := hcode' pc _ hpc <;> cases hcontra
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, List.nil_append,
    List.append_nil]

/-- The host contract of `p_det` (and of the other generic F1 programs) is not blind. -/
theorem f1_blind_false_of_os_zero {p : String} (hos : osOfText p = 0) :
    ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false = false := by
  rw [hos]
  rfl

theorem pDet_rowsOf {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q) :
    M.rowsOf p_det = [7, 3, 18] := by
  have hf : (Decl.ofText p_det).faults = none := by
    simp only [p_det, decl_faults_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  rw [f1_rowsOf hE pDet_devices
    (fun pc i hi => f1_instr_cases_of_formula (code := M.code p_det) (K := 1) (Ls := 0)
      (by rw [f1_code_eq_elaborate hE pDet_devices]; exact pDet_instr) pc i hi)
    pDet_text.2.1]
  have hfM : (M.decl p_det).faults = none := hf
  simp only [f1_blind_false_of_os_zero pDet_text.2.2.1, hfM, ↓reduceIte, Bool.false_eq_true,
    ite_false, List.nil_append, List.append_nil]
  rfl

theorem pShare_rowsOf {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q) :
    M.rowsOf p_share = [7, 3, 18] := by
  have hf : (Decl.ofText p_share).faults = none := by
    simp only [p_share, decl_faults_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  rw [f1_rowsOf hE pShare_devices
    (fun pc i hi => f1_instr_cases_of_formula (code := M.code p_share) (K := 1) (Ls := 0)
      (by rw [f1_code_eq_elaborate hE pShare_devices]; exact pShare_instr) pc i hi)
    pShare_text.2.1]
  have hfM : (M.decl p_share).faults = none := hf
  simp only [f1_blind_false_of_os_zero pShare_text.2.2.1, hfM, ↓reduceIte, Bool.false_eq_true,
    ite_false, List.nil_append, List.append_nil]
  rfl

theorem pSecret_rowsOf {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q) :
    M.rowsOf p_secret = [7, 3, 18] := by
  have hf : (Decl.ofText p_secret).faults = none := by
    simp only [p_secret, decl_faults_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
    simp only [pSecretD]
    rfl
  rw [f1_rowsOf hE pSecret_devices
    (fun pc i hi => f1_instr_cases_of_formula (code := M.code p_secret) (K := 1) (Ls := 0)
      (by rw [f1_code_eq_elaborate hE pSecret_devices]; exact pSecret_instr) pc i hi)
    pSecret_text.2.1]
  have hfM : (M.decl p_secret).faults = none := hf
  simp only [f1_blind_false_of_os_zero pSecret_text.2.2.1, hfM, ↓reduceIte, Bool.false_eq_true,
    ite_false, List.nil_append, List.append_nil]
  rfl

theorem pFault_rowsOf {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q) :
    M.rowsOf p_fault = [7, 18] := by
  have hf : ¬ (Decl.ofText p_fault).faults = none := by
    rw [pFault_decl]
    exact Option.some_ne_none _
  rw [f1_rowsOf hE pFault_devices
    (fun pc i hi => f1_instr_cases_of_formula (code := M.code p_fault) (K := 1) (Ls := 0)
      (by rw [f1_code_eq_elaborate hE pFault_devices]; exact pFault_instr) pc i hi)
    pFault_text.2.1]
  have hfM : ¬ (M.decl p_fault).faults = none := hf
  simp only [f1_blind_false_of_os_zero pFault_text.2.2.1, Bool.false_eq_true, ite_false,
    if_neg hfM, List.nil_append, List.append_nil]

theorem pBlind_rowsOf {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q) :
    M.rowsOf p_blind = [5, 15, 7, 3, 18] := by
  have hf : (Decl.ofText p_blind).faults = none := by
    simp only [p_blind, decl_faults_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  have hblind : ((S.osCatalogue (osOfText p_blind)).map fun c => c.io.blind).getD false = true := by
    rw [pBlind_text.2.2.1]
    rfl
  rw [f1_rowsOf hE pBlind_devices
    (fun pc i hi => f1_instr_cases_of_formula (code := M.code p_blind) (K := 2) (Ls := 1)
      (by rw [f1_code_eq_elaborate hE pBlind_devices]; exact pBlind_instr) pc i hi)
    pBlind_text.2.1]
  have hfM : (M.decl p_blind).faults = none := hf
  simp only [hblind, hfM, ↓reduceIte, ite_false, List.nil_append, List.append_nil]
  rfl

/-- Rows `7` and `3` of the fault-free F1 programs hold only of fault-free hardware. -/
theorem f1_rowsHold_faultfree {r : List Nat} {h : Hw}
    (hr : ∀ i ∈ r, (catalogue i).holds h) (h3 : 3 ∈ r) (h7 : 7 ∈ r) :
    h.faults = false ∧ h.cpuFaults = false :=
  ⟨hr 3 h3, hr 7 h7⟩

/-- A joint hardware witness for the F1 rows: platform duties hold, the fault and blind
    host fields are as given, and rows `5`, `15` and `7` hold; row `3` holds exactly when
    the fault field is off. -/
theorem f1_hw_witness (bf bb : Bool) : ∃ h, h.PlatformOk ∧ h.faults = bf ∧
    h.cpuFaults = false ∧ h.crashes = false ∧ h.blindHost = bb ∧
    (catalogue 5).holds h ∧ (catalogue 15).holds h ∧ (catalogue 7).holds h := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, storeBypass := false,
    bufferSampling := false, specBarrier := true, specFollowsCode := true, cpuFaults := false,
    faults := bf, crashes := false, dmaCoherent := true, iommuFlushOnRevoke := true,
    persistAtomic8 := true, blindHost := bb, specWindow := 0 } with hhdef
  have hplat : h.PlatformOk := by
    refine ⟨hh0, ⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl, rfl⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
  refine ⟨h, hplat, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, rfl⟩

/-- Some hardware satisfies the rows of `p_det` (and faults and cpu faults are off). -/
theorem pDet_rowsHold_witness {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q) :
    ∃ h, M.rowsHold p_det h ∧ h.faults = false ∧ h.cpuFaults = false := by
  obtain ⟨h, hplat, hf, hcpu, -, hb, h5, h15, h7⟩ := f1_hw_witness false false
  refine ⟨h, ⟨?_, hplat, ?_⟩, hf, hcpu⟩
  · intro i hi
    rw [pDet_rowsOf hE] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact h7
    · show h.faults = false
      exact hf
  · rw [hb, f1_blind_false_of_os_zero pDet_text.2.2.1]

theorem pShare_rowsHold_witness {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q) :
    ∃ h, M.rowsHold p_share h ∧ h.faults = false ∧ h.cpuFaults = false := by
  obtain ⟨h, hplat, hf, hcpu, -, hb, h5, h15, h7⟩ := f1_hw_witness false false
  refine ⟨h, ⟨?_, hplat, ?_⟩, hf, hcpu⟩
  · intro i hi
    rw [pShare_rowsOf hE] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact h7
    · show h.faults = false
      exact hf
  · rw [hb, f1_blind_false_of_os_zero pShare_text.2.2.1]

theorem pSecret_rowsHold_witness {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q) :
    ∃ h, M.rowsHold p_secret h ∧ h.faults = false ∧ h.cpuFaults = false := by
  obtain ⟨h, hplat, hf, hcpu, -, hb, h5, h15, h7⟩ := f1_hw_witness false false
  refine ⟨h, ⟨?_, hplat, ?_⟩, hf, hcpu⟩
  · intro i hi
    rw [pSecret_rowsOf hE] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact h7
    · show h.faults = false
      exact hf
  · rw [hb, f1_blind_false_of_os_zero pSecret_text.2.2.1]

/-- Some faulting hardware satisfies the rows of `p_fault` (row `7` only). -/
theorem pFault_rowsHold_witness {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q) :
    ∃ h, M.rowsHold p_fault h ∧ h.faults = true ∧ h.cpuFaults = false := by
  obtain ⟨h, hplat, hf, hcpu, -, hb, h5, h15, h7⟩ := f1_hw_witness true false
  refine ⟨h, ⟨?_, hplat, ?_⟩, hf, hcpu⟩
  · intro i hi
    rw [pFault_rowsOf hE] at hi
    simp only [List.mem_singleton] at hi
    subst hi
    exact h7
  · rw [hb, f1_blind_false_of_os_zero pFault_text.2.2.1]

/-- Some blind hardware satisfies the rows of `p_blind`. -/
theorem pBlind_rowsHold_witness {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q) :
    ∃ h, M.rowsHold p_blind h ∧ h.faults = false ∧ h.cpuFaults = false := by
  obtain ⟨h, hplat, hf, hcpu, -, hb, h5, h15, h7⟩ := f1_hw_witness false true
  refine ⟨h, ⟨?_, hplat, ?_⟩, hf, hcpu⟩
  · intro i hi
    rw [pBlind_rowsOf hE] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact h5
    · exact h15
    · exact h7
    · show h.faults = false
      exact hf
  · have hblind : ((S.osCatalogue (osOfText p_blind)).map fun c => c.io.blind).getD false =
        true := by
      rw [pBlind_text.2.2.1]
      rfl
    rw [hb, hblind]


end Gabbro.Core.Goal.M1.FamA
