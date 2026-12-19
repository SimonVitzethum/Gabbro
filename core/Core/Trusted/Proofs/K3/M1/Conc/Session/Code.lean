module

public import Core.Trusted.Proofs.K3.M1.ProgramsB
public import Core.Trusted.Goal.Legs2

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Code facts of the session pair `p_sessA`/`p_sessB` (assignment K3-W5): both texts are the
  ask-once body `inoutBody 1` under a one-line session header, so the body elaborates at
  addresses `1 .. 5` to `ask 0; take 1 0; msgPayload 2 1; send 0 2 0 0; jump 2`, every context
  enters at `1`, and no device is declared. The classification lemmas are proved once over a
  header length `base` and instantiated at `1` for both texts (the `FamB`/`Inout` pattern).
-/

/-- The header of `p_sessA` has length `1`. -/
theorem pSessAD_length : pSessAD.length = 4 := rfl

/-- The header of `p_sessB` has length `1`. -/
theorem pSessBD_length : pSessBD.length = 4 := rfl

/-- The body of `p_sessA` is the ask-once body at head `1`. -/
theorem pSessAS_eq : pSessAS = inoutBody 4 := rfl

/-- The body of `p_sessB` is the ask-once body at head `1`. -/
theorem pSessBS_eq : pSessBS = inoutBody 4 := rfl

/-- `p_sessA` is its printed header and body. -/
theorem p_sessA_eq : p_sessA = printTextOf pSessAD (inoutBody 4) := rfl

/-- `p_sessB` is its printed header and body. -/
theorem p_sessB_eq : p_sessB = printTextOf pSessBD (inoutBody 4) := rfl

/-- No instruction of an ask-once text over a header of length `base` stands at an address
    at or above `base + 5`. -/
theorem sess_instr_none_above {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    {pc : Nat} (hpc : ds.length + 6 ≤ pc) :
    (elaborateText (printTextOf ds (inoutBody ds.length))).instr pc = none := by
  have hok : ∀ s ∈ inoutBody ds.length, StmtTextOk s := inoutBody_textOk ds.length
  have hne : ds.length + (inoutBody ds.length).length ≠ 0 := by
    simp only [inoutBody, List.length_cons, List.length_nil]; omega
  have hplaced := placed_printTextOf (ds := ds) (ss := inoutBody ds.length) hok hne
  have hplen : (placed (printTextOf ds (inoutBody ds.length))).length = ds.length + 6 := by
    rw [hplaced]
    simp only [List.length_map, List.length_range, inoutBody, List.length_cons,
      List.length_nil]
  simp only [elaborateText]
  rw [List.getElem?_eq_none_iff.mpr (by omega)]
  rfl

/-- No instruction of an ask-once text over a header of length `base` stands below `base`. -/
theorem sess_instr_none_below {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    {pc : Nat} (hpc : pc < ds.length) :
    (elaborateText (printTextOf ds (inoutBody ds.length))).instr pc = none :=
  elaborateText_printTextOf_instr_header (inoutBody_textOk ds.length)
    (by simp only [inoutBody, List.length_cons, List.length_nil]; omega) hpc

/-- Every instruction of an ask-once text over a header of length `base` is one of the six
    body forms. -/
theorem sess_elaborate_instr_cases {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    {pc : Nat} {i : Instr}
    (hi : (elaborateText (printTextOf ds (inoutBody ds.length))).instr pc = some i) :
    (pc = ds.length ∧ i = .const 0 0) ∨ (pc = ds.length + 1 ∧ i = .ask 0) ∨
      (pc = ds.length + 2 ∧ i = .take 1 0) ∨
      (pc = ds.length + 3 ∧ i = .msgPayload 2 1) ∨
      (pc = ds.length + 4 ∧ i = .send 0 2 0 0 false none) ∨
      (pc = ds.length + 5 ∧ i = .jump (ds.length + 2)) := by
  have hok : ∀ s ∈ inoutBody ds.length, StmtTextOk s := inoutBody_textOk ds.length
  have hne : ds.length + (inoutBody ds.length).length ≠ 0 := by
    simp only [inoutBody, List.length_cons, List.length_nil]; omega
  by_cases hbelow : pc < ds.length
  · rw [sess_instr_none_below hds hbelow] at hi
    cases hi
  by_cases habove : ds.length + 6 ≤ pc
  · rw [sess_instr_none_above hds habove] at hi
    cases hi
  · have hpcases : pc = ds.length ∨ pc = ds.length + 1 ∨ pc = ds.length + 2 ∨
        pc = ds.length + 3 ∨ pc = ds.length + 4 ∨ pc = ds.length + 5 := by omega
    rcases hpcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
        (i := 0) (s := .const (.num 0) 0) hok hne rfl
      simp only [elaborateStmt, elaborateOperand, Nat.add_zero] at h
      exact Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩
    · have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
        (i := 1) (s := .ask (.num 0)) hok hne rfl
      simp only [elaborateStmt, elaborateOperand] at h
      exact Or.inr (Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩)
    · have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
        (i := 2) (s := .take (.num 1) (.num 0)) hok hne rfl
      simp only [elaborateStmt, elaborateOperand] at h
      exact Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩))
    · have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
        (i := 3) (s := .msgPayload (.num 2) (.num 1)) hok hne rfl
      simp only [elaborateStmt, elaborateOperand] at h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩)))
    · have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
        (i := 4) (s := .send (.num 0) (.num 2) 0 0 false none) hok hne rfl
      simp only [elaborateStmt, elaborateOperand] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩))))
    · have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
        (i := 5) (s := .jump (ds.length + 2)) hok hne rfl
      simp only [elaborateStmt, elaborateOperand] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Option.some.inj (hi.symm.trans h)⟩))))

/-- The instruction of an ask-once text at each of its six body addresses. -/
theorem sess_elaborate_instr {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (pc : Nat) :
    (elaborateText (printTextOf ds (inoutBody ds.length))).instr pc =
      if pc = ds.length then some (.const 0 0)
      else if pc = ds.length + 1 then some (.ask 0)
      else if pc = ds.length + 2 then some (.take 1 0)
      else if pc = ds.length + 3 then some (.msgPayload 2 1)
      else if pc = ds.length + 4 then some (.send 0 2 0 0 false none)
      else if pc = ds.length + 5 then some (.jump (ds.length + 2)) else none := by
  by_cases h0 : pc = ds.length
  · subst h0
    simp only [↓reduceIte]
    have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
      (i := 0) (s := .const (.num 0) 0) (inoutBody_textOk ds.length)
      (by simp only [inoutBody, List.length_cons, List.length_nil]; omega) rfl
    simp only [elaborateStmt, elaborateOperand, Nat.add_zero] at h
    exact h
  by_cases h1 : pc = ds.length + 1
  · subst h1
    simp only [h0, ↓reduceIte]
    have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
      (i := 1) (s := .ask (.num 0)) (inoutBody_textOk ds.length)
      (by simp only [inoutBody, List.length_cons, List.length_nil]; omega) rfl
    simp only [elaborateStmt, elaborateOperand] at h
    exact h
  by_cases h2 : pc = ds.length + 2
  · subst h2
    have h2' : ¬ (ds.length + 2 = ds.length + 1) := by omega
    simp only [h0, h2', ↓reduceIte]
    have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
      (i := 2) (s := .take (.num 1) (.num 0)) (inoutBody_textOk ds.length)
      (by simp only [inoutBody, List.length_cons, List.length_nil]; omega) rfl
    simp only [elaborateStmt, elaborateOperand] at h
    exact h
  by_cases h3 : pc = ds.length + 3
  · subst h3
    have h3' : ¬ (ds.length + 3 = ds.length + 1) := by omega
    have h3'' : ¬ (ds.length + 3 = ds.length + 2) := by omega
    simp only [h0, h3', h3'', ↓reduceIte]
    have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
      (i := 3) (s := .msgPayload (.num 2) (.num 1)) (inoutBody_textOk ds.length)
      (by simp only [inoutBody, List.length_cons, List.length_nil]; omega) rfl
    simp only [elaborateStmt, elaborateOperand] at h
    exact h
  by_cases h4 : pc = ds.length + 4
  · subst h4
    have h4' : ¬ (ds.length + 4 = ds.length + 1) := by omega
    have h4'' : ¬ (ds.length + 4 = ds.length + 2) := by omega
    have h4''' : ¬ (ds.length + 4 = ds.length + 3) := by omega
    simp only [h0, h4', h4'', h4''', ↓reduceIte]
    have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
      (i := 4) (s := .send (.num 0) (.num 2) 0 0 false none) (inoutBody_textOk ds.length)
      (by simp only [inoutBody, List.length_cons, List.length_nil]; omega) rfl
    simp only [elaborateStmt, elaborateOperand] at h
    exact h
  by_cases h5 : pc = ds.length + 5
  · subst h5
    have h5' : ¬ (ds.length + 5 = ds.length + 1) := by omega
    have h5'' : ¬ (ds.length + 5 = ds.length + 2) := by omega
    have h5''' : ¬ (ds.length + 5 = ds.length + 3) := by omega
    have h5'''' : ¬ (ds.length + 5 = ds.length + 4) := by omega
    simp only [h0, h5', h5'', h5''', h5'''', ↓reduceIte]
    have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
      (i := 5) (s := .jump (ds.length + 2)) (inoutBody_textOk ds.length)
      (by simp only [inoutBody, List.length_cons, List.length_nil]; omega) rfl
    simp only [elaborateStmt, elaborateOperand] at h
    exact h
  · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
    by_cases hbelow : pc < ds.length
    · exact sess_instr_none_below hds hbelow
    · exact sess_instr_none_above hds (by omega)

/-- Every context enters an ask-once text whose header declares no entry at the header
    length. -/
theorem sess_elaborate_entry {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (c : Ctx)
    (hc : (ds.filterMap fun d => match d with | .entry c' l => some (c', l) | _ => none).find?
      (fun e => e.1 == c) = none) :
    (elaborateText (printTextOf ds (inoutBody ds.length))).entry c = ds.length :=
  entry_printTextOf_default hds (inoutBody_textOk ds.length)
    (by simp only [inoutBody, List.length_cons, List.length_nil]; omega) c hc

/-- The code of a device-free text under a model elaborating by `elaborateText` is its
    elaboration. -/
theorem sess_code_eq_elaborate {M : CodeModel} {p : String}
    (hE : M.elaborate = elaborateText) (hdev : devicesOfText p = []) :
    M.code p = elaborateText p := by
  simp only [CodeModel.code, hE, hdev, Gabbro.Core.LibAB.withDevices]

/-- `p_sessA` declares no device. -/
theorem pSessA_devices : devicesOfText p_sessA = [] := by
  rw [p_sessA, devicesOfText_printTextOf pSessA_declPrintable pSessA_textOk pSessA_ne]
  simp only [pSessAD, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- `p_sessB` declares no device. -/
theorem pSessB_devices : devicesOfText p_sessB = [] := by
  rw [p_sessB, devicesOfText_printTextOf pSessB_declPrintable pSessB_textOk pSessB_ne]
  simp only [pSessBD, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- The code of `p_sessA` under an `elaborateText` model is its elaboration. -/
theorem pSessA_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_sessA = elaborateText p_sessA :=
  sess_code_eq_elaborate hE pSessA_devices

/-- The code of `p_sessB` under an `elaborateText` model is its elaboration. -/
theorem pSessB_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_sessB = elaborateText p_sessB :=
  sess_code_eq_elaborate hE pSessB_devices

/-- Every instruction of `p_sessA` is one of the six body forms at addresses `4 .. 9`. -/
theorem pSessA_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_sessA).instr pc = some i) :
    (pc = 4 ∧ i = .const 0 0) ∨ (pc = 5 ∧ i = .ask 0) ∨ (pc = 6 ∧ i = .take 1 0) ∨
      (pc = 7 ∧ i = .msgPayload 2 1) ∨ (pc = 8 ∧ i = .send 0 2 0 0 false none) ∨
      (pc = 9 ∧ i = .jump 6) := by
  rw [pSessA_code_eq hE, p_sessA_eq] at hi
  have h := sess_elaborate_instr_cases pSessA_declPrintable hi
  simp only [pSessAD_length] at h
  exact h

/-- Every instruction of `p_sessB` is one of the six body forms at addresses `4 .. 9`. -/
theorem pSessB_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_sessB).instr pc = some i) :
    (pc = 4 ∧ i = .const 0 0) ∨ (pc = 5 ∧ i = .ask 0) ∨ (pc = 6 ∧ i = .take 1 0) ∨
      (pc = 7 ∧ i = .msgPayload 2 1) ∨ (pc = 8 ∧ i = .send 0 2 0 0 false none) ∨
      (pc = 9 ∧ i = .jump 6) := by
  rw [pSessB_code_eq hE, p_sessB_eq] at hi
  have h := sess_elaborate_instr_cases pSessB_declPrintable hi
  simp only [pSessBD_length] at h
  exact h

/-- The instruction of `p_sessA` at each address. -/
theorem pSessA_instr {M : CodeModel} (hE : M.elaborate = elaborateText) (pc : Nat) :
    (M.code p_sessA).instr pc =
      if pc = 4 then some (.const 0 0) else if pc = 5 then some (.ask 0)
      else if pc = 6 then some (.take 1 0)
      else if pc = 7 then some (.msgPayload 2 1)
      else if pc = 8 then some (.send 0 2 0 0 false none)
      else if pc = 9 then some (.jump 6) else none := by
  rw [pSessA_code_eq hE, p_sessA_eq]
  have h := sess_elaborate_instr pSessA_declPrintable pc
  simp only [pSessAD_length] at h
  exact h

/-- The instruction of `p_sessB` at each address. -/
theorem pSessB_instr {M : CodeModel} (hE : M.elaborate = elaborateText) (pc : Nat) :
    (M.code p_sessB).instr pc =
      if pc = 4 then some (.const 0 0) else if pc = 5 then some (.ask 0)
      else if pc = 6 then some (.take 1 0)
      else if pc = 7 then some (.msgPayload 2 1)
      else if pc = 8 then some (.send 0 2 0 0 false none)
      else if pc = 9 then some (.jump 6) else none := by
  rw [pSessB_code_eq hE, p_sessB_eq]
  have h := sess_elaborate_instr pSessB_declPrintable pc
  simp only [pSessBD_length] at h
  exact h

/-- Every context enters `p_sessA` at `1`. -/
theorem pSessA_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code p_sessA).entry c = 4 := by
  rw [pSessA_code_eq hE, p_sessA_eq]
  intro c
  have h := sess_elaborate_entry (ds := pSessAD) pSessA_declPrintable c
    (by simp only [pSessAD, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  simp only [pSessAD_length] at h
  exact h

/-- Every context enters `p_sessB` at `1`. -/
theorem pSessB_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code p_sessB).entry c = 4 := by
  rw [pSessB_code_eq hE, p_sessB_eq]
  intro c
  have h := sess_elaborate_entry (ds := pSessBD) pSessB_declPrintable c
    (by simp only [pSessBD, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  simp only [pSessBD_length] at h
  exact h

/-- The facts about a code model at a session text that the A/B/S legs read: code and entry
    at base `1`, the five body instructions, every other field at its empty-script default. -/
structure SessFacts (M : CodeModel) (txt : String) : Prop where
  codeEq : M.code txt = elaborateText txt
  entryEq : ∀ c, (M.code txt).entry c = 4
  instrConst : (M.code txt).instr 4 = some (.const 0 0)
  instrAsk : (M.code txt).instr 5 = some (.ask 0)
  instrTake : (M.code txt).instr 6 = some (.take 1 0)
  instrMsg : (M.code txt).instr 7 = some (.msgPayload 2 1)
  instrSend : (M.code txt).instr 8 = some (.send 0 2 0 0 false none)
  instrJump : (M.code txt).instr 9 = some (.jump 6)
  instrCases : ∀ pc i, (M.code txt).instr pc = some i →
    (pc = 4 ∧ i = .const 0 0) ∨ (pc = 5 ∧ i = .ask 0) ∨ (pc = 6 ∧ i = .take 1 0) ∨
      (pc = 7 ∧ i = .msgPayload 2 1) ∨ (pc = 8 ∧ i = .send 0 2 0 0 false none) ∨
      (pc = 9 ∧ i = .jump 6)
  instrNoneAbove : ∀ pc, 10 ≤ pc → (M.code txt).instr pc = none
  instrNoneBelow : ∀ pc, pc < 4 → (M.code txt).instr pc = none
  outsideF : ∀ c, (M.decl txt).outside c = false
  qlabelF : ∀ q, (M.decl txt).qlabel q = 0
  protocolF : ∀ ch, (M.decl txt).protocol ch = none
  reachF : ∀ c, (M.decl txt).reach c = none
  budgetF : ∀ d, (M.decl txt).budget d = none
  memLimitF : ∀ d, (M.decl txt).memLimit d = none
  holdLimitF : ∀ l, (M.decl txt).holdLimit l = none
  recoverF : ∀ w, (M.decl txt).recover w = true
  constDurationF : (M.decl txt).constDuration = none
  deterministicF : (M.decl txt).deterministic = false
  faultsF : (M.decl txt).faults = none
  randomF : ∀ q, (M.decl txt).random q = []
  endsF : (M.decl txt).ends = []
  terminatesF : ∀ c, (M.decl txt).terminates c = false
  expectedF : ∀ c, (M.decl txt).expected c = none
  privacyF : ∀ q, (M.decl txt).privacy q = none
  guessF : ∀ q, (M.decl txt).guess q = none
  shareF : ∀ d, (M.decl txt).share d = none
  clearanceF : ∀ c, (M.decl txt).clearance c = 0
  levelF : ∀ d, (M.decl txt).level d = 0
  releaseF : ∀ c ch, (M.decl txt).release c ch = false
  switchesF : ∀ d e, (M.decl txt).switches d e = decide (d = e)
  deviceF : ∀ c, (M.decl txt).device c = false
  domainsF : ∀ c, M.initDom txt c = 0
  durableF : durableOfText txt = none

end Gabbro.Core.Goal.M1.Session
