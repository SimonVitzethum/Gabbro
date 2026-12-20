module

public import Core.Trusted.Proofs.K3.M1.Programs
public import Core.Trusted.Goal.Legs2

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref

/-!
  The sending-loop family F1 over machine B and the bridges (assignment K3-W1b): the five
  programs `p_det`, `p_fault`, `p_share`, `p_secret`, `p_blind` are the sending loop of `p0`
  under a one- or two-line header. This file proves the common code facts over a header
  parameter: a send at the head address `ds.length` and a jump back to it at the next
  address, nothing elsewhere, every context entered at the head. The five programs are the
  instances with their headers and send labels; `p_blind` is the only one whose send
  carries label `1`.
-/

/-- The sending form of the family: a send of registers `0` and `0` at the given label. -/
def f1Send (lbl ch : Nat) : Stmt := .send (.num 0) (.num 0) lbl ch false none

/-- The body of the family under a header of length `head`: the send, then a jump back to
    the head line. -/
def f1Body (head lbl ch : Nat) : List Stmt := [f1Send lbl ch, .jump head]

/-- A family text: the header `ds` over the sending loop whose head is the first body line. -/
def f1Text (ds : List DeclLine) (lbl ch : Nat) : String :=
  printTextOf ds (f1Body ds.length lbl ch)

/-- The elaboration of the sending form, under any register allocation. -/
theorem elaborateStmt_f1Send (names : List (List Char)) (lbl ch : Nat) :
    elaborateStmt names (f1Send lbl ch) = .send 0 0 lbl ch false none := rfl

/-- Every form of the family body prints. -/
theorem f1Body_textOk (head lbl ch : Nat) : ∀ s ∈ f1Body head lbl ch, StmtTextOk s := by
  intro s hs
  simp only [f1Body, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

/-- The family text is nonempty: its body has two lines. -/
theorem f1_ne (ds : List DeclLine) (lbl ch : Nat) :
    ds.length + (f1Body ds.length lbl ch).length ≠ 0 := by
  simp only [f1Body, List.length_cons, List.length_nil]; omega

/-- The instruction at the head of a family text is the send. -/
theorem f1_instr_head (ds : List DeclLine) (lbl ch : Nat) :
    (elaborateText (f1Text ds lbl ch)).instr ds.length = some (.send 0 0 lbl ch false none) := by
  have h := elaborateText_printTextOf_instr (f1Body_textOk ds.length lbl ch) (f1_ne ds lbl ch)
    (i := 0) (s := f1Send lbl ch) rfl
  simp only [Nat.add_zero, elaborateStmt_f1Send] at h
  exact h

/-- The instruction after the head of a family text is the jump back to the head. -/
theorem f1_instr_jump (ds : List DeclLine) (lbl ch : Nat) :
    (elaborateText (f1Text ds lbl ch)).instr (ds.length + 1) = some (.jump ds.length) := by
  have h := elaborateText_printTextOf_instr (f1Body_textOk ds.length lbl ch) (f1_ne ds lbl ch)
    (i := 1) (s := .jump ds.length) rfl
  simp only [elaborateStmt] at h
  exact h

/-- No instruction stands at a header address of a family text. -/
theorem f1_instr_none_header {ds : List DeclLine} {lbl ch pc : Nat} (hpc : pc < ds.length) :
    (elaborateText (f1Text ds lbl ch)).instr pc = none :=
  elaborateText_printTextOf_instr_header (f1Body_textOk ds.length lbl ch) (f1_ne ds lbl ch) hpc

/-- No instruction stands past the two body lines of a family text. -/
theorem f1_instr_none_tail {ds : List DeclLine} {lbl ch pc : Nat} (hpc : ds.length + 2 ≤ pc) :
    (elaborateText (f1Text ds lbl ch)).instr pc = none := by
  have hlen : (placed (f1Text ds lbl ch)).length = ds.length + 2 := by
    rw [f1Text, placed_printTextOf (f1Body_textOk ds.length lbl ch) (f1_ne ds lbl ch)]
    simp only [f1Body, List.length_map, List.length_range, List.length_cons, List.length_nil]
  have hnone : (placed (f1Text ds lbl ch))[pc]? = none :=
    List.getElem?_eq_none_iff.mpr (by rw [hlen]; omega)
  simp only [elaborateText, hnone, Option.bind_none]

/-- Every instruction of a family text is the send at the head or the jump after it. -/
theorem f1_elaborate_instr_cases {ds : List DeclLine} {lbl ch pc : Nat} {i : Instr}
    (hi : (elaborateText (f1Text ds lbl ch)).instr pc = some i) :
    (pc = ds.length ∧ i = .send 0 0 lbl ch false none) ∨
      (pc = ds.length + 1 ∧ i = .jump ds.length) := by
  by_cases h0 : pc = ds.length
  · subst h0
    rw [f1_instr_head] at hi
    cases hi
    exact Or.inl ⟨rfl, rfl⟩
  · by_cases h1 : pc = ds.length + 1
    · subst h1
      rw [f1_instr_jump] at hi
      cases hi
      exact Or.inr ⟨rfl, rfl⟩
    · by_cases hlt : pc < ds.length
      · rw [f1_instr_none_header hlt] at hi
        cases hi
      · have hge : ds.length + 2 ≤ pc := by omega
        rw [f1_instr_none_tail hge] at hi
        cases hi

/-- The instruction of a family text at each address. -/
theorem f1_elaborate_instr (ds : List DeclLine) (lbl ch pc : Nat) :
    (elaborateText (f1Text ds lbl ch)).instr pc =
      if pc = ds.length then some (.send 0 0 lbl ch false none)
      else if pc = ds.length + 1 then some (.jump ds.length) else none := by
  by_cases h0 : pc = ds.length
  · subst h0
    simp only [↓reduceIte]
    exact f1_instr_head ds lbl ch
  · by_cases h1 : pc = ds.length + 1
    · subst h1
      simp only [h0, ↓reduceIte]
      exact f1_instr_jump ds lbl ch
    · simp only [h0, h1, ↓reduceIte]
      by_cases hlt : pc < ds.length
      · exact f1_instr_none_header hlt
      · have hge : ds.length + 2 ≤ pc := by omega
        exact f1_instr_none_tail hge

/-- Every context enters a family text at its head, when the header declares no entry. -/
theorem f1_elaborate_entry {ds : List DeclLine} {lbl ch : Nat}
    (hds : ∀ d ∈ ds, DeclPrintable d)
    (hc : ∀ c, (ds.filterMap fun d => match d with | .entry c l => some (c, l) | _ => none).find?
      (fun e => e.1 == c) = none) :
    ∀ c, (elaborateText (f1Text ds lbl ch)).entry c = ds.length :=
  fun c => entry_printTextOf_default hds (f1Body_textOk ds.length lbl ch) (f1_ne ds lbl ch) c (hc c)

/-- `p_det` is the family text over its header at send label `0`. -/
theorem p_det_eq_f1 : p_det = f1Text pDetD 0 0 := rfl

/-- `p_fault` is the family text over its header at send label `0`. -/
theorem p_fault_eq_f1 : p_fault = f1Text pFaultD 0 0 := rfl

/-- `p_share` is the family text over its header at send label `0`. -/
theorem p_share_eq_f1 : p_share = f1Text pShareD 0 0 := rfl

/-- `p_secret` is the family text over its header at send label `0`. -/
theorem p_secret_eq_f1 : p_secret = f1Text pSecretD 0 0 := rfl

/-- `p_blind` is the family text over its header at send label `1`. -/
theorem p_blind_eq_f1 : p_blind = f1Text pBlindD 1 1 := rfl

/-- The code of a device-free text under a model elaborating by `elaborateText` is its
    elaboration. -/
theorem f1_code_eq_elaborate {M : CodeModel} {p : String}
    (hE : M.elaborate = elaborateText) (hdev : devicesOfText p = []) :
    M.code p = elaborateText p := by
  simp only [CodeModel.code, hE, hdev, Gabbro.Core.LibAB.withDevices]

/-- `p_det` declares no device. -/
theorem pDet_devices : devicesOfText p_det = [] := by
  rw [p_det, devicesOfText_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
  simp only [pDetD, m1RowDecls_eq, List.cons_append, List.nil_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- `p_fault` declares no device. -/
theorem pFault_devices : devicesOfText p_fault = [] := by
  rw [p_fault, devicesOfText_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
  simp only [pFaultD, m1RowDecls_eq, List.cons_append, List.nil_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- `p_share` declares no device. -/
theorem pShare_devices : devicesOfText p_share = [] := by
  rw [p_share, devicesOfText_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
  simp only [pShareD, m1RowDecls_eq, List.cons_append, List.nil_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- `p_secret` declares no device. -/
theorem pSecret_devices : devicesOfText p_secret = [] := by
  rw [p_secret, devicesOfText_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
  simp only [pSecretD, m1RowDecls_eq, List.cons_append, List.nil_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- `p_blind` declares no device. -/
theorem pBlind_devices : devicesOfText p_blind = [] := by
  rw [p_blind, devicesOfText_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
  simp only [pBlindD, m1RowDecls_eq, List.cons_append, List.nil_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- The code of `p_det` under an `elaborateText` model is its elaboration. -/
theorem pDet_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_det = elaborateText p_det :=
  f1_code_eq_elaborate hE pDet_devices

/-- The code of `p_fault` under an `elaborateText` model is its elaboration. -/
theorem pFault_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_fault = elaborateText p_fault :=
  f1_code_eq_elaborate hE pFault_devices

/-- The code of `p_share` under an `elaborateText` model is its elaboration. -/
theorem pShare_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_share = elaborateText p_share :=
  f1_code_eq_elaborate hE pShare_devices

/-- The code of `p_secret` under an `elaborateText` model is its elaboration. -/
theorem pSecret_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_secret = elaborateText p_secret :=
  f1_code_eq_elaborate hE pSecret_devices

/-- The code of `p_blind` under an `elaborateText` model is its elaboration. -/
theorem pBlind_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_blind = elaborateText p_blind :=
  f1_code_eq_elaborate hE pBlind_devices

/-- Every instruction of `p_det` is the send at `1` or the jump at `2` back to `1`. -/
theorem pDet_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_det).instr pc = some i) :
    (pc = 9 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 10 ∧ i = .jump 9) := by
  rw [pDet_code_eq hE, p_det_eq_f1] at hi
  have h := f1_elaborate_instr_cases hi
  simp only [pDetD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- Every instruction of `p_fault` is the send at `1` or the jump at `2` back to `1`. -/
theorem pFault_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_fault).instr pc = some i) :
    (pc = 8 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 9 ∧ i = .jump 8) := by
  rw [pFault_code_eq hE, p_fault_eq_f1] at hi
  have h := f1_elaborate_instr_cases hi
  simp only [pFaultD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- Every instruction of `p_share` is the send at `1` or the jump at `2` back to `1`. -/
theorem pShare_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_share).instr pc = some i) :
    (pc = 9 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 10 ∧ i = .jump 9) := by
  rw [pShare_code_eq hE, p_share_eq_f1] at hi
  have h := f1_elaborate_instr_cases hi
  simp only [pShareD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- Every instruction of `p_secret` is the send at `1` or the jump at `2` back to `1`. -/
theorem pSecret_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_secret).instr pc = some i) :
    (pc = 9 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 10 ∧ i = .jump 9) := by
  rw [pSecret_code_eq hE, p_secret_eq_f1] at hi
  have h := f1_elaborate_instr_cases hi
  simp only [pSecretD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- Every instruction of `p_blind` is the label-`1` send at `2` or the jump at `3` back to
    `2`. -/
theorem pBlind_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_blind).instr pc = some i) :
    (pc = 12 ∧ i = .send 0 0 1 1 false none) ∨ (pc = 13 ∧ i = .jump 12) := by
  rw [pBlind_code_eq hE, p_blind_eq_f1] at hi
  have h := f1_elaborate_instr_cases hi
  simp only [pBlindD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- The instruction of `p_det` at each address. -/
theorem pDet_instr {M : CodeModel} (hE : M.elaborate = elaborateText) (pc : Nat) :
    (M.code p_det).instr pc =
      if pc = 9 then some (.send 0 0 0 0 false none)
      else if pc = 10 then some (.jump 9) else none := by
  rw [pDet_code_eq hE, p_det_eq_f1]
  have h := f1_elaborate_instr pDetD 0 0 pc
  simp only [pDetD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- The instruction of `p_fault` at each address. -/
theorem pFault_instr {M : CodeModel} (hE : M.elaborate = elaborateText) (pc : Nat) :
    (M.code p_fault).instr pc =
      if pc = 8 then some (.send 0 0 0 0 false none)
      else if pc = 9 then some (.jump 8) else none := by
  rw [pFault_code_eq hE, p_fault_eq_f1]
  have h := f1_elaborate_instr pFaultD 0 0 pc
  simp only [pFaultD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- The instruction of `p_share` at each address. -/
theorem pShare_instr {M : CodeModel} (hE : M.elaborate = elaborateText) (pc : Nat) :
    (M.code p_share).instr pc =
      if pc = 9 then some (.send 0 0 0 0 false none)
      else if pc = 10 then some (.jump 9) else none := by
  rw [pShare_code_eq hE, p_share_eq_f1]
  have h := f1_elaborate_instr pShareD 0 0 pc
  simp only [pShareD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- The instruction of `p_secret` at each address. -/
theorem pSecret_instr {M : CodeModel} (hE : M.elaborate = elaborateText) (pc : Nat) :
    (M.code p_secret).instr pc =
      if pc = 9 then some (.send 0 0 0 0 false none)
      else if pc = 10 then some (.jump 9) else none := by
  rw [pSecret_code_eq hE, p_secret_eq_f1]
  have h := f1_elaborate_instr pSecretD 0 0 pc
  simp only [pSecretD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- The instruction of `p_blind` at each address. -/
theorem pBlind_instr {M : CodeModel} (hE : M.elaborate = elaborateText) (pc : Nat) :
    (M.code p_blind).instr pc =
      if pc = 12 then some (.send 0 0 1 1 false none)
      else if pc = 13 then some (.jump 12) else none := by
  rw [pBlind_code_eq hE, p_blind_eq_f1]
  have h := f1_elaborate_instr pBlindD 1 1 pc
  simp only [pBlindD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- Every context enters `p_det` at `1`. -/
theorem pDet_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code p_det).entry c = 9 := by
  rw [pDet_code_eq hE, p_det_eq_f1]
  have h := f1_elaborate_entry (ds := pDetD) (lbl := 0) (ch := 0) pDet_declPrintable
    (fun c => by simp only [pDetD, m1RowDecls_eq, List.cons_append, List.nil_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  simp only [pDetD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- Every context enters `p_fault` at `1`. -/
theorem pFault_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code p_fault).entry c = 8 := by
  rw [pFault_code_eq hE, p_fault_eq_f1]
  have h := f1_elaborate_entry (ds := pFaultD) (lbl := 0) (ch := 0) pFault_declPrintable
    (fun c => by simp only [pFaultD, m1RowDecls_eq, List.cons_append, List.nil_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  simp only [pFaultD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- Every context enters `p_share` at `1`. -/
theorem pShare_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code p_share).entry c = 9 := by
  rw [pShare_code_eq hE, p_share_eq_f1]
  have h := f1_elaborate_entry (ds := pShareD) (lbl := 0) (ch := 0) pShare_declPrintable
    (fun c => by simp only [pShareD, m1RowDecls_eq, List.cons_append, List.nil_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  simp only [pShareD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- Every context enters `p_secret` at `1`. -/
theorem pSecret_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code p_secret).entry c = 9 := by
  rw [pSecret_code_eq hE, p_secret_eq_f1]
  have h := f1_elaborate_entry (ds := pSecretD) (lbl := 0) (ch := 0) pSecret_declPrintable
    (fun c => by simp only [pSecretD, m1RowDecls_eq, List.cons_append, List.nil_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  simp only [pSecretD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

/-- Every context enters `p_blind` at `2`. -/
theorem pBlind_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code p_blind).entry c = 12 := by
  rw [pBlind_code_eq hE, p_blind_eq_f1]
  have h := f1_elaborate_entry (ds := pBlindD) (lbl := 1) (ch := 1) pBlind_declPrintable
    (fun c => by simp only [pBlindD, m1RowDecls_eq, List.cons_append, List.nil_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  simp only [pBlindD, m1RowDecls_eq, List.length_cons, List.length_nil, List.length_append] at h
  exact h

end Gabbro.Core.Goal.M1.FamB
