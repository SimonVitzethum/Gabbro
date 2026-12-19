module

public import Core.Trusted.Proofs.K3.M1.DeclOf
public import Core.Trusted.Proofs.K3.M1.StmtOk
public import Core.Trusted.Proofs.K3.M1.LineSites

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The programs of M1 and their ground facts, from the transport: the sending-loop
  family over one-line headers, the blind program, the ask-once family, `p_mem`, and
  the two entry programs. Jump and branch targets name text lines relative to the
  header length, so adding a row to `m1Rows` shifts no other line.
-/

/-- The code of `p0` at each of its addresses, from the transport with its three-line header. -/
theorem p0_code : ∀ i s, p0Stmts[i]? = some s →
    (elaborateText p0).instr (p0D.length + i) =
      some (elaborateStmt (namedRegs p0) s) :=
  fun i s hs => elaborateText_printTextOf_instr p0Stmts_textOk p0_ne hs

/-- The header of `p_det`: the program declares itself deterministic. -/
def pDetD : List DeclLine := [.deterministic, .row 7, .row 3, .row 18] ++ m1RowDecls

/-- The body of `p_det`: the sending loop, its head at line `pDetD.length`. -/
def pDetS : List Stmt := [p0Send, .jump pDetD.length]

/-- The sending-loop program with a `deterministic` header. -/
def p_det : String := printTextOf pDetD pDetS

theorem pDet_ne : pDetD.length + pDetS.length ≠ 0 := by
  simp only [pDetD, m1RowDecls_eq, pDetS, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pDet_declPrintable : ∀ d ∈ pDetD, DeclPrintable d := by
  intro d hd
  simp only [pDetD, m1RowDecls, m1Rows, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1)) <;> exact True.intro

theorem pDet_textOk : ∀ s ∈ pDetS, StmtTextOk s := by
  intro s hs
  simp only [pDetS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_jump

theorem pDet_code : ∀ i s, pDetS[i]? = some s →
    (elaborateText p_det).instr (pDetD.length + i) =
      some (elaborateStmt (namedRegs p_det) s) :=
  fun i s hs => elaborateText_printTextOf_instr pDet_textOk pDet_ne hs

theorem pDet_text : declLines p_det = pDetD ∧ rowsOfText p_det = [7, 3, 18, 19, 24, 25, 26, 27] ∧
    osOfText p_det = 0 ∧ entriesOfText p_det = [] ∧ durableOfText p_det = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_det, declLines_printTextOf pDet_declPrintable pDet_textOk pDet_ne,
      rowsOfText_printTextOf pDet_declPrintable pDet_textOk pDet_ne,
      osOfText_printTextOf pDet_declPrintable pDet_textOk pDet_ne,
      entriesOfText_printTextOf pDet_declPrintable pDet_textOk pDet_ne,
      durableOfText_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
        <;> simp only [pDetD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pDet_decl : (Decl.ofText p_det).deterministic = true := by
  simp only [p_det, decl_deterministic_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
  simp only [pDetD, m1RowDecls_eq, List.cons_append, List.nil_append]
  rfl

theorem pDet_sites : sitesOf p_det = [[Effect.send]] := by
  simp only [p_det, sitesOf_printTextOf pDet_textOk pDet_ne] <;> simp only [pDetS, p0Send,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_send, lineSites_printStmt_jump]

/-- The header of `p_fault`: one fault per run, at no named point. -/
def pFaultD : List DeclLine := [.faults 1 none, .row 7, .row 18] ++ m1RowDecls

/-- The body of `p_fault`: the sending loop, its head at line `pFaultD.length`. -/
def pFaultS : List Stmt := [p0Send, .jump pFaultD.length]

/-- The sending-loop program with a `faults` header. -/
def p_fault : String := printTextOf pFaultD pFaultS

theorem pFault_ne : pFaultD.length + pFaultS.length ≠ 0 := by
  simp only [pFaultD, m1RowDecls_eq, pFaultS, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pFault_declPrintable : ∀ d ∈ pFaultD, DeclPrintable d := by
  intro d hd
  simp only [pFaultD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1)) <;> exact True.intro

theorem pFault_textOk : ∀ s ∈ pFaultS, StmtTextOk s := by
  intro s hs
  simp only [pFaultS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_jump

theorem pFault_code : ∀ i s, pFaultS[i]? = some s →
    (elaborateText p_fault).instr (pFaultD.length + i) =
      some (elaborateStmt (namedRegs p_fault) s) :=
  fun i s hs => elaborateText_printTextOf_instr pFault_textOk pFault_ne hs

theorem pFault_text : declLines p_fault = pFaultD ∧ rowsOfText p_fault = [7, 18, 19, 24, 25, 26, 27] ∧
    osOfText p_fault = 0 ∧ entriesOfText p_fault = [] ∧ durableOfText p_fault = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_fault, declLines_printTextOf pFault_declPrintable pFault_textOk pFault_ne,
      rowsOfText_printTextOf pFault_declPrintable pFault_textOk pFault_ne,
      osOfText_printTextOf pFault_declPrintable pFault_textOk pFault_ne,
      entriesOfText_printTextOf pFault_declPrintable pFault_textOk pFault_ne,
      durableOfText_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
        <;> simp only [pFaultD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pFault_decl : (Decl.ofText p_fault).faults = some (1, none) := by
  simp only [p_fault, decl_faults_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
  simp only [pFaultD, m1RowDecls_eq, List.cons_append, List.nil_append]
  rfl

theorem pFault_sites : sitesOf p_fault = [[Effect.send]] := by
  simp only [p_fault, sitesOf_printTextOf pFault_textOk pFault_ne] <;> simp only [pFaultS, p0Send,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_send, lineSites_printStmt_jump]

/-- The header of `p_share`: context `0` shares its domain `0` with budget `3`. -/
def pShareD : List DeclLine := [.share 0 3, .row 7, .row 3, .row 18] ++ m1RowDecls

/-- The body of `p_share`: the sending loop, its head at line `pShareD.length`. -/
def pShareS : List Stmt := [p0Send, .jump pShareD.length]

/-- The sending-loop program with a `share` header. -/
def p_share : String := printTextOf pShareD pShareS

theorem pShare_ne : pShareD.length + pShareS.length ≠ 0 := by
  simp only [pShareD, m1RowDecls_eq, pShareS, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pShare_declPrintable : ∀ d ∈ pShareD, DeclPrintable d := by
  intro d hd
  simp only [pShareD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1)) <;> exact True.intro

theorem pShare_textOk : ∀ s ∈ pShareS, StmtTextOk s := by
  intro s hs
  simp only [pShareS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_jump

theorem pShare_code : ∀ i s, pShareS[i]? = some s →
    (elaborateText p_share).instr (pShareD.length + i) =
      some (elaborateStmt (namedRegs p_share) s) :=
  fun i s hs => elaborateText_printTextOf_instr pShare_textOk pShare_ne hs

theorem pShare_text : declLines p_share = pShareD ∧ rowsOfText p_share = [7, 3, 18, 19, 24, 25, 26, 27] ∧
    osOfText p_share = 0 ∧ entriesOfText p_share = [] ∧ durableOfText p_share = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_share, declLines_printTextOf pShare_declPrintable pShare_textOk pShare_ne,
      rowsOfText_printTextOf pShare_declPrintable pShare_textOk pShare_ne,
      osOfText_printTextOf pShare_declPrintable pShare_textOk pShare_ne,
      entriesOfText_printTextOf pShare_declPrintable pShare_textOk pShare_ne,
      durableOfText_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
        <;> simp only [pShareD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pShare_decl : (Decl.ofText p_share).share 0 = some 3 ∧
    ∀ d, d ≠ 0 → (Decl.ofText p_share).share d = none := by
  refine ⟨?_, ?_⟩
  · simp only [p_share, decl_share_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · intro d hd
    have hnot : ¬ ((0 : Nat) = d) := fun h => hd h.symm
    simp only [p_share, decl_share_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
      <;> simp only [pShareD, m1RowDecls_eq, List.cons_append, List.nil_append,
        List.foldl_cons, List.foldl_nil, hnot, ite_false]

theorem pShare_sites : sitesOf p_share = [[Effect.send]] := by
  simp only [p_share, sitesOf_printTextOf pShare_textOk pShare_ne] <;> simp only [pShareS, p0Send,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_send, lineSites_printStmt_jump]

/-- The header of `p_secret`: answers to question `0` carry label `1`. -/
def pSecretD : List DeclLine := [.label 0 1, .row 7, .row 3, .row 18] ++ m1RowDecls

/-- The body of `p_secret`: the sending loop, its head at line `pSecretD.length`. -/
def pSecretS : List Stmt := [p0Send, .jump pSecretD.length]

/-- The sending-loop program with a `label` header. -/
def p_secret : String := printTextOf pSecretD pSecretS

theorem pSecret_ne : pSecretD.length + pSecretS.length ≠ 0 := by
  simp only [pSecretD, m1RowDecls_eq, pSecretS, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pSecret_declPrintable : ∀ d ∈ pSecretD, DeclPrintable d := by
  intro d hd
  simp only [pSecretD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1)) <;> exact True.intro

theorem pSecret_textOk : ∀ s ∈ pSecretS, StmtTextOk s := by
  intro s hs
  simp only [pSecretS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_jump

theorem pSecret_code : ∀ i s, pSecretS[i]? = some s →
    (elaborateText p_secret).instr (pSecretD.length + i) =
      some (elaborateStmt (namedRegs p_secret) s) :=
  fun i s hs => elaborateText_printTextOf_instr pSecret_textOk pSecret_ne hs

theorem pSecret_text : declLines p_secret = pSecretD ∧ rowsOfText p_secret = [7, 3, 18, 19, 24, 25, 26, 27] ∧
    osOfText p_secret = 0 ∧ entriesOfText p_secret = [] ∧ durableOfText p_secret = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_secret, declLines_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne,
      rowsOfText_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne,
      osOfText_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne,
      entriesOfText_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne,
      durableOfText_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
      <;> simp only [pSecretD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pSecret_decl : (Decl.ofText p_secret).qlabel 0 = 1 ∧
    ∀ q, q ≠ 0 → (Decl.ofText p_secret).qlabel q = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [p_secret, decl_qlabel_printTextOf pSecret_declPrintable pSecret_textOk
      pSecret_ne]
    simp only [pSecretD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · intro q hq
    have hnot : ¬ ((0 : Nat) = q) := by omega
    simp only [p_secret, decl_qlabel_printTextOf pSecret_declPrintable pSecret_textOk
      pSecret_ne]
      <;> simp only [pSecretD, m1RowDecls_eq, List.cons_append, List.nil_append,
        List.foldl_cons, List.foldl_nil, hnot, ite_false]

theorem pSecret_sites : sitesOf p_secret = [[Effect.send]] := by
  simp only [p_secret, sitesOf_printTextOf pSecret_textOk pSecret_ne] <;> simp only [pSecretS, p0Send,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_send, lineSites_printStmt_jump]

/-- The header of `p_blind`: the blind host contract `1`, domain `0` at level `1`. -/
def pBlindD : List DeclLine :=
  [.os 1, .level 0 1, .row 5, .row 15, .row 7, .row 3, .row 18] ++ m1RowDecls

/-- The body of `p_blind`: a sending loop whose send carries label `1` on channel `1`, head at line `pBlindD.length`. -/
def pBlindS : List Stmt := [.send (.num 0) (.num 0) 1 1 false none, .jump pBlindD.length]

/-- The blind sending-loop program. -/
def p_blind : String := printTextOf pBlindD pBlindS

theorem pBlind_ne : pBlindD.length + pBlindS.length ≠ 0 := by
  simp only [pBlindD, m1RowDecls_eq, pBlindS, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pBlind_declPrintable : ∀ d ∈ pBlindD, DeclPrintable d := by
  intro d hd
  simp only [pBlindD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1)) <;> exact True.intro

theorem pBlind_textOk : ∀ s ∈ pBlindS, StmtTextOk s := by
  intro s hs
  simp only [pBlindS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

theorem pBlind_code : ∀ i s, pBlindS[i]? = some s →
    (elaborateText p_blind).instr (pBlindD.length + i) =
      some (elaborateStmt (namedRegs p_blind) s) :=
  fun i s hs => elaborateText_printTextOf_instr pBlind_textOk pBlind_ne hs

theorem pBlind_text : declLines p_blind = pBlindD ∧ rowsOfText p_blind = [5, 15, 7, 3, 18, 19, 24, 25, 26, 27] ∧
    osOfText p_blind = 1 ∧ entriesOfText p_blind = [] ∧ durableOfText p_blind = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_blind, declLines_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne,
      rowsOfText_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne,
      osOfText_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne,
      entriesOfText_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne,
      durableOfText_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
        <;> simp only [pBlindD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pBlind_decl : (Decl.ofText p_blind).level 0 = 1 ∧
    ∀ d, d ≠ 0 → (Decl.ofText p_blind).level d = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [p_blind, decl_level_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · intro d hd
    have hnot : ¬ ((0 : Nat) = d) := fun h => hd h.symm
    simp only [p_blind, decl_level_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
      <;> simp only [pBlindD, m1RowDecls_eq, List.cons_append, List.nil_append,
        List.foldl_cons, List.foldl_nil, hnot, ite_false]

theorem pBlind_sites : sitesOf p_blind = [[Effect.send]] := by
  simp only [p_blind, sitesOf_printTextOf pBlind_textOk pBlind_ne] <;> simp only [pBlindS,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_send, lineSites_printStmt_jump]

end Gabbro.Core.Goal.M1
