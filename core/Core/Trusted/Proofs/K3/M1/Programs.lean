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
  the two entry programs. Jump and branch targets name absolute text lines.
-/

/-- The code of `p0` at each of its addresses, from the transport with empty header. -/
theorem p0_code : ∀ i s, p0Stmts[i]? = some s →
    (elaborateText p0).instr i = some (elaborateStmt (namedRegs p0) s) := by
  intro i s hs
  have h := elaborateText_printTextOf_instr (ds := []) p0Stmts_textOk
    (by simp only [List.length_nil, List.length_cons, List.length_nil]; omega) hs
  simp only [printTextOf_nil, Nat.zero_add] at h
  exact h

/-- The header of `p_det`: the program declares itself deterministic. -/
def pDetD : List DeclLine := [.deterministic]

/-- The body of `p_det`: the sending loop, its head at absolute line `1`. -/
def pDetS : List Stmt := [p0Send, .jump 1]

/-- The sending-loop program with a `deterministic` header. -/
def p_det : String := printTextOf pDetD pDetS

theorem pDet_ne : pDetD.length + pDetS.length ≠ 0 := by
  simp only [pDetD, pDetS, List.length_cons, List.length_nil]; omega

theorem pDet_declPrintable : ∀ d ∈ pDetD, DeclPrintable d := by
  intro d hd
  simp only [pDetD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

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

theorem pDet_text : declLines p_det = pDetD ∧ rowsOfText p_det = [] ∧
    osOfText p_det = 0 ∧ entriesOfText p_det = [] ∧ durableOfText p_det = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_det, declLines_printTextOf pDet_declPrintable pDet_textOk pDet_ne,
      rowsOfText_printTextOf pDet_declPrintable pDet_textOk pDet_ne,
      osOfText_printTextOf pDet_declPrintable pDet_textOk pDet_ne,
      entriesOfText_printTextOf pDet_declPrintable pDet_textOk pDet_ne,
      durableOfText_printTextOf pDet_declPrintable pDet_textOk pDet_ne, pDetD] <;> rfl

theorem pDet_decl : (Decl.ofText p_det).deterministic = true := by
  simp only [p_det, decl_deterministic_printTextOf pDet_declPrintable pDet_textOk pDet_ne,
    pDetD]
  rfl

theorem pDet_sites : sitesOf p_det = [[Effect.send]] := by
  simp only [p_det, sitesOf_printTextOf pDet_textOk pDet_ne, pDetS, p0Send,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_send, lineSites_printStmt_jump]

/-- The header of `p_fault`: one fault per run, at no named point. -/
def pFaultD : List DeclLine := [.faults 1 none]

/-- The body of `p_fault`: the sending loop, its head at absolute line `1`. -/
def pFaultS : List Stmt := [p0Send, .jump 1]

/-- The sending-loop program with a `faults` header. -/
def p_fault : String := printTextOf pFaultD pFaultS

theorem pFault_ne : pFaultD.length + pFaultS.length ≠ 0 := by
  simp only [pFaultD, pFaultS, List.length_cons, List.length_nil]; omega

theorem pFault_declPrintable : ∀ d ∈ pFaultD, DeclPrintable d := by
  intro d hd
  simp only [pFaultD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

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

theorem pFault_text : declLines p_fault = pFaultD ∧ rowsOfText p_fault = [] ∧
    osOfText p_fault = 0 ∧ entriesOfText p_fault = [] ∧ durableOfText p_fault = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_fault, declLines_printTextOf pFault_declPrintable pFault_textOk pFault_ne,
      rowsOfText_printTextOf pFault_declPrintable pFault_textOk pFault_ne,
      osOfText_printTextOf pFault_declPrintable pFault_textOk pFault_ne,
      entriesOfText_printTextOf pFault_declPrintable pFault_textOk pFault_ne,
      durableOfText_printTextOf pFault_declPrintable pFault_textOk pFault_ne, pFaultD] <;> rfl

theorem pFault_decl : (Decl.ofText p_fault).faults = some (1, none) := by
  simp only [p_fault, decl_faults_printTextOf pFault_declPrintable pFault_textOk pFault_ne,
    pFaultD]
  rfl

theorem pFault_sites : sitesOf p_fault = [[Effect.send]] := by
  simp only [p_fault, sitesOf_printTextOf pFault_textOk pFault_ne, pFaultS, p0Send,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_send, lineSites_printStmt_jump]

/-- The header of `p_share`: context `0` shares its domain `0` with budget `3`. -/
def pShareD : List DeclLine := [.share 0 3]

/-- The body of `p_share`: the sending loop, its head at absolute line `1`. -/
def pShareS : List Stmt := [p0Send, .jump 1]

/-- The sending-loop program with a `share` header. -/
def p_share : String := printTextOf pShareD pShareS

theorem pShare_ne : pShareD.length + pShareS.length ≠ 0 := by
  simp only [pShareD, pShareS, List.length_cons, List.length_nil]; omega

theorem pShare_declPrintable : ∀ d ∈ pShareD, DeclPrintable d := by
  intro d hd
  simp only [pShareD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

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

theorem pShare_text : declLines p_share = pShareD ∧ rowsOfText p_share = [] ∧
    osOfText p_share = 0 ∧ entriesOfText p_share = [] ∧ durableOfText p_share = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_share, declLines_printTextOf pShare_declPrintable pShare_textOk pShare_ne,
      rowsOfText_printTextOf pShare_declPrintable pShare_textOk pShare_ne,
      osOfText_printTextOf pShare_declPrintable pShare_textOk pShare_ne,
      entriesOfText_printTextOf pShare_declPrintable pShare_textOk pShare_ne,
      durableOfText_printTextOf pShare_declPrintable pShare_textOk pShare_ne, pShareD] <;> rfl

theorem pShare_decl : (Decl.ofText p_share).share 0 = some 3 ∧
    ∀ d, d ≠ 0 → (Decl.ofText p_share).share d = none := by
  refine ⟨?_, ?_⟩
  · simp only [p_share, decl_share_printTextOf pShare_declPrintable pShare_textOk pShare_ne,
      pShareD]
    rfl
  · intro d hd
    have hnot : ¬ ((0 : Nat) = d) := by omega
    simp only [p_share, decl_share_printTextOf pShare_declPrintable pShare_textOk pShare_ne,
      pShareD, List.foldl_cons, List.foldl_nil, hnot, ite_false]

theorem pShare_sites : sitesOf p_share = [[Effect.send]] := by
  simp only [p_share, sitesOf_printTextOf pShare_textOk pShare_ne, pShareS, p0Send,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_send, lineSites_printStmt_jump]

/-- The header of `p_secret`: answers to question `0` carry label `1`. -/
def pSecretD : List DeclLine := [.label 0 1]

/-- The body of `p_secret`: the sending loop, its head at absolute line `1`. -/
def pSecretS : List Stmt := [p0Send, .jump 1]

/-- The sending-loop program with a `label` header. -/
def p_secret : String := printTextOf pSecretD pSecretS

theorem pSecret_ne : pSecretD.length + pSecretS.length ≠ 0 := by
  simp only [pSecretD, pSecretS, List.length_cons, List.length_nil]; omega

theorem pSecret_declPrintable : ∀ d ∈ pSecretD, DeclPrintable d := by
  intro d hd
  simp only [pSecretD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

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

theorem pSecret_text : declLines p_secret = pSecretD ∧ rowsOfText p_secret = [] ∧
    osOfText p_secret = 0 ∧ entriesOfText p_secret = [] ∧ durableOfText p_secret = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_secret, declLines_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne,
      rowsOfText_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne,
      osOfText_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne,
      entriesOfText_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne,
      durableOfText_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne, pSecretD] <;> rfl

theorem pSecret_decl : (Decl.ofText p_secret).qlabel 0 = 1 ∧
    ∀ q, q ≠ 0 → (Decl.ofText p_secret).qlabel q = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [p_secret, decl_qlabel_printTextOf pSecret_declPrintable pSecret_textOk
      pSecret_ne, pSecretD]
    rfl
  · intro q hq
    have hnot : ¬ ((0 : Nat) = q) := by omega
    simp only [p_secret, decl_qlabel_printTextOf pSecret_declPrintable pSecret_textOk
      pSecret_ne, pSecretD, List.foldl_cons, List.foldl_nil, hnot, ite_false]

theorem pSecret_sites : sitesOf p_secret = [[Effect.send]] := by
  simp only [p_secret, sitesOf_printTextOf pSecret_textOk pSecret_ne, pSecretS, p0Send,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_send, lineSites_printStmt_jump]

/-- The header of `p_blind`: the blind host contract `1`, domain `0` at level `1`. -/
def pBlindD : List DeclLine := [.os 1, .level 0 1]

/-- The body of `p_blind`: a sending loop whose send carries label `1`, head at line `2`. -/
def pBlindS : List Stmt := [.send (.num 0) (.num 0) 1 0 false none, .jump 2]

/-- The blind sending-loop program. -/
def p_blind : String := printTextOf pBlindD pBlindS

theorem pBlind_ne : pBlindD.length + pBlindS.length ≠ 0 := by
  simp only [pBlindD, pBlindS, List.length_cons, List.length_nil]; omega

theorem pBlind_declPrintable : ∀ d ∈ pBlindD, DeclPrintable d := by
  intro d hd
  simp only [pBlindD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact True.intro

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

theorem pBlind_text : declLines p_blind = pBlindD ∧ rowsOfText p_blind = [] ∧
    osOfText p_blind = 1 ∧ entriesOfText p_blind = [] ∧ durableOfText p_blind = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_blind, declLines_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne,
      rowsOfText_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne,
      osOfText_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne,
      entriesOfText_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne,
      durableOfText_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne, pBlindD] <;> rfl

theorem pBlind_decl : (Decl.ofText p_blind).level 0 = 1 ∧
    ∀ d, d ≠ 0 → (Decl.ofText p_blind).level d = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [p_blind, decl_level_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne,
      pBlindD]
    rfl
  · intro d hd
    have hnot : ¬ ((0 : Nat) = d) := by omega
    simp only [p_blind, decl_level_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne,
      pBlindD, List.foldl_cons, List.foldl_nil, hnot, ite_false]

theorem pBlind_sites : sitesOf p_blind = [[Effect.send]] := by
  simp only [p_blind, sitesOf_printTextOf pBlind_textOk pBlind_ne, pBlindS,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_send, lineSites_printStmt_jump]

/-- The ask-once body: ask question `0` once, then echo each answer in a sending loop
    whose head is at body index `1`, absolute line `head + 1`. -/
def inoutBody (head : Nat) : List Stmt :=
  [.ask (.num 0), .take (.num 1) (.num 0), .msgPayload (.num 2) (.num 1),
    .send (.num 0) (.num 2) 0 0 false none, .jump (head + 1)]

theorem inoutBody_textOk (head : Nat) : ∀ s ∈ inoutBody head, StmtTextOk s := by
  intro s hs
  simp only [inoutBody, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_ask
  · exact stmtTextOk_take
  · exact stmtTextOk_msgPayload
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

theorem inoutBody_sites (head : Nat) : sitesOf (printTextOf [] (inoutBody head)) =
    [[Effect.ask], [Effect.send]] := by
  have hne : ([] : List DeclLine).length + (inoutBody head).length ≠ 0 := by
    simp only [inoutBody, List.length_cons, List.length_nil]; omega
  simp only [sitesOf_printTextOf (inoutBody_textOk head) hne, inoutBody,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_ask, lineSites_printStmt_take, lineSites_printStmt_msgPayload,
    lineSites_printStmt_send, lineSites_printStmt_jump]

/-- The header of `p_inout`: none. -/
def pInoutD : List DeclLine := []

/-- The body of `p_inout`: the ask-once echo loop with an empty header. -/
def pInoutS : List Stmt := inoutBody 0

/-- The ask-once echo program. -/
def p_inout : String := printTextOf pInoutD pInoutS

theorem pInout_ne : pInoutD.length + pInoutS.length ≠ 0 := by
  simp only [pInoutD, pInoutS, inoutBody, List.length_cons, List.length_nil]; omega

theorem pInout_declPrintable : ∀ d ∈ pInoutD, DeclPrintable d := by
  intro d hd
  simp only [pInoutD, List.not_mem_nil] at hd

theorem pInout_textOk : ∀ s ∈ pInoutS, StmtTextOk s := inoutBody_textOk 0

theorem pInout_code : ∀ i s, pInoutS[i]? = some s →
    (elaborateText p_inout).instr (pInoutD.length + i) =
      some (elaborateStmt (namedRegs p_inout) s) :=
  fun i s hs => elaborateText_printTextOf_instr pInout_textOk pInout_ne hs

theorem pInout_text : declLines p_inout = pInoutD ∧ rowsOfText p_inout = [] ∧
    osOfText p_inout = 0 ∧ entriesOfText p_inout = [] ∧ durableOfText p_inout = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_inout, declLines_printTextOf pInout_declPrintable pInout_textOk pInout_ne,
      rowsOfText_printTextOf pInout_declPrintable pInout_textOk pInout_ne,
      osOfText_printTextOf pInout_declPrintable pInout_textOk pInout_ne,
      entriesOfText_printTextOf pInout_declPrintable pInout_textOk pInout_ne,
      durableOfText_printTextOf pInout_declPrintable pInout_textOk pInout_ne, pInoutD] <;> rfl

theorem pInout_decl : (Decl.ofText p_inout).deterministic = false ∧
    (Decl.ofText p_inout).faults = none ∧ ∀ c, (Decl.ofText p_inout).outside c = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [p_inout, decl_deterministic_printTextOf pInout_declPrintable pInout_textOk
      pInout_ne, pInoutD]
    rfl
  · simp only [p_inout, decl_faults_printTextOf pInout_declPrintable pInout_textOk pInout_ne,
      pInoutD]
    rfl
  · intro c
    simp only [p_inout, decl_outside_printTextOf pInout_declPrintable pInout_textOk pInout_ne,
      pInoutD, List.any_nil]

theorem pInout_sites : sitesOf p_inout = [[Effect.ask], [Effect.send]] :=
  inoutBody_sites 0

/-- The header of `p_sessA`: channel `0`, question `0`, the caller side of a session
    whose transitions accept the two answers `0` and `1`. -/
def pSessAD : List DeclLine := [.session 0 0 false [(0, false, 0, 0), (0, true, 0, 0)]]

/-- The body of `p_sessA`: the ask-once echo loop, its head at absolute line `2`. -/
def pSessAS : List Stmt := inoutBody 1

/-- The caller-side session program. -/
def p_sessA : String := printTextOf pSessAD pSessAS

theorem pSessA_ne : pSessAD.length + pSessAS.length ≠ 0 := by
  simp only [pSessAD, pSessAS, inoutBody, List.length_cons, List.length_nil]; omega

theorem pSessA_declPrintable : ∀ d ∈ pSessAD, DeclPrintable d := by
  intro d hd
  simp only [pSessAD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem pSessA_textOk : ∀ s ∈ pSessAS, StmtTextOk s := inoutBody_textOk 1

theorem pSessA_code : ∀ i s, pSessAS[i]? = some s →
    (elaborateText p_sessA).instr (pSessAD.length + i) =
      some (elaborateStmt (namedRegs p_sessA) s) :=
  fun i s hs => elaborateText_printTextOf_instr pSessA_textOk pSessA_ne hs

theorem pSessA_text : declLines p_sessA = pSessAD ∧ rowsOfText p_sessA = [] ∧
    osOfText p_sessA = 0 ∧ entriesOfText p_sessA = [] ∧ durableOfText p_sessA = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_sessA, declLines_printTextOf pSessA_declPrintable pSessA_textOk pSessA_ne,
      rowsOfText_printTextOf pSessA_declPrintable pSessA_textOk pSessA_ne,
      osOfText_printTextOf pSessA_declPrintable pSessA_textOk pSessA_ne,
      entriesOfText_printTextOf pSessA_declPrintable pSessA_textOk pSessA_ne,
      durableOfText_printTextOf pSessA_declPrintable pSessA_textOk pSessA_ne, pSessAD] <;> rfl

theorem pSessA_decl : (Decl.ofText p_sessA).session 0 =
    some (0, false, [(0, false, 0, 0), (0, true, 0, 0)]) := by
  simp only [p_sessA, decl_session_printTextOf pSessA_declPrintable pSessA_textOk pSessA_ne,
    pSessAD]
  rfl

theorem pSessA_sites : sitesOf p_sessA = [[Effect.ask], [Effect.send]] := by
  have hne : pSessAD.length + pSessAS.length ≠ 0 := pSessA_ne
  simp only [p_sessA, sitesOf_printTextOf pSessA_textOk hne, pSessAS, inoutBody,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_ask, lineSites_printStmt_take, lineSites_printStmt_msgPayload,
    lineSites_printStmt_send, lineSites_printStmt_jump]

/-- The header of `p_sessB`: channel `0`, question `0`, the callee side of the session. -/
def pSessBD : List DeclLine := [.session 0 0 true [(0, false, 0, 0), (0, true, 0, 0)]]

/-- The body of `p_sessB`: the ask-once echo loop, its head at absolute line `2`. -/
def pSessBS : List Stmt := inoutBody 1

/-- The callee-side session program. -/
def p_sessB : String := printTextOf pSessBD pSessBS

theorem pSessB_ne : pSessBD.length + pSessBS.length ≠ 0 := by
  simp only [pSessBD, pSessBS, inoutBody, List.length_cons, List.length_nil]; omega

theorem pSessB_declPrintable : ∀ d ∈ pSessBD, DeclPrintable d := by
  intro d hd
  simp only [pSessBD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem pSessB_textOk : ∀ s ∈ pSessBS, StmtTextOk s := inoutBody_textOk 1

theorem pSessB_code : ∀ i s, pSessBS[i]? = some s →
    (elaborateText p_sessB).instr (pSessBD.length + i) =
      some (elaborateStmt (namedRegs p_sessB) s) :=
  fun i s hs => elaborateText_printTextOf_instr pSessB_textOk pSessB_ne hs

theorem pSessB_text : declLines p_sessB = pSessBD ∧ rowsOfText p_sessB = [] ∧
    osOfText p_sessB = 0 ∧ entriesOfText p_sessB = [] ∧ durableOfText p_sessB = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_sessB, declLines_printTextOf pSessB_declPrintable pSessB_textOk pSessB_ne,
      rowsOfText_printTextOf pSessB_declPrintable pSessB_textOk pSessB_ne,
      osOfText_printTextOf pSessB_declPrintable pSessB_textOk pSessB_ne,
      entriesOfText_printTextOf pSessB_declPrintable pSessB_textOk pSessB_ne,
      durableOfText_printTextOf pSessB_declPrintable pSessB_textOk pSessB_ne, pSessBD] <;> rfl

theorem pSessB_decl : (Decl.ofText p_sessB).session 0 =
    some (0, true, [(0, false, 0, 0), (0, true, 0, 0)]) := by
  simp only [p_sessB, decl_session_printTextOf pSessB_declPrintable pSessB_textOk pSessB_ne,
    pSessBD]
  rfl

theorem pSessB_sites : sitesOf p_sessB = [[Effect.ask], [Effect.send]] := by
  have hne : pSessBD.length + pSessBS.length ≠ 0 := pSessB_ne
  simp only [p_sessB, sitesOf_printTextOf pSessB_textOk hne, pSessBS, inoutBody,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_ask, lineSites_printStmt_take, lineSites_printStmt_msgPayload,
    lineSites_printStmt_send, lineSites_printStmt_jump]

/-- The header of `p_mem`: none. -/
def pMemD : List DeclLine := []

/-- The body of `p_mem`: allocate a 512-word cell, store `7` sequentially ordered,
    load it back, add, then send in a loop whose head is at body index `6`. -/
def pMemS : List Stmt :=
  [.const (.num 0) 512, .alloc (.num 1) (.num 0) 0 0 0 false, .const (.num 2) 7,
    .store (.num 1) (.num 0) (.num 2) .sc 0 0 none, .load (.num 3) (.num 1) (.num 0) .sc 0 0,
    .arith .add (.num 3) (.num 3) (.num 2), .send (.num 0) (.num 0) 0 0 false none, .jump 6]

/-- The memory program. -/
def p_mem : String := printTextOf pMemD pMemS

theorem pMem_ne : pMemD.length + pMemS.length ≠ 0 := by
  simp only [pMemD, pMemS, List.length_cons, List.length_nil]; omega

theorem pMem_declPrintable : ∀ d ∈ pMemD, DeclPrintable d := by
  intro d hd
  simp only [pMemD, List.not_mem_nil] at hd

theorem pMem_textOk : ∀ s ∈ pMemS, StmtTextOk s := by
  intro s hs
  simp only [pMemS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_alloc
  · exact stmtTextOk_const
  · exact stmtTextOk_store
  · exact stmtTextOk_load
  · exact stmtTextOk_arith
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

theorem pMem_code : ∀ i s, pMemS[i]? = some s →
    (elaborateText p_mem).instr (pMemD.length + i) =
      some (elaborateStmt (namedRegs p_mem) s) :=
  fun i s hs => elaborateText_printTextOf_instr pMem_textOk pMem_ne hs

theorem pMem_text : declLines p_mem = pMemD ∧ rowsOfText p_mem = [] ∧
    osOfText p_mem = 0 ∧ entriesOfText p_mem = [] ∧ durableOfText p_mem = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_mem, declLines_printTextOf pMem_declPrintable pMem_textOk pMem_ne,
      rowsOfText_printTextOf pMem_declPrintable pMem_textOk pMem_ne,
      osOfText_printTextOf pMem_declPrintable pMem_textOk pMem_ne,
      entriesOfText_printTextOf pMem_declPrintable pMem_textOk pMem_ne,
      durableOfText_printTextOf pMem_declPrintable pMem_textOk pMem_ne, pMemD] <;> rfl

theorem pMem_decl : (Decl.ofText p_mem).deterministic = false ∧
    (Decl.ofText p_mem).faults = none := by
  refine ⟨?_, ?_⟩
  · simp only [p_mem, decl_deterministic_printTextOf pMem_declPrintable pMem_textOk pMem_ne,
      pMemD]
    rfl
  · simp only [p_mem, decl_faults_printTextOf pMem_declPrintable pMem_textOk pMem_ne, pMemD]
    rfl

theorem pMem_sites : sitesOf p_mem =
    (pMemS.map fun s => joinWords (printStmt s)).flatMap lineSites :=
  sitesOf_printTextOf pMem_textOk pMem_ne

/-- The header of `p_spawnjoin`: context `1` enters at absolute line `8`. -/
def pSpawnJoinD : List DeclLine := [.entry 1 8]

/-- The body of `p_spawnjoin`: spawn context `1`, send, join it, then a sending tail;
    the spawned context's `stop` is at body index `7`. -/
def pSpawnJoinS : List Stmt :=
  [.const (.num 0) 1, .send (.num 0) (.num 0) 0 0 false none, .spawn (.num 0) 0,
    .send (.num 0) (.num 0) 0 0 false none, .join (.num 0),
    .send (.num 0) (.num 0) 0 0 false none, .jump 9, .stop,
    .send (.num 0) (.num 0) 0 0 false none, .jump 9]

/-- The spawn-and-join program. -/
def p_spawnjoin : String := printTextOf pSpawnJoinD pSpawnJoinS

theorem pSpawnJoin_ne : pSpawnJoinD.length + pSpawnJoinS.length ≠ 0 := by
  simp only [pSpawnJoinD, pSpawnJoinS, List.length_cons, List.length_nil]; omega

theorem pSpawnJoin_declPrintable : ∀ d ∈ pSpawnJoinD, DeclPrintable d := by
  intro d hd
  simp only [pSpawnJoinD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem pSpawnJoin_textOk : ∀ s ∈ pSpawnJoinS, StmtTextOk s := by
  intro s hs
  simp only [pSpawnJoinS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_send_none
  · exact stmtTextOk_spawn
  · exact stmtTextOk_send_none
  · exact stmtTextOk_join
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump
  · exact stmtTextOk_stop
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

theorem pSpawnJoin_code : ∀ i s, pSpawnJoinS[i]? = some s →
    (elaborateText p_spawnjoin).instr (pSpawnJoinD.length + i) =
      some (elaborateStmt (namedRegs p_spawnjoin) s) :=
  fun i s hs => elaborateText_printTextOf_instr pSpawnJoin_textOk pSpawnJoin_ne hs

theorem pSpawnJoin_text : declLines p_spawnjoin = pSpawnJoinD ∧
    rowsOfText p_spawnjoin = [] ∧ osOfText p_spawnjoin = 0 ∧
    entriesOfText p_spawnjoin = [(1, 8)] ∧ durableOfText p_spawnjoin = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_spawnjoin,
      declLines_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk pSpawnJoin_ne,
      rowsOfText_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk pSpawnJoin_ne,
      osOfText_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk pSpawnJoin_ne,
      entriesOfText_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk pSpawnJoin_ne,
      durableOfText_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk pSpawnJoin_ne,
      pSpawnJoinD] <;> rfl

theorem pSpawnJoin_entry : (elaborateText p_spawnjoin).entry 1 = 8 := by
  simp only [entry_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk pSpawnJoin_ne,
    pSpawnJoinD, p_spawnjoin]
  rfl

theorem pSpawnJoin_sites : sitesOf p_spawnjoin =
    (pSpawnJoinS.map fun s => joinWords (printStmt s)).flatMap lineSites :=
  sitesOf_printTextOf pSpawnJoin_textOk pSpawnJoin_ne

/-- The header of `p_preempt`: context `2` enters at absolute line `7`. -/
def pPreemptD : List DeclLine := [.entry 2 7]

/-- The body of `p_preempt`: spawn context `2`, preempt it, send and stop; the spawned
    context's sending loop head is at body index `6`. -/
def pPreemptS : List Stmt :=
  [.const (.num 0) 2, .send (.num 0) (.num 0) 0 0 false none, .spawn (.num 0) 0,
    .preempt (.num 0), .send (.num 0) (.num 0) 0 0 false none, .stop,
    .send (.num 0) (.num 0) 0 0 false none, .jump 7]

/-- The preempt program. -/
def p_preempt : String := printTextOf pPreemptD pPreemptS

theorem pPreempt_ne : pPreemptD.length + pPreemptS.length ≠ 0 := by
  simp only [pPreemptD, pPreemptS, List.length_cons, List.length_nil]; omega

theorem pPreempt_declPrintable : ∀ d ∈ pPreemptD, DeclPrintable d := by
  intro d hd
  simp only [pPreemptD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem pPreempt_textOk : ∀ s ∈ pPreemptS, StmtTextOk s := by
  intro s hs
  simp only [pPreemptS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_send_none
  · exact stmtTextOk_spawn
  · exact stmtTextOk_preempt
  · exact stmtTextOk_send_none
  · exact stmtTextOk_stop
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

theorem pPreempt_code : ∀ i s, pPreemptS[i]? = some s →
    (elaborateText p_preempt).instr (pPreemptD.length + i) =
      some (elaborateStmt (namedRegs p_preempt) s) :=
  fun i s hs => elaborateText_printTextOf_instr pPreempt_textOk pPreempt_ne hs

theorem pPreempt_text : declLines p_preempt = pPreemptD ∧ rowsOfText p_preempt = [] ∧
    osOfText p_preempt = 0 ∧ entriesOfText p_preempt = [(2, 7)] ∧
    durableOfText p_preempt = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_preempt,
      declLines_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne,
      rowsOfText_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne,
      osOfText_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne,
      entriesOfText_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne,
      durableOfText_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne,
      pPreemptD] <;> rfl

theorem pPreempt_entry : (elaborateText p_preempt).entry 2 = 7 := by
  simp only [entry_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne,
    pPreemptD, p_preempt]
  rfl

theorem pPreempt_sites : sitesOf p_preempt =
    (pPreemptS.map fun s => joinWords (printStmt s)).flatMap lineSites :=
  sitesOf_printTextOf pPreempt_textOk pPreempt_ne

end Gabbro.Core.Goal.M1
