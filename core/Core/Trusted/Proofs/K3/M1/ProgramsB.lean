module

public import Core.Trusted.Proofs.K3.M1.DeclOf
public import Core.Trusted.Proofs.K3.M1.StmtOk
public import Core.Trusted.Proofs.K3.M1.LineSites

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The ask-once family of M1 and their ground facts, from the transport: `p_inout`,
  the session pair, `p_mem`, and the two entry programs.
-/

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
  simp only [sitesOf_printTextOf (inoutBody_textOk head) hne] <;>
    simp only [inoutBody, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, lineSites_printStmt_ask, lineSites_printStmt_take,
      lineSites_printStmt_msgPayload, lineSites_printStmt_send, lineSites_printStmt_jump] <;>
    rfl

/-- The header of `p_inout`: the selected catalogue rows only. -/
def pInoutD : List DeclLine := [.row 7, .row 3, .row 18] ++ m1RowDecls

/-- The body of `p_inout`: the ask-once echo loop with head at line `pInoutD.length + 1`. -/
def pInoutS : List Stmt := inoutBody pInoutD.length

/-- The ask-once echo program. -/
def p_inout : String := printTextOf pInoutD pInoutS

theorem pInout_ne : pInoutD.length + pInoutS.length ≠ 0 := by
  simp only [pInoutD, m1RowDecls_eq, pInoutS, inoutBody, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pInout_declPrintable : ∀ d ∈ pInoutD, DeclPrintable d := by
  intro d hd
  simp only [pInoutD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1)) <;> exact True.intro

theorem pInout_textOk : ∀ s ∈ pInoutS, StmtTextOk s :=
  inoutBody_textOk pInoutD.length

theorem pInout_code : ∀ i s, pInoutS[i]? = some s →
    (elaborateText p_inout).instr (pInoutD.length + i) =
      some (elaborateStmt (namedRegs p_inout) s) :=
  fun i s hs => elaborateText_printTextOf_instr pInout_textOk pInout_ne hs

theorem pInout_text : declLines p_inout = pInoutD ∧ rowsOfText p_inout = [7, 3, 18, 19, 24, 25, 26, 27] ∧
    osOfText p_inout = 0 ∧ entriesOfText p_inout = [] ∧ durableOfText p_inout = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_inout, declLines_printTextOf pInout_declPrintable pInout_textOk pInout_ne,
      rowsOfText_printTextOf pInout_declPrintable pInout_textOk pInout_ne,
      osOfText_printTextOf pInout_declPrintable pInout_textOk pInout_ne,
      entriesOfText_printTextOf pInout_declPrintable pInout_textOk pInout_ne,
      durableOfText_printTextOf pInout_declPrintable pInout_textOk pInout_ne]
        <;> simp only [pInoutD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pInout_decl : (Decl.ofText p_inout).deterministic = false ∧
    (Decl.ofText p_inout).faults = none ∧ ∀ c, (Decl.ofText p_inout).outside c = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [p_inout, decl_deterministic_printTextOf pInout_declPrintable pInout_textOk
      pInout_ne]
    simp only [pInoutD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · simp only [p_inout, decl_faults_printTextOf pInout_declPrintable pInout_textOk pInout_ne]
    simp only [pInoutD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · intro c
    simp only [p_inout, decl_outside_printTextOf pInout_declPrintable pInout_textOk pInout_ne]
    simp only [pInoutD, m1RowDecls_eq, List.cons_append, List.nil_append, List.any_cons, List.any_nil, Bool.false_or]

theorem pInout_sites : sitesOf p_inout = [[Effect.ask], [Effect.send]] := by
  simp only [p_inout, sitesOf_printTextOf pInout_textOk pInout_ne] <;>
    simp only [pInoutS, inoutBody, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, lineSites_printStmt_ask, lineSites_printStmt_take,
      lineSites_printStmt_msgPayload, lineSites_printStmt_send, lineSites_printStmt_jump] <;>
    rfl

/-- The header of `p_sessA`: channel `0`, question `0`, the caller side of a session
    whose transitions accept the two answers `0` and `1`. -/
def pSessAD : List DeclLine :=
  [.session 0 0 false [(0, false, 0, 0), (0, true, 0, 0)], .row 7, .row 3, .row 18, .row 20] ++
    m1RowDecls

/-- The body of `p_sessA`: the ask-once echo loop, its head at line `pSessAD.length + 1`. -/
def pSessAS : List Stmt := inoutBody pSessAD.length

/-- The caller-side session program. -/
def p_sessA : String := printTextOf pSessAD pSessAS

theorem pSessA_ne : pSessAD.length + pSessAS.length ≠ 0 := by
  simp only [pSessAD, m1RowDecls_eq, pSessAS, inoutBody, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pSessA_declPrintable : ∀ d ∈ pSessAD, DeclPrintable d := by
  intro d hd
  simp only [pSessAD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1)) <;> exact True.intro

theorem pSessA_textOk : ∀ s ∈ pSessAS, StmtTextOk s :=
  inoutBody_textOk pSessAD.length

theorem pSessA_code : ∀ i s, pSessAS[i]? = some s →
    (elaborateText p_sessA).instr (pSessAD.length + i) =
      some (elaborateStmt (namedRegs p_sessA) s) :=
  fun i s hs => elaborateText_printTextOf_instr pSessA_textOk pSessA_ne hs

theorem pSessA_text : declLines p_sessA = pSessAD ∧ rowsOfText p_sessA = [7, 3, 18, 20, 19, 24, 25, 26, 27] ∧
    osOfText p_sessA = 0 ∧ entriesOfText p_sessA = [] ∧ durableOfText p_sessA = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_sessA, declLines_printTextOf pSessA_declPrintable pSessA_textOk pSessA_ne,
      rowsOfText_printTextOf pSessA_declPrintable pSessA_textOk pSessA_ne,
      osOfText_printTextOf pSessA_declPrintable pSessA_textOk pSessA_ne,
      entriesOfText_printTextOf pSessA_declPrintable pSessA_textOk pSessA_ne,
      durableOfText_printTextOf pSessA_declPrintable pSessA_textOk pSessA_ne]
        <;> simp only [pSessAD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pSessA_decl : (Decl.ofText p_sessA).session 0 =
    some (0, false, [(0, false, 0, 0), (0, true, 0, 0)]) := by
  simp only [p_sessA, decl_session_printTextOf pSessA_declPrintable pSessA_textOk pSessA_ne]
  simp only [pSessAD, m1RowDecls_eq, List.cons_append, List.nil_append]
  rfl

theorem pSessA_sites : sitesOf p_sessA = [[Effect.ask], [Effect.send]] := by
  have hne : pSessAD.length + pSessAS.length ≠ 0 := pSessA_ne
  simp only [p_sessA, sitesOf_printTextOf pSessA_textOk hne] <;> simp only [pSessAS, inoutBody,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_ask, lineSites_printStmt_take, lineSites_printStmt_msgPayload,
    lineSites_printStmt_send, lineSites_printStmt_jump] <;> rfl

/-- The header of `p_sessB`: channel `0`, question `0`, the callee side of the session. -/
def pSessBD : List DeclLine :=
  [.session 0 0 true [(0, false, 0, 0), (0, true, 0, 0)], .row 7, .row 3, .row 18, .row 20] ++
    m1RowDecls

/-- The body of `p_sessB`: the ask-once echo loop, its head at line `pSessBD.length + 1`. -/
def pSessBS : List Stmt := inoutBody pSessBD.length

/-- The callee-side session program. -/
def p_sessB : String := printTextOf pSessBD pSessBS

theorem pSessB_ne : pSessBD.length + pSessBS.length ≠ 0 := by
  simp only [pSessBD, m1RowDecls_eq, pSessBS, inoutBody, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pSessB_declPrintable : ∀ d ∈ pSessBD, DeclPrintable d := by
  intro d hd
  simp only [pSessBD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1)) <;> exact True.intro

theorem pSessB_textOk : ∀ s ∈ pSessBS, StmtTextOk s :=
  inoutBody_textOk pSessBD.length

theorem pSessB_code : ∀ i s, pSessBS[i]? = some s →
    (elaborateText p_sessB).instr (pSessBD.length + i) =
      some (elaborateStmt (namedRegs p_sessB) s) :=
  fun i s hs => elaborateText_printTextOf_instr pSessB_textOk pSessB_ne hs

theorem pSessB_text : declLines p_sessB = pSessBD ∧ rowsOfText p_sessB = [7, 3, 18, 20, 19, 24, 25, 26, 27] ∧
    osOfText p_sessB = 0 ∧ entriesOfText p_sessB = [] ∧ durableOfText p_sessB = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_sessB, declLines_printTextOf pSessB_declPrintable pSessB_textOk pSessB_ne,
      rowsOfText_printTextOf pSessB_declPrintable pSessB_textOk pSessB_ne,
      osOfText_printTextOf pSessB_declPrintable pSessB_textOk pSessB_ne,
      entriesOfText_printTextOf pSessB_declPrintable pSessB_textOk pSessB_ne,
      durableOfText_printTextOf pSessB_declPrintable pSessB_textOk pSessB_ne]
        <;> simp only [pSessBD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pSessB_decl : (Decl.ofText p_sessB).session 0 =
    some (0, true, [(0, false, 0, 0), (0, true, 0, 0)]) := by
  simp only [p_sessB, decl_session_printTextOf pSessB_declPrintable pSessB_textOk pSessB_ne]
  simp only [pSessBD, m1RowDecls_eq, List.cons_append, List.nil_append]
  rfl

theorem pSessB_sites : sitesOf p_sessB = [[Effect.ask], [Effect.send]] := by
  have hne : pSessBD.length + pSessBS.length ≠ 0 := pSessB_ne
  simp only [p_sessB, sitesOf_printTextOf pSessB_textOk hne] <;> simp only [pSessBS, inoutBody,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_ask, lineSites_printStmt_take, lineSites_printStmt_msgPayload,
    lineSites_printStmt_send, lineSites_printStmt_jump] <;> rfl

/-- The header of `p_mem`: the selected catalogue rows only. -/
def pMemD : List DeclLine := [.row 7, .row 3, .row 18] ++ m1RowDecls

/-- The body of `p_mem`: allocate a 512-word cell (`allocS`, handle in register `1`,
    status in register `8`, size `512` in register `0`) and branch on the status at
    once: on failure (status `0`) the program jumps straight into the send loop at
    body index `9` without ever using the handle. On success it stores `7`
    sequentially ordered at offset `0` (held in register `4`, not in register `0`,
    which holds the size `512`), loads it back and adds, then sends in a loop whose
    head is at body index `9`. The access width is `1`, the width of the total layout
    elaboration gives every allocation. -/
def pMemS : List Stmt :=
  [.const (.num 0) 512, .allocS (.num 1) (.num 8) (.num 0) 0 0 0 false,
    .branch (.num 8) (pMemD.length + 4), .jump (pMemD.length + 9), .const (.num 2) 7,
    .const (.num 4) 0,
    .store (.num 1) (.num 4) (.num 2) .sc 0 1 none,
    .load (.num 3) (.num 1) (.num 4) .sc 0 1,
    .arith .add (.num 3) (.num 3) (.num 2), .send (.num 0) (.num 0) 0 0 false none,
    .jump (pMemD.length + 9)]

/-- The memory program. -/
def p_mem : String := printTextOf pMemD pMemS

theorem pMem_ne : pMemD.length + pMemS.length ≠ 0 := by
  simp only [pMemD, m1RowDecls_eq, pMemS, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pMem_declPrintable : ∀ d ∈ pMemD, DeclPrintable d := by
  intro d hd
  simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1)) <;> exact True.intro

theorem pMem_textOk : ∀ s ∈ pMemS, StmtTextOk s := by
  intro s hs
  simp only [pMemS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_allocS
  · exact stmtTextOk_branch
  · exact stmtTextOk_jump
  · exact stmtTextOk_const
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

theorem pMem_text : declLines p_mem = pMemD ∧ rowsOfText p_mem = [7, 3, 18, 19, 24, 25, 26, 27] ∧
    osOfText p_mem = 0 ∧ entriesOfText p_mem = [] ∧ durableOfText p_mem = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_mem, declLines_printTextOf pMem_declPrintable pMem_textOk pMem_ne,
      rowsOfText_printTextOf pMem_declPrintable pMem_textOk pMem_ne,
      osOfText_printTextOf pMem_declPrintable pMem_textOk pMem_ne,
      entriesOfText_printTextOf pMem_declPrintable pMem_textOk pMem_ne,
      durableOfText_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
        <;> simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pMem_decl : (Decl.ofText p_mem).deterministic = false ∧
    (Decl.ofText p_mem).faults = none := by
  refine ⟨?_, ?_⟩
  · simp only [p_mem, decl_deterministic_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · simp only [p_mem, decl_faults_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl

theorem pMem_sites : sitesOf p_mem =
    (pMemS.map fun s => joinWords (printStmt s)).flatMap lineSites :=
  sitesOf_printTextOf pMem_textOk pMem_ne

/-- The header of `p_spawnjoin`: context `1` enters at its body index `7`. -/
def pSpawnJoinD : List DeclLine :=
  [.entry 1 (4 + m1Rows.length + 7), .row 7, .row 3, .row 18] ++ m1RowDecls

/-- The body of `p_spawnjoin`: spawn context `1`, send, join it, then a sending tail;
    the spawned context's `stop` is at body index `7`. -/
def pSpawnJoinS : List Stmt :=
  [.const (.num 0) 1, .send (.num 0) (.num 0) 0 0 false none, .spawn (.num 0) 0,
    .send (.num 0) (.num 0) 0 0 false none, .join (.num 0),
    .send (.num 0) (.num 0) 0 0 false none, .jump (pSpawnJoinD.length + 8), .stop,
    .send (.num 0) (.num 0) 0 0 false none, .jump (pSpawnJoinD.length + 8)]

/-- The spawn-and-join program. -/
def p_spawnjoin : String := printTextOf pSpawnJoinD pSpawnJoinS

theorem pSpawnJoin_ne : pSpawnJoinD.length + pSpawnJoinS.length ≠ 0 := by
  simp only [pSpawnJoinD, m1RowDecls_eq, pSpawnJoinS, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pSpawnJoin_declPrintable : ∀ d ∈ pSpawnJoinD, DeclPrintable d := by
  intro d hd
  simp only [pSpawnJoinD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1)) <;> exact True.intro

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
    rowsOfText p_spawnjoin = [7, 3, 18, 19, 24, 25, 26, 27] ∧ osOfText p_spawnjoin = 0 ∧
    entriesOfText p_spawnjoin = [(1, 4 + m1Rows.length + 7)] ∧ durableOfText p_spawnjoin = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_spawnjoin,
      declLines_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk pSpawnJoin_ne,
      rowsOfText_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk pSpawnJoin_ne,
      osOfText_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk pSpawnJoin_ne,
      entriesOfText_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk pSpawnJoin_ne,
      durableOfText_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk pSpawnJoin_ne]
        <;> simp only [pSpawnJoinD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pSpawnJoin_entry : (elaborateText p_spawnjoin).entry 1 =
    4 + m1Rows.length + 7 := by
  simp only [p_spawnjoin, entry_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
    pSpawnJoin_ne]
  simp only [pSpawnJoinD, m1RowDecls_eq, List.cons_append, List.nil_append]
  rfl

theorem pSpawnJoin_sites : sitesOf p_spawnjoin =
    (pSpawnJoinS.map fun s => joinWords (printStmt s)).flatMap lineSites :=
  sitesOf_printTextOf pSpawnJoin_textOk pSpawnJoin_ne

/-- The header of `p_preempt`: context `2` enters at its body index `7`. -/
def pPreemptD : List DeclLine :=
  [.entry 2 (4 + m1Rows.length + 7), .row 7, .row 3, .row 18] ++ m1RowDecls

/-- The body of `p_preempt`: spawn context `2`, preempt it, send and stop; the spawned
    context's sending loop head is at body index `7`. The `const 0` after the `preempt`
    overwrites the register the preempt execution labelled with `1 <<< 64`, so the
    following send carries label `0`. -/
def pPreemptS : List Stmt :=
  [.const (.num 0) 2, .send (.num 0) (.num 0) 0 0 false none, .spawn (.num 0) 0,
    .preempt (.num 0), .const (.num 0) 0, .send (.num 0) (.num 0) 0 0 false none, .stop,
    .send (.num 0) (.num 0) 0 0 false none, .jump (pPreemptD.length + 7)]

/-- The preempt program. -/
def p_preempt : String := printTextOf pPreemptD pPreemptS

theorem pPreempt_ne : pPreemptD.length + pPreemptS.length ≠ 0 := by
  simp only [pPreemptD, m1RowDecls_eq, pPreemptS, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pPreempt_declPrintable : ∀ d ∈ pPreemptD, DeclPrintable d := by
  intro d hd
  simp only [pPreemptD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1)) <;> exact True.intro

theorem pPreempt_textOk : ∀ s ∈ pPreemptS, StmtTextOk s := by
  intro s hs
  simp only [pPreemptS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_send_none
  · exact stmtTextOk_spawn
  · exact stmtTextOk_preempt
  · exact stmtTextOk_const
  · exact stmtTextOk_send_none
  · exact stmtTextOk_stop
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

theorem pPreempt_code : ∀ i s, pPreemptS[i]? = some s →
    (elaborateText p_preempt).instr (pPreemptD.length + i) =
      some (elaborateStmt (namedRegs p_preempt) s) :=
  fun i s hs => elaborateText_printTextOf_instr pPreempt_textOk pPreempt_ne hs

theorem pPreempt_text : declLines p_preempt = pPreemptD ∧ rowsOfText p_preempt = [7, 3, 18, 19, 24, 25, 26, 27] ∧
    osOfText p_preempt = 0 ∧ entriesOfText p_preempt = [(2, 4 + m1Rows.length + 7)] ∧
    durableOfText p_preempt = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_preempt,
      declLines_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne,
      rowsOfText_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne,
      osOfText_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne,
      entriesOfText_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne,
      durableOfText_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne]
        <;> simp only [pPreemptD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pPreempt_entry : (elaborateText p_preempt).entry 2 =
    4 + m1Rows.length + 7 := by
  simp only [p_preempt, entry_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne]
  simp only [pPreemptD, m1RowDecls_eq, List.cons_append, List.nil_append]
  rfl

theorem pPreempt_sites : sitesOf p_preempt =
    (pPreemptS.map fun s => joinWords (printStmt s)).flatMap lineSites :=
  sitesOf_printTextOf pPreempt_textOk pPreempt_ne

end Gabbro.Core.Goal.M1
