module

public import Core.Trusted.Proofs.K3.M1.DeclOf
public import Core.Trusted.Proofs.K3.M1.StmtOk
public import Core.Trusted.Proofs.K3.M1.LineSites

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref

/-!
  The output-first session program `p_sessC` (assignment K3-W5, continuation): the
  caller side of the session of `p_sessA` (channel `0`, question `0`, side `false`,
  transitions `[(0,false,0,0),(0,true,0,0)]`), but its body sends first and only
  then enters the echo loop `take/msgPayload/send`. Paired with the callee-side
  `p_sessB` (which asks, then takes), the first causal edge is `C`'s send into `B`'s
  take, so the ping-pong `C_out -> B_in -> B_out -> C_in -> ...` is acyclic, where
  the input-first pair `p_sessA`/`p_sessB` cycles (both ask, then both take).
-/

/-- The output-first body: a send segment first, then the echo loop `take`,
    `msgPayload`, `send`, whose head is at body index `1`, absolute line
    `head + 1`. The first send reads payload register `2` (still `0` at entry) on
    channel register `0` (still `0`), as the loop send reads the taken payload. -/
def outBody (head : Nat) : List Stmt :=
  [.send (.num 0) (.num 2) 0 0 false none, .take (.num 1) (.num 0),
    .msgPayload (.num 2) (.num 1), .send (.num 0) (.num 2) 0 0 false none,
    .jump (head + 1)]

theorem outBody_textOk (head : Nat) : ∀ s ∈ outBody head, StmtTextOk s := by
  intro s hs
  simp only [outBody, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_send_none
  · exact stmtTextOk_take
  · exact stmtTextOk_msgPayload
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

theorem outBody_sites (head : Nat) : sitesOf (printTextOf [] (outBody head)) =
    [[Effect.send], [Effect.send]] := by
  have hne : ([] : List DeclLine).length + (outBody head).length ≠ 0 := by
    simp only [outBody, List.length_cons, List.length_nil]; omega
  simp only [sitesOf_printTextOf (outBody_textOk head) hne] <;>
    simp only [outBody, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, lineSites_printStmt_send, lineSites_printStmt_take,
      lineSites_printStmt_msgPayload, lineSites_printStmt_jump] <;>
    rfl

/-- The header of `p_sessC`: channel `0`, question `0`, the caller side of the
    session, exactly as for `p_sessA`. -/
def pSessCD : List DeclLine :=
  [.session 0 0 false [(0, false, 0, 0), (0, true, 0, 0)], .row 7, .row 3, .row 18, .row 20] ++
    m1RowDecls

/-- The body of `p_sessC`: the output-first echo loop, its head at absolute line
    `5`. -/
def pSessCS : List Stmt := outBody pSessCD.length

/-- The output-first caller-side session program. -/
def p_sessC : String := printTextOf pSessCD pSessCS

theorem pSessC_ne : pSessCD.length + pSessCS.length ≠ 0 := by
  simp only [pSessCD, m1RowDecls_eq, pSessCS, outBody, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pSessC_declPrintable : ∀ d ∈ pSessCD, DeclPrintable d := by
  intro d hd
  simp only [pSessCD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1)) <;> exact True.intro

theorem pSessC_textOk : ∀ s ∈ pSessCS, StmtTextOk s :=
  outBody_textOk pSessCD.length

theorem pSessC_code : ∀ i s, pSessCS[i]? = some s →
    (elaborateText p_sessC).instr (pSessCD.length + i) =
      some (elaborateStmt (namedRegs p_sessC) s) :=
  fun i s hs => elaborateText_printTextOf_instr pSessC_textOk pSessC_ne hs

theorem pSessC_text : declLines p_sessC = pSessCD ∧ rowsOfText p_sessC = [7, 3, 18, 20, 19, 24, 25, 26, 27] ∧
    osOfText p_sessC = 0 ∧ entriesOfText p_sessC = [] ∧ durableOfText p_sessC = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_sessC, declLines_printTextOf pSessC_declPrintable pSessC_textOk pSessC_ne,
      rowsOfText_printTextOf pSessC_declPrintable pSessC_textOk pSessC_ne,
      osOfText_printTextOf pSessC_declPrintable pSessC_textOk pSessC_ne,
      entriesOfText_printTextOf pSessC_declPrintable pSessC_textOk pSessC_ne,
      durableOfText_printTextOf pSessC_declPrintable pSessC_textOk pSessC_ne]
        <;> simp only [pSessCD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pSessC_decl : (Decl.ofText p_sessC).session 0 =
    some (0, false, [(0, false, 0, 0), (0, true, 0, 0)]) := by
  simp only [p_sessC, decl_session_printTextOf pSessC_declPrintable pSessC_textOk pSessC_ne]
  simp only [pSessCD, m1RowDecls_eq, List.cons_append, List.nil_append]
  rfl

theorem pSessC_sites : sitesOf p_sessC = [[Effect.send], [Effect.send]] := by
  have hne : pSessCD.length + pSessCS.length ≠ 0 := pSessC_ne
  simp only [p_sessC, sitesOf_printTextOf pSessC_textOk hne] <;> simp only [pSessCS, outBody,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    lineSites_printStmt_send, lineSites_printStmt_take, lineSites_printStmt_msgPayload,
    lineSites_printStmt_jump] <;> rfl

end Gabbro.Core.Goal.M1.Session2
