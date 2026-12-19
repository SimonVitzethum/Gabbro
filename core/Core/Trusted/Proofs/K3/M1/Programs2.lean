module

public import Core.Trusted.Proofs.K3.M1.DeclOf
public import Core.Trusted.Proofs.K3.M1.StmtOk
public import Core.Trusted.Proofs.K3.M1.LineSites

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The probabilistic programs of M1 and `p_out`, with their ground facts from the
  transport: `p_ends`, `p_term`, `p_priv`, `p_guess`, `p_out`. Jump and branch
  targets name text lines relative to the header length.
-/

/-- The header of `p_ends`: question `0` is a fair coin, and context `0` ends with
    probability `1/2` within `100` steps. -/
def pEndsD : List DeclLine :=
  [.random 0 [1, 1], .ends 0 100 1 2, .row 7, .row 3, .row 18, .row 17] ++
    m1RowDecls

/-- The body of `p_ends`: ask once, branch on the payload to a long sending loop at
    body index `5`, else stop. -/
def pEndsS : List Stmt :=
  [.ask (.num 0), .take (.num 1) (.num 0), .msgPayload (.num 2) (.num 1),
    .branch (.num 2) (pEndsD.length + 5), .stop, .take (.num 1) (.num 0),
    .send (.num 0) (.num 0) 0 0 false none, .jump (pEndsD.length + 5)]

/-- The probabilistic ending program. -/
def p_ends : String := printTextOf pEndsD pEndsS

theorem pEnds_ne : pEndsD.length + pEndsS.length ≠ 0 := by
  simp only [pEndsD, m1RowDecls_eq, pEndsS, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pEnds_declPrintable : ∀ d ∈ pEndsD, DeclPrintable d := by
  intro d hd
  simp only [pEndsD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1))
  · exact List.cons_ne_nil _ _
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

theorem pEnds_textOk : ∀ s ∈ pEndsS, StmtTextOk s := by
  intro s hs
  simp only [pEndsS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_ask
  · exact stmtTextOk_take
  · exact stmtTextOk_msgPayload
  · exact stmtTextOk_branch
  · exact stmtTextOk_stop
  · exact stmtTextOk_take
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

theorem pEnds_code : ∀ i s, pEndsS[i]? = some s →
    (elaborateText p_ends).instr (pEndsD.length + i) =
      some (elaborateStmt (namedRegs p_ends) s) :=
  fun i s hs => elaborateText_printTextOf_instr pEnds_textOk pEnds_ne hs

theorem pEnds_text : declLines p_ends = pEndsD ∧ rowsOfText p_ends = [7, 3, 18, 17, 19, 24, 25, 26, 27] ∧
    osOfText p_ends = 0 ∧ entriesOfText p_ends = [] ∧ durableOfText p_ends = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_ends, declLines_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne,
      rowsOfText_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne,
      osOfText_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne,
      entriesOfText_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne,
      durableOfText_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne] <;>
    simp only [pEndsD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pEnds_decl : (Decl.ofText p_ends).ends = [(0, 100, 1, 2)] ∧
    (Decl.ofText p_ends).random 0 = [1, 1] := by
  refine ⟨?_, ?_⟩
  · simp only [p_ends, decl_ends_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
    simp only [pEndsD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · simp only [p_ends, decl_random_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
    simp only [pEndsD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl

theorem pEnds_sites : sitesOf p_ends =
    (pEndsS.map fun s => joinWords (printStmt s)).flatMap lineSites :=
  sitesOf_printTextOf pEnds_textOk pEnds_ne

/-- The header of `p_term`: question `0` is a fair coin, context `0` terminates,
    with expected time at most `1000`. -/
def pTermD : List DeclLine :=
  [.random 0 [1, 1], .terminates 0, .expected 0 1000, .row 7, .row 3, .row 18, .row 17] ++
    m1RowDecls

/-- The body of `p_term`: ask once, then take answers in a counting loop of at most
    ten rounds, branching to the stop at body index `10` on a nonzero payload. -/
def pTermS : List Stmt :=
  [.ask (.num 0), .const (.num 3) 0, .const (.num 4) 10, .const (.num 5) 1,
    .take (.num 1) (.num 0), .msgPayload (.num 2) (.num 1), .branch (.num 2) (pTermD.length + 10),
    .arith .add (.num 3) (.num 3) (.num 5), .arith .sub (.num 6) (.num 4) (.num 3),
    .branch (.num 6) (pTermD.length + 4), .stop]

/-- The terminating probabilistic program. -/
def p_term : String := printTextOf pTermD pTermS

theorem pTerm_ne : pTermD.length + pTermS.length ≠ 0 := by
  simp only [pTermD, m1RowDecls_eq, pTermS, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pTerm_declPrintable : ∀ d ∈ pTermD, DeclPrintable d := by
  intro d hd
  simp only [pTermD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1))
  · exact List.cons_ne_nil _ _
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

theorem pTerm_textOk : ∀ s ∈ pTermS, StmtTextOk s := by
  intro s hs
  simp only [pTermS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_ask
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_take
  · exact stmtTextOk_msgPayload
  · exact stmtTextOk_branch
  · exact stmtTextOk_arith
  · exact stmtTextOk_arith
  · exact stmtTextOk_branch
  · exact stmtTextOk_stop

theorem pTerm_code : ∀ i s, pTermS[i]? = some s →
    (elaborateText p_term).instr (pTermD.length + i) =
      some (elaborateStmt (namedRegs p_term) s) :=
  fun i s hs => elaborateText_printTextOf_instr pTerm_textOk pTerm_ne hs

theorem pTerm_text : declLines p_term = pTermD ∧ rowsOfText p_term = [7, 3, 18, 17, 19, 24, 25, 26, 27] ∧
    osOfText p_term = 0 ∧ entriesOfText p_term = [] ∧ durableOfText p_term = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_term, declLines_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne,
      rowsOfText_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne,
      osOfText_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne,
      entriesOfText_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne,
      durableOfText_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne] <;>
    simp only [pTermD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pTerm_decl : (Decl.ofText p_term).terminates 0 = true ∧
    (Decl.ofText p_term).expected 0 = some 1000 ∧
    (Decl.ofText p_term).random 0 = [1, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [p_term, decl_terminates_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
    simp only [pTermD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · simp only [p_term, decl_expected_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
    simp only [pTermD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · simp only [p_term, decl_random_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
    simp only [pTermD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl

theorem pTerm_sites : sitesOf p_term =
    (pTermS.map fun s => joinWords (printStmt s)).flatMap lineSites :=
  sitesOf_printTextOf pTerm_textOk pTerm_ne

/-- The header of `p_priv`: question `0` has privacy parameters `(4, 2)`,
    questions `1` and `2` are fair coins, the host is the blind one (`os 1`), and
    catalogue rows `5`, `15`, `7`, `3`, `18` and `17` are selected. -/
def pPrivD : List DeclLine :=
  [.privacy 0 4 2, .random 1 [1, 1], .random 2 [1, 1], .os 1, .row 5, .row 15, .row 7, .row 3,
    .row 18, .row 17] ++ m1RowDecls

/-- The body of `p_priv`: the question numbers `0`, `1`, `2` are set by `const` into
    the dedicated registers `7`, `8`, `9`; ask all three questions once, reduce the
    private answer `A` to its low bit (`land` with the constant-`1` register `8`),
    send `B1 ∧ ((A ∧ 1) ∨ B2)` once on channel `0` after clearing every register
    except the payload register `6` by `const 0`, and stop. -/
def pPrivS : List Stmt :=
  [.const (.num 7) 0, .const (.num 8) 1, .const (.num 9) 2,
    .ask (.num 7), .take (.num 1) (.num 7), .msgPayload (.num 2) (.num 1),
    .ask (.num 8), .take (.num 1) (.num 8), .msgPayload (.num 3) (.num 1),
    .ask (.num 9), .take (.num 1) (.num 9), .msgPayload (.num 4) (.num 1),
    .arith .land (.num 5) (.num 2) (.num 8), .arith .lor (.num 5) (.num 5) (.num 4),
    .arith .land (.num 6) (.num 3) (.num 5),
    .const (.num 0) 0, .const (.num 1) 0, .const (.num 5) 0, .const (.num 2) 0,
    .const (.num 3) 0, .const (.num 4) 0, .const (.num 7) 0, .const (.num 8) 0,
    .const (.num 9) 0, .send (.num 0) (.num 6) 0 0 false none, .stop]

/-- The private probabilistic program. -/
def p_priv : String := printTextOf pPrivD pPrivS

theorem pPriv_ne : pPrivD.length + pPrivS.length ≠ 0 := by
  simp only [pPrivD, m1RowDecls_eq, pPrivS, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pPriv_declPrintable : ∀ d ∈ pPrivD, DeclPrintable d := by
  intro d hd
  simp only [pPrivD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1))
  · exact True.intro
  · exact List.cons_ne_nil _ _
  · exact List.cons_ne_nil _ _
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

theorem pPriv_textOk : ∀ s ∈ pPrivS, StmtTextOk s := by
  intro s hs
  simp only [pPrivS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_ask
  · exact stmtTextOk_take
  · exact stmtTextOk_msgPayload
  · exact stmtTextOk_ask
  · exact stmtTextOk_take
  · exact stmtTextOk_msgPayload
  · exact stmtTextOk_ask
  · exact stmtTextOk_take
  · exact stmtTextOk_msgPayload
  · exact stmtTextOk_arith
  · exact stmtTextOk_arith
  · exact stmtTextOk_arith
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_send_none
  · exact stmtTextOk_stop

theorem pPriv_code : ∀ i s, pPrivS[i]? = some s →
    (elaborateText p_priv).instr (pPrivD.length + i) =
      some (elaborateStmt (namedRegs p_priv) s) :=
  fun i s hs => elaborateText_printTextOf_instr pPriv_textOk pPriv_ne hs

theorem pPriv_text : declLines p_priv = pPrivD ∧ rowsOfText p_priv = [5, 15, 7, 3, 18, 17, 19, 24, 25, 26, 27] ∧
    osOfText p_priv = 1 ∧ entriesOfText p_priv = [] ∧ durableOfText p_priv = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_priv, declLines_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne,
      rowsOfText_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne,
      osOfText_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne,
      entriesOfText_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne,
      durableOfText_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne] <;>
    simp only [pPrivD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pPriv_decl : (Decl.ofText p_priv).privacy 0 = some (4, 2) ∧
    (Decl.ofText p_priv).random 1 = [1, 1] ∧ (Decl.ofText p_priv).random 2 = [1, 1] ∧
    (Decl.ofText p_priv).random 0 = [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [p_priv, decl_privacy_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
    simp only [pPrivD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · simp only [p_priv, decl_random_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
    simp only [pPrivD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · simp only [p_priv, decl_random_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
    simp only [pPrivD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · simp only [p_priv, decl_random_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
    simp only [pPrivD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl

theorem pPriv_sites : sitesOf p_priv =
    (pPrivS.map fun s => joinWords (printStmt s)).flatMap lineSites :=
  sitesOf_printTextOf pPriv_textOk pPriv_ne

/-- The header of `p_guess`: questions `0` and `1` are fair coins, question `0`
    is guessable from the answers within parameters `(1, 2, 2)`, the host is
    the blind one (`os 1`), and catalogue rows `5`, `15`, `7`, `3`, `18` and `17`
    are selected. -/
def pGuessD : List DeclLine :=
  [.random 0 [1, 1], .random 1 [1, 1], .guess 0 1 2 2, .os 1, .row 5, .row 15, .row 7, .row 3,
    .row 18, .row 17] ++ m1RowDecls

/-- The body of `p_guess`: the question numbers `0` and `1` are set by `const` into
    the dedicated registers `7` and `8`; ask both questions once, send the parity
    of the two payloads (`land` with `1` of their sum, which is their xor on the
    low bit, there being no xor operation) once on channel `0` after clearing
    every register except the payload register `6` by `const 0`, and stop. -/
def pGuessS : List Stmt :=
  [.const (.num 7) 0, .const (.num 8) 1,
    .ask (.num 7), .take (.num 1) (.num 7), .msgPayload (.num 2) (.num 1),
    .ask (.num 8), .take (.num 1) (.num 8), .msgPayload (.num 3) (.num 1),
    .arith .add (.num 6) (.num 2) (.num 3), .arith .land (.num 6) (.num 6) (.num 8),
    .const (.num 0) 0, .const (.num 1) 0, .const (.num 2) 0, .const (.num 3) 0,
    .const (.num 7) 0, .const (.num 8) 0,
    .send (.num 0) (.num 6) 0 0 false none, .stop]

/-- The guessing probabilistic program. -/
def p_guess : String := printTextOf pGuessD pGuessS

theorem pGuess_ne : pGuessD.length + pGuessS.length ≠ 0 := by
  simp only [pGuessD, m1RowDecls_eq, pGuessS, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pGuess_declPrintable : ∀ d ∈ pGuessD, DeclPrintable d := by
  intro d hd
  simp only [pGuessD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1))
  · exact List.cons_ne_nil _ _
  · exact List.cons_ne_nil _ _
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

theorem pGuess_textOk : ∀ s ∈ pGuessS, StmtTextOk s := by
  intro s hs
  simp only [pGuessS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_ask
  · exact stmtTextOk_take
  · exact stmtTextOk_msgPayload
  · exact stmtTextOk_ask
  · exact stmtTextOk_take
  · exact stmtTextOk_msgPayload
  · exact stmtTextOk_arith
  · exact stmtTextOk_arith
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_send_none
  · exact stmtTextOk_stop

theorem pGuess_code : ∀ i s, pGuessS[i]? = some s →
    (elaborateText p_guess).instr (pGuessD.length + i) =
      some (elaborateStmt (namedRegs p_guess) s) :=
  fun i s hs => elaborateText_printTextOf_instr pGuess_textOk pGuess_ne hs

theorem pGuess_text : declLines p_guess = pGuessD ∧ rowsOfText p_guess = [5, 15, 7, 3, 18, 17, 19, 24, 25, 26, 27] ∧
    osOfText p_guess = 1 ∧ entriesOfText p_guess = [] ∧ durableOfText p_guess = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_guess, declLines_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne,
      rowsOfText_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne,
      osOfText_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne,
      entriesOfText_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne,
      durableOfText_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne] <;>
    simp only [pGuessD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pGuess_decl : (Decl.ofText p_guess).guess 0 = some (1, 2, 2) ∧
    (Decl.ofText p_guess).random 0 = [1, 1] ∧ (Decl.ofText p_guess).random 1 = [1, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [p_guess, decl_guess_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
    simp only [pGuessD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · simp only [p_guess, decl_random_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
    simp only [pGuessD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · simp only [p_guess, decl_random_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
    simp only [pGuessD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl

theorem pGuess_sites : sitesOf p_guess =
    (pGuessS.map fun s => joinWords (printStmt s)).flatMap lineSites :=
  sitesOf_printTextOf pGuess_textOk pGuess_ne

/-- The header of `p_out`: context `1` is outside with clearance `0`, and catalogue
    rows `32` (the confinement of outside party `1`), `304` (pages of at most `2 ^ 9`
    words), `13` (coherent DMA), `21` (IOMMU flush) and `22` (`noSignals`: the host stops
    no single context and lets no handler run in one) are selected: a text declaring an
    outside party selects rows `13`, `21` and `22`. -/
def pOutD : List DeclLine :=
  [.outside 1 0, .row 32, .row 304, .row 7, .row 3, .row 18, .row 13, .row 21, .row 22] ++
    m1RowDecls

/-- The body of `p_out`: allocate one whole page (`allocP`, page count `1` in register `3`, status in
    register `9`) and branch on the status at once: on failure (status `0`) the handle register holds
    `noCap`, so the program jumps straight into the send loop at body index `16` without ever using the
    handle. On success it stores `7` sequentially ordered at the first word while the program still
    holds the cell, then grants it to context `1` (register `3`). A second whole-page allocation,
    likewise status-checked, is shared with context `1` and then revoked. The send loop head is at
    address `25`; jump and branch targets are relative to the header length. -/
def pOutS : List Stmt :=
  [.const (.num 3) 1, .allocP (.num 1) (.num 9) (.num 3) 0 0, .branch (.num 9) (pOutD.length + 4),
    .jump (pOutD.length + 16),
    .const (.num 0) 0, .const (.num 2) 7, .store (.num 1) (.num 0) (.num 2) .sc 0 1 none,
    .const (.num 3) 1, .grant (.num 1) (.num 3) none, .const (.num 3) 1,
    .allocP (.num 1) (.num 9) (.num 3) 0 0, .branch (.num 9) (pOutD.length + 13),
    .jump (pOutD.length + 16), .const (.num 3) 1,
    .share (.num 1) (.num 3), .revoke (.num 1), .send (.num 0) (.num 0) 0 0 false none,
    .jump (pOutD.length + 16)]

/-- The outside program. -/
def p_out : String := printTextOf pOutD pOutS

theorem pOut_ne : pOutD.length + pOutS.length ≠ 0 := by
  simp only [pOutD, m1RowDecls_eq, pOutS, List.length_cons, List.length_nil,
    List.length_append]; omega

theorem pOut_declPrintable : ∀ d ∈ pOutD, DeclPrintable d := by
  intro d hd
  simp only [pOutD, m1RowDecls_eq, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  (rcases hd with rfl | h1) <;> (repeat' (first | (rcases h1 with rfl | h1) | subst h1)) <;> exact True.intro

theorem pOut_textOk : ∀ s ∈ pOutS, StmtTextOk s := by
  intro s hs
  simp only [pOutS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_allocP
  · exact stmtTextOk_branch
  · exact stmtTextOk_jump
  · exact stmtTextOk_const
  · exact stmtTextOk_const
  · exact stmtTextOk_store
  · exact stmtTextOk_const
  · exact stmtTextOk_grant_none
  · exact stmtTextOk_const
  · exact stmtTextOk_allocP
  · exact stmtTextOk_branch
  · exact stmtTextOk_jump
  · exact stmtTextOk_const
  · exact stmtTextOk_share
  · exact stmtTextOk_revoke
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

theorem pOut_code : ∀ i s, pOutS[i]? = some s →
    (elaborateText p_out).instr (pOutD.length + i) =
      some (elaborateStmt (namedRegs p_out) s) :=
  fun i s hs => elaborateText_printTextOf_instr pOut_textOk pOut_ne hs

theorem pOut_text : declLines p_out = pOutD ∧ rowsOfText p_out = [32, 304, 7, 3, 18, 13, 21, 22, 19, 24, 25, 26, 27] ∧
    osOfText p_out = 0 ∧ entriesOfText p_out = [] ∧ durableOfText p_out = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p_out, declLines_printTextOf pOut_declPrintable pOut_textOk pOut_ne,
      rowsOfText_printTextOf pOut_declPrintable pOut_textOk pOut_ne,
      osOfText_printTextOf pOut_declPrintable pOut_textOk pOut_ne,
      entriesOfText_printTextOf pOut_declPrintable pOut_textOk pOut_ne,
      durableOfText_printTextOf pOut_declPrintable pOut_textOk pOut_ne] <;>
    simp only [pOutD, m1RowDecls_eq, List.cons_append, List.nil_append] <;> rfl

theorem pOut_decl : (Decl.ofText p_out).outside 1 = true ∧
    (∀ c, c ≠ 1 → (Decl.ofText p_out).outside c = false) ∧
    (Decl.ofText p_out).clearance 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [p_out, decl_outside_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
    simp only [pOutD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl
  · intro c hc
    have hbeq : ((1 : Nat) == c) = false := by
      cases hcb : (1 : Nat) == c with
      | false => rfl
      | true =>
        have heq := beq_iff_eq.mp hcb
        exact absurd heq.symm hc
    simp only [p_out, decl_outside_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
    simp only [pOutD, m1RowDecls_eq, List.cons_append, List.nil_append, List.any_cons,
      List.any_nil, hbeq, Bool.false_or]
  · simp only [p_out, decl_clearance_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
    simp only [pOutD, m1RowDecls_eq, List.cons_append, List.nil_append]
    rfl

theorem pOut_sites : sitesOf p_out =
    (pOutS.map fun s => joinWords (printStmt s)).flatMap lineSites :=
  sitesOf_printTextOf pOut_textOk pOut_ne

end Gabbro.Core.Goal.M1
