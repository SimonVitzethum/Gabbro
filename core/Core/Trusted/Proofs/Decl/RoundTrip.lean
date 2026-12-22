module

public import Core.Staged.Decl.Print
public import Core.Trusted.Proofs.Decl.ParseStmt
public import Core.Trusted.Proofs.Decl.PrintTheorems

@[expose] public section

namespace Gabbro.Core.Ref

/-
  The canonicalisation round trip at skeleton depth: a printable form's printed word list parses
  back to the form. Each case unfolds the print function and the parse dispatch; the dispatch's
  head-word comparisons between literal words are reduced structurally (`beq_iff_eq`,
  `String.reduceToList`, `List.cons.injEq`, `Char.reduceEq`, `Bool.or_eq_true`, `ite_true` and
  `ite_false`); the operand, order, arithmetic and numeral rewrites are the lemmas of
  `Decl/Print`, the `execFlag` equations are local to this module.
-/

theorem natWord_boolWord (b : Bool) :
    natWord (boolWord b) = some (if b then 1 else 0) :=
  natWord_numWord _

theorem execFlag_append_singleton_x {ops : List (List Char)} :
    execFlag (ops ++ ["x".toList]) = (true, ops) := by
  simp only [execFlag, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    List.dropLast_concat,
    beq_iff_eq, eq_self_iff_true, ite_true]

theorem execFlag_of_getLast?_ne {ops : List (List Char)} {w : List Char}
    (hlast : ops.getLast? = some w) (hw : w ≠ "x".toList) :
    execFlag ops = (false, ops) := by
  simp only [execFlag, hlast, beq_iff_eq, hw, ite_false]

theorem parse_printStmt_const {r : Operand} {n : Nat} (hs : StmtPrintable (.const r n)) :
    parseLineWords (printStmt (.const r n)) = some (.const r n) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hs,
      natWord_numWord, ite_true, ite_false] <;> rfl

theorem parse_printStmt_arith {o : ArithOp} {r : Operand} {a : Operand} {b : Operand} (hs : StmtPrintable (.arith o r a b)) :
    parseLineWords (printStmt (.arith o r a b)) = some (.arith o r a b) := by
    obtain ⟨hr, ha, hb⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, arithOfWord_wordOfArith,
      parseOperand_printOperand hr, parseOperand_printOperand ha, parseOperand_printOperand hb,
      ite_true, ite_false] <;> rfl

theorem parse_printStmt_jump {t : Nat} (hs : StmtPrintable (.jump t)) :
    parseLineWords (printStmt (.jump t)) = some (.jump t) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true,
      ite_false] <;> rfl

theorem parse_printStmt_branch {r : Operand} {t : Nat} (hs : StmtPrintable (.branch r t)) :
    parseLineWords (printStmt (.branch r t)) = some (.branch r t) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hs,
      natWord_numWord, ite_true, ite_false] <;> rfl

theorem parse_printStmt_alloc {k : Operand} {size : Operand} {label : Nat} {kind : Nat} {purpose : Nat} {exec : Bool} (hs : StmtPrintable (.alloc k size label kind purpose exec)) :
    parseLineWords (printStmt (.alloc k size label kind purpose exec)) = some (.alloc k size label kind purpose exec) := by
    obtain ⟨hk, hsize⟩ := hs
    cases exec with
    | false =>
      have hlast : [printOperand k, printOperand size, numWord label, numWord kind,
          numWord purpose].getLast? = some (numWord purpose) := rfl
      have hmem : 'x' ∈ "x".toList := List.mem_cons_self
      have hnd : ¬ 'x'.isDigit := by
        have hfalse : 'x'.isDigit = false := rfl
        simp only [hfalse, Bool.false_eq_true, not_false_eq_true]
      have hne : numWord purpose ≠ "x".toList :=
        numWord_ne_of_mem_nondigit hmem hnd
      have hexec : execFlag [printOperand k, printOperand size, numWord label, numWord kind,
            numWord purpose] =
          (false, [printOperand k, printOperand size, numWord label, numWord kind,
            numWord purpose]) :=
        execFlag_of_getLast?_ne hlast hne
      simp only [printStmt, execSuffix, hexec, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true,
        and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
        parseOperand_printOperand hk, parseOperand_printOperand hsize, natWord_numWord,
        ite_true, ite_false] <;> rfl
    | true =>
      have hexec : execFlag [printOperand k, printOperand size, numWord label, numWord kind,
            numWord purpose, ['x']] =
          (true, [printOperand k, printOperand size, numWord label, numWord kind,
            numWord purpose]) :=
        execFlag_append_singleton_x (ops := [printOperand k, printOperand size, numWord label,
          numWord kind, numWord purpose])
      simp only [printStmt, execSuffix, hexec, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true,
        and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
        parseOperand_printOperand hk, parseOperand_printOperand hsize, natWord_numWord,
        ite_true, ite_false] <;> rfl

theorem parse_printStmt_allocS {k : Operand} {st : Operand} {size : Operand} {label : Nat} {kind : Nat} {purpose : Nat} {exec : Bool} (hs : StmtPrintable (.allocS k st size label kind purpose exec)) :
    parseLineWords (printStmt (.allocS k st size label kind purpose exec)) = some (.allocS k st size label kind purpose exec) := by
    obtain ⟨hk, hst, hsize⟩ := hs
    cases exec with
    | false =>
      have hlast : [printOperand k, printOperand st, printOperand size, numWord label,
          numWord kind, numWord purpose].getLast? = some (numWord purpose) := rfl
      have hmem : 'x' ∈ "x".toList := List.mem_cons_self
      have hnd : ¬ 'x'.isDigit := by
        have hfalse : 'x'.isDigit = false := rfl
        simp only [hfalse, Bool.false_eq_true, not_false_eq_true]
      have hne : numWord purpose ≠ "x".toList :=
        numWord_ne_of_mem_nondigit hmem hnd
      have hexec : execFlag [printOperand k, printOperand st, printOperand size, numWord label,
            numWord kind, numWord purpose] =
          (false, [printOperand k, printOperand st, printOperand size, numWord label,
            numWord kind, numWord purpose]) :=
        execFlag_of_getLast?_ne hlast hne
      simp only [printStmt, execSuffix, hexec, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true,
        and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
        parseOperand_printOperand hk, parseOperand_printOperand hst,
        parseOperand_printOperand hsize, natWord_numWord, ite_true, ite_false] <;> rfl
    | true =>
      have hexec : execFlag [printOperand k, printOperand st, printOperand size, numWord label,
            numWord kind, numWord purpose, ['x']] =
          (true, [printOperand k, printOperand st, printOperand size, numWord label,
            numWord kind, numWord purpose]) :=
        execFlag_append_singleton_x (ops := [printOperand k, printOperand st, printOperand size,
          numWord label, numWord kind, numWord purpose])
      simp only [printStmt, execSuffix, hexec, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true,
        and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
        parseOperand_printOperand hk, parseOperand_printOperand hst,
        parseOperand_printOperand hsize, natWord_numWord, ite_true, ite_false] <;> rfl

theorem parse_printStmt_free {k : Operand} (hs : StmtPrintable (.free k)) :
    parseLineWords (printStmt (.free k)) = some (.free k) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hs,
      ite_true, ite_false] <;> rfl

theorem parse_printStmt_load {r : Operand} {k : Operand} {off : Operand} {order : Order} {ty : Nat} {width : Nat} (hs : StmtPrintable (.load r k off order ty width)) :
    parseLineWords (printStmt (.load r k off order ty width)) = some (.load r k off order ty width) := by
    obtain ⟨hr, hk, hoff⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, orderOfWord_wordOfOrder,
      parseOperand_printOperand hr, parseOperand_printOperand hk, parseOperand_printOperand hoff,
      natWord_numWord, ite_true, ite_false] <;> rfl

theorem parse_printStmt_store {k : Operand} {off : Operand} {v : Operand} {order : Order} {ty : Nat} {width : Nat} {auth : Option Operand} (hs : StmtPrintable (.store k off v order ty width auth)) :
    parseLineWords (printStmt (.store k off v order ty width auth)) = some (.store k off v order ty width auth) := by
    obtain ⟨hk, hoff, hv, hauth⟩ := hs
    cases auth with
    | none =>
      simp only [printStmt, optSuffix, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true,
        and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or, orderOfWord_wordOfOrder,
        parseOperand_printOperand hk, parseOperand_printOperand hoff, parseOperand_printOperand hv,
        natWord_numWord, ite_true, ite_false] <;> rfl
    | some op =>
      have hop : parseOptOperand (printOperand op) = some op :=
        parseOptOperand_printOptOperand hauth
      simp only [printStmt, optSuffix, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true,
        and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or, orderOfWord_wordOfOrder,
        parseOperand_printOperand hk, parseOperand_printOperand hoff, parseOperand_printOperand hv,
        natWord_numWord, hop, ite_true, ite_false] <;> rfl

theorem parse_printStmt_swap {r : Operand} {k : Operand} {off : Operand} {v : Operand} {order : Order} {ty : Nat} {width : Nat} (hs : StmtPrintable (.swap r k off v order ty width)) :
    parseLineWords (printStmt (.swap r k off v order ty width)) = some (.swap r k off v order ty width) := by
    obtain ⟨hr, hk, hoff, hv⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, orderOfWord_wordOfOrder,
      parseOperand_printOperand hr, parseOperand_printOperand hk, parseOperand_printOperand hoff,
      parseOperand_printOperand hv, natWord_numWord, ite_true, ite_false] <;> rfl

theorem parse_printStmt_fence {order : Order} (hs : StmtPrintable (.fence order)) :
    parseLineWords (printStmt (.fence order)) = some (.fence order) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, orderOfWord_wordOfOrder, ite_true,
      ite_false] <;> rfl

theorem parse_printStmt_send {qid : Operand} {payload : Operand} {label : Nat} {channel : Nat} {released : Bool} {auth : Option Operand} (hs : StmtPrintable (.send qid payload label channel released auth)) :
    parseLineWords (printStmt (.send qid payload label channel released auth)) = some (.send qid payload label channel released auth) := by
    obtain ⟨hq, hp, hauth⟩ := hs
    cases auth with
    | none =>
      simp only [printStmt, optSuffix, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true,
        and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
        parseOperand_printOperand hq, parseOperand_printOperand hp, natWord_numWord,
        natWord_boolWord, ite_true, ite_false] <;> cases released <;> rfl
    | some op =>
      have hop : parseOptOperand (printOperand op) = some op :=
        parseOptOperand_printOptOperand hauth
      simp only [printStmt, optSuffix, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true,
        and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
        parseOperand_printOperand hq, parseOperand_printOperand hp, natWord_numWord, hop,
        natWord_boolWord, ite_true, ite_false] <;> cases released <;> rfl

theorem parse_printStmt_ask {qid : Operand} (hs : StmtPrintable (.ask qid)) :
    parseLineWords (printStmt (.ask qid)) = some (.ask qid) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hs,
      ite_true, ite_false] <;> rfl

theorem parse_printStmt_take {m : Operand} {qid : Operand} (hs : StmtPrintable (.take m qid)) :
    parseLineWords (printStmt (.take m qid)) = some (.take m qid) := by
    obtain ⟨hm, hq⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hm,
      parseOperand_printOperand hq, ite_true, ite_false] <;> rfl

theorem parse_printStmt_grant {k : Operand} {dst : Operand} {auth : Option Operand} (hs : StmtPrintable (.grant k dst auth)) :
    parseLineWords (printStmt (.grant k dst auth)) = some (.grant k dst auth) := by
    obtain ⟨hk, hd, hauth⟩ := hs
    cases auth with
    | none =>
      simp only [printStmt, optSuffix, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true,
        and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
        parseOperand_printOperand hk, parseOperand_printOperand hd, ite_true, ite_false] <;> rfl
    | some op =>
      have hop : parseOptOperand (printOperand op) = some op :=
        parseOptOperand_printOptOperand hauth
      simp only [printStmt, optSuffix, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true,
        and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
        parseOperand_printOperand hk, parseOperand_printOperand hd, hop, ite_true,
        ite_false] <;> rfl

theorem parse_printStmt_pick {k : Operand} {i : Operand} (hs : StmtPrintable (.pick k i)) :
    parseLineWords (printStmt (.pick k i)) = some (.pick k i) := by
    obtain ⟨hk, hi⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hk,
      parseOperand_printOperand hi, ite_true, ite_false] <;> rfl

theorem parse_printStmt_quarantine {k : Operand} (hs : StmtPrintable (.quarantine k)) :
    parseLineWords (printStmt (.quarantine k)) = some (.quarantine k) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hs,
      ite_true, ite_false] <;> rfl

theorem parse_printStmt_revoke {k : Operand} (hs : StmtPrintable (.revoke k)) :
    parseLineWords (printStmt (.revoke k)) = some (.revoke k) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hs,
      ite_true, ite_false] <;> rfl

theorem parse_printStmt_erase {k : Operand} (hs : StmtPrintable (.erase k)) :
    parseLineWords (printStmt (.erase k)) = some (.erase k) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hs,
      ite_true, ite_false] <;> rfl

theorem parse_printStmt_persist {k : Operand} (hs : StmtPrintable (.persist k)) :
    parseLineWords (printStmt (.persist k)) = some (.persist k) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hs,
      ite_true, ite_false] <;> rfl

theorem parse_printStmt_protect {k : Operand} (hs : StmtPrintable (.protect k)) :
    parseLineWords (printStmt (.protect k)) = some (.protect k) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hs,
      ite_true, ite_false] <;> rfl

theorem parse_printStmt_spawn {st c : Operand} {d : Nat} (hs : StmtPrintable (.spawn st c d)) :
    parseLineWords (printStmt (.spawn st c d)) = some (.spawn st c d) := by
    obtain ⟨hst, hc⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hst, parseOperand_printOperand hc,
      natWord_numWord, ite_true, ite_false] <;> rfl

theorem parse_printStmt_join {c : Operand} (hs : StmtPrintable (.join c)) :
    parseLineWords (printStmt (.join c)) = some (.join c) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hs,
      ite_true, ite_false] <;> rfl

theorem parse_printStmt_stop  (hs : StmtPrintable (.stop)) :
    parseLineWords (printStmt (.stop)) = some (.stop) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, ite_true, ite_false] <;> rfl

theorem parse_printStmt_switchDomain {d : Nat} (hs : StmtPrintable (.switchDomain d)) :
    parseLineWords (printStmt (.switchDomain d)) = some (.switchDomain d) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true,
      ite_false] <;> rfl

theorem parse_printStmt_clock {r : Operand} (hs : StmtPrintable (.clock r)) :
    parseLineWords (printStmt (.clock r)) = some (.clock r) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hs,
      ite_true, ite_false] <;> rfl

theorem parse_printStmt_crypto {key : Operand} {nonce : Option Operand} {purpose : Nat} {algo : Option Operand} (hs : StmtPrintable (.crypto key nonce purpose algo)) :
    parseLineWords (printStmt (.crypto key nonce purpose algo)) = some (.crypto key nonce purpose algo) := by
    obtain ⟨hkey, hnonce, halgo⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hkey,
      parseOptOperand_printOptOperand hnonce, parseOptOperand_printOptOperand halgo,
      natWord_numWord, ite_true, ite_false] <;> rfl

theorem parse_printStmt_wrap {key : Operand} {dest : Operand} (hs : StmtPrintable (.wrap key dest)) :
    parseLineWords (printStmt (.wrap key dest)) = some (.wrap key dest) := by
    obtain ⟨hkey, hdest⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hkey,
      parseOperand_printOperand hdest, ite_true, ite_false] <;> rfl

theorem parse_printStmt_lock {l : Nat} {rank : Nat} (hs : StmtPrintable (.lock l rank)) :
    parseLineWords (printStmt (.lock l rank)) = some (.lock l rank) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true,
      ite_false] <;> rfl

theorem parse_printStmt_unlock {l : Nat} (hs : StmtPrintable (.unlock l)) :
    parseLineWords (printStmt (.unlock l)) = some (.unlock l) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true,
      ite_false] <;> rfl

theorem parse_printStmt_ctEq {r : Operand} {a : Operand} {b : Operand} (hs : StmtPrintable (.ctEq r a b)) :
    parseLineWords (printStmt (.ctEq r a b)) = some (.ctEq r a b) := by
    obtain ⟨hr, ha, hb⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hr,
      parseOperand_printOperand ha, parseOperand_printOperand hb, ite_true, ite_false] <;> rfl

theorem parse_printStmt_mark {p : Nat} (hs : StmtPrintable (.mark p)) :
    parseLineWords (printStmt (.mark p)) = some (.mark p) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true,
      ite_false] <;> rfl

theorem parse_printStmt_require {p : Nat} (hs : StmtPrintable (.require p)) :
    parseLineWords (printStmt (.require p)) = some (.require p) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true,
      ite_false] <;> rfl

theorem parse_printStmt_assert {r : Operand} (hs : StmtPrintable (.assert r)) :
    parseLineWords (printStmt (.assert r)) = some (.assert r) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hs,
      ite_true, ite_false] <;> rfl

theorem parse_printStmt_msgPayload {r : Operand} {m : Operand} (hs : StmtPrintable (.msgPayload r m)) :
    parseLineWords (printStmt (.msgPayload r m)) = some (.msgPayload r m) := by
    obtain ⟨hr, hm⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hr,
      parseOperand_printOperand hm, ite_true, ite_false] <;> rfl

theorem parse_printStmt_msgPresent {r : Operand} {m : Operand} (hs : StmtPrintable (.msgPresent r m)) :
    parseLineWords (printStmt (.msgPresent r m)) = some (.msgPresent r m) := by
    obtain ⟨hr, hm⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hr,
      parseOperand_printOperand hm, ite_true, ite_false] <;> rfl

theorem parse_printStmt_share {k : Operand} {dst : Operand} (hs : StmtPrintable (.share k dst)) :
    parseLineWords (printStmt (.share k dst)) = some (.share k dst) := by
    obtain ⟨hk, hd⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hk,
      parseOperand_printOperand hd, ite_true, ite_false] <;> rfl

theorem parse_printStmt_hash {r : Operand} {a : Operand} {b : Operand} (hs : StmtPrintable (.hash r a b)) :
    parseLineWords (printStmt (.hash r a b)) = some (.hash r a b) := by
    obtain ⟨hr, ha, hb⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hr,
      parseOperand_printOperand ha, parseOperand_printOperand hb, ite_true, ite_false] <;> rfl

theorem parse_printStmt_mac {r : Operand} {key : Operand} {data : Operand} {purpose : Nat} (hs : StmtPrintable (.mac r key data purpose)) :
    parseLineWords (printStmt (.mac r key data purpose)) = some (.mac r key data purpose) := by
    obtain ⟨hr, hkey, hdata⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hr,
      parseOperand_printOperand hkey, parseOperand_printOperand hdata, natWord_numWord,
      ite_true, ite_false] <;> rfl

theorem parse_printStmt_flushTiming  (hs : StmtPrintable (.flushTiming)) :
    parseLineWords (printStmt (.flushTiming)) = some (.flushTiming) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, ite_true, ite_false] <;> rfl

theorem parse_printStmt_preempt {r : Operand} (hs : StmtPrintable (.preempt r)) :
    parseLineWords (printStmt (.preempt r)) = some (.preempt r) := by
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hs,
      ite_true, ite_false] <;> rfl

theorem parse_printStmt_allocP {k st pages : Operand} {label purpose : Nat}
    (hs : StmtPrintable (.allocP k st pages label purpose)) :
    parseLineWords (printStmt (.allocP k st pages label purpose)) = some (.allocP k st pages label purpose) := by
    obtain ⟨hk, hst, hpages⟩ := hs
    simp only [printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, parseOperand_printOperand hk,
      parseOperand_printOperand hst, parseOperand_printOperand hpages, natWord_numWord,
      ite_true, ite_false] <;> rfl

/-- Printing and re-parsing preserve every printable form. -/
theorem parse_printStmt {s : Stmt} (hs : StmtPrintable s) :
    parseLineWords (printStmt s) = some s := by
  cases s with
  | const r n => exact parse_printStmt_const hs
  | arith o r a b => exact parse_printStmt_arith hs
  | jump t => exact parse_printStmt_jump hs
  | branch r t => exact parse_printStmt_branch hs
  | alloc k size label kind purpose exec => exact parse_printStmt_alloc hs
  | allocS k st size label kind purpose exec => exact parse_printStmt_allocS hs
  | free k => exact parse_printStmt_free hs
  | load r k off order ty width => exact parse_printStmt_load hs
  | store k off v order ty width auth => exact parse_printStmt_store hs
  | swap r k off v order ty width => exact parse_printStmt_swap hs
  | fence order => exact parse_printStmt_fence hs
  | send qid payload label channel released auth => exact parse_printStmt_send hs
  | ask qid => exact parse_printStmt_ask hs
  | take m qid => exact parse_printStmt_take hs
  | grant k dst auth => exact parse_printStmt_grant hs
  | pick k i => exact parse_printStmt_pick hs
  | quarantine k => exact parse_printStmt_quarantine hs
  | revoke k => exact parse_printStmt_revoke hs
  | erase k => exact parse_printStmt_erase hs
  | persist k => exact parse_printStmt_persist hs
  | protect k => exact parse_printStmt_protect hs
  | spawn st c d => exact parse_printStmt_spawn hs
  | join c => exact parse_printStmt_join hs
  | stop => exact parse_printStmt_stop hs
  | switchDomain d => exact parse_printStmt_switchDomain hs
  | clock r => exact parse_printStmt_clock hs
  | crypto key nonce purpose algo => exact parse_printStmt_crypto hs
  | wrap key dest => exact parse_printStmt_wrap hs
  | lock l rank => exact parse_printStmt_lock hs
  | unlock l => exact parse_printStmt_unlock hs
  | ctEq r a b => exact parse_printStmt_ctEq hs
  | mark p => exact parse_printStmt_mark hs
  | require p => exact parse_printStmt_require hs
  | assert r => exact parse_printStmt_assert hs
  | msgPayload r m => exact parse_printStmt_msgPayload hs
  | msgPresent r m => exact parse_printStmt_msgPresent hs
  | share k dst => exact parse_printStmt_share hs
  | hash r a b => exact parse_printStmt_hash hs
  | mac r key data purpose => exact parse_printStmt_mac hs
  | flushTiming => exact parse_printStmt_flushTiming hs
  | preempt r => exact parse_printStmt_preempt hs
  | allocP k st pages label purpose => exact parse_printStmt_allocP hs

/-- The parse relation at the canonical words of a printable form. -/
theorem parseStmt_printStmt {s : Stmt} (hs : StmtPrintable s) :
    ParseStmt (printStmt s) s :=
  parse_printStmt hs


end Gabbro.Core.Ref
