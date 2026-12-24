module

public import Core.Trusted.Proofs.Decl.PrintTheorems

@[expose] public section

namespace Gabbro.Core.Ref

/-
  The round trip of `Decl/RoundTrip` for the forms that access memory and for the page allocation, whose last words are
  optional: the part of a word an access covers, the authority of a store, the mark of device memory.
-/

theorem parse_printStmt_load {r k off : Operand} {order : Order} {ty width : Nat} {part : Option (Operand × Nat)}
    (hs : StmtPrintable (.load r k off order ty width part)) :
    parseLineWords (printStmt (.load r k off order ty width part)) = some (.load r k off order ty width part) := by
  obtain ⟨hr, hk, hoff, hp⟩ := hs
  cases part with
  | none =>
    simp only [partSuffix, orderOfWord_wordOfOrder, parseOperand_printOperand hr, parseOperand_printOperand hk,
        parseOperand_printOperand hoff,
      printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true, ite_false] <;> rfl
  | some p =>
    simp only [partSuffix, orderOfWord_wordOfOrder, parseOperand_printOperand hr, parseOperand_printOperand hk,
        parseOperand_printOperand hoff, parseOperand_printOperand hp,
      printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true, ite_false] <;> rfl

theorem parse_printStmt_store {k off v : Operand} {order : Order} {ty width : Nat} {auth : Option Operand}
    {part : Option (Operand × Nat)}
    (hs : StmtPrintable (.store k off v order ty width auth part)) :
    parseLineWords (printStmt (.store k off v order ty width auth part)) = some (.store k off v order ty width auth
        part) := by
  obtain ⟨hk, hoff, hv, hauth, hp⟩ := hs
  cases part with
  | none =>
    cases auth with
    | none =>
      simp only [storeSuffix, optSuffix, orderOfWord_wordOfOrder, parseOperand_printOperand hk,
          parseOperand_printOperand hoff, parseOperand_printOperand hv,
        printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true, ite_false] <;> rfl
    | some op =>
      have hop : parseOptOperand (printOperand op) = some op := parseOptOperand_printOptOperand hauth
      simp only [storeSuffix, optSuffix, hop, orderOfWord_wordOfOrder, parseOperand_printOperand hk,
          parseOperand_printOperand hoff, parseOperand_printOperand hv,
        printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true, ite_false] <;> rfl
  | some p =>
    have hop : parseOptOperand (printOptOperand auth) = auth := parseOptOperand_printOptOperand hauth
    simp only [storeSuffix, hop, parseOperand_printOperand hp, orderOfWord_wordOfOrder, parseOperand_printOperand hk,
        parseOperand_printOperand hoff, parseOperand_printOperand hv,
      printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true, ite_false] <;> rfl

theorem parse_printStmt_swap {r k off v : Operand} {order : Order} {ty width : Nat} {part : Option (Operand × Nat)}
    (hs : StmtPrintable (.swap r k off v order ty width part)) :
    parseLineWords (printStmt (.swap r k off v order ty width part)) = some (.swap r k off v order ty width part) := by
  obtain ⟨hr, hk, hoff, hv, hp⟩ := hs
  cases part with
  | none =>
    simp only [partSuffix, orderOfWord_wordOfOrder, parseOperand_printOperand hr, parseOperand_printOperand hk,
        parseOperand_printOperand hoff, parseOperand_printOperand hv,
      printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true, ite_false] <;> rfl
  | some p =>
    simp only [partSuffix, parseOperand_printOperand hp, orderOfWord_wordOfOrder, parseOperand_printOperand hr,
        parseOperand_printOperand hk, parseOperand_printOperand hoff, parseOperand_printOperand hv,
      printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true, ite_false] <;> rfl

theorem parse_printStmt_allocP {k st pages : Operand} {label purpose : Nat} {device : Bool}
    (hs : StmtPrintable (.allocP k st pages label purpose device)) :
    parseLineWords (printStmt (.allocP k st pages label purpose device)) = some (.allocP k st pages label purpose
        device) := by
  obtain ⟨hk, hst, hpages⟩ := hs
  cases device with
  | false =>
    simp only [deviceSuffix, parseOperand_printOperand hk, parseOperand_printOperand hst, parseOperand_printOperand
        hpages,
      printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true, ite_false] <;> rfl
  | true =>
    simp only [deviceSuffix, guard, parseOperand_printOperand hk, parseOperand_printOperand hst,
        parseOperand_printOperand hpages,
      printStmt, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true,
      true_or, or_false, false_or, natWord_numWord, ite_true, ite_false] <;> rfl

end Gabbro.Core.Ref
