module

public import Core.Ast.Program.Comparison.WrittenTypeReads

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text

-- Mirror Expr.printReads with the range suffix discriminator.
theorem WrittenType.printReads (tree : WrittenType) (valid : tree.valid scope)
    (closed : ∀ more, rest ≠ keyword "in" :: more) :
    TypeReads scope (tree.printPieces.map PrintedToken.value ++ rest) tree rest := by
  have signed_printReads : ∀ (number : Int) (tail : List Token),
      SignedReads ((signedPieces number).map PrintedToken.value ++ tail) number tail := by
    intro number tail
    unfold signedPieces
    by_cases hneg : number < 0
    · simp only [if_pos hneg, List.map_cons, List.map_nil]
      rw [Arith.print_value]
      let n := number.natAbs
      change SignedReads (minus :: .natural n :: tail) number tail
      have hnum : number = -(n : Int) := by
        have hnat : (n : Int) = -number := by dsimp [n]; exact Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)
        omega
      rw [hnum]; exact SignedReads.negative (n := n) (rest := tail)
    · simp only [if_neg hneg, List.map_cons, List.map_nil]
      let n := number.natAbs
      change SignedReads (.natural n :: tail) number tail
      have hnum : number = (n : Int) := by dsimp [n]; exact Int.eq_natAbs_of_nonneg (by omega)
      rw [hnum]; exact SignedReads.positive (n := n) (rest := tail)
  have hpInt : ∀ (s : Bool) (w : Nat), (intTypeName s w).print.value = Token.word (intSpelling s w) := by
    intro s w; rfl
  have hpIn : printIn.value = keyword "in" := by rfl
  have hpRange : printClosedRange.value = closedRange := by rfl
  have hpOpen : printOpen.value = openParen := rfl
  have hpClose : printClose.value = closeParen := rfl
  have hpOpenBracket : printOpenBracket.value = openBracket := rfl
  have hpCloseBracket : printCloseBracket.value = closeBracket := rfl
  have hpSemicolon : printSemicolon.value = semicolon := rfl
  have hpComma : printComma.value = comma := rfl
  have hpNat (value : Nat) : (printInteger value).value = .natural value := rfl
  have hpColon : printColon.value = colon := rfl
  have hpArrow : printArrow.value = arrow := rfl
  have hpOpenBrace : printOpenBrace.value = openBrace := rfl
  have hpCloseBrace : printCloseBrace.value = closeBrace := rfl
  have hpWrapping : printWrapping.value = keyword "wrapping" := by rfl
  have hpEmbeds : printEmbeds.value = keyword "embeds" := by rfl
  have hpScale : printScale.value = keyword "scale" := by rfl
  have hpRaw : printRaw.value = keyword "raw" := by rfl
  have hpEntry : printEntry.value = keyword "entry" := by rfl
  have hpFnWord : printFn.value = keyword "fn" := by rfl
  have hpReturns : printReturns.value = keyword "returns" := by rfl
  have hpNothing : printNothing.value = keyword "nothing" := by rfl
  have hpDyn : printDyn.value = keyword "dyn" := by rfl
  have hpEffects : printDynEffects.value = keyword "effects" := by rfl
  have hpNone : printNone.value = keyword "none" := by rfl
  have hpIs : printIs.value = keyword "is" := by rfl
  refine WrittenType.rec
    (motive_1 := fun tree => tree.valid scope →
      ∀ rest, (∀ more, rest ≠ keyword "in" :: more) →
        TypeReads scope (tree.printPieces.map PrintedToken.value ++ rest) tree rest)
    (motive_2 := fun trees => trees.valid scope → ∀ rest,
      TypeItemsTail scope (trees.printTail.map PrintedToken.value ++ closeParen :: rest) trees rest)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ tree valid rest closed
  · intro _ rest _
    have hp : printBoolType.value = keyword "bool" := by rfl
    simpa only [WrittenType.printPieces, hp, List.map_cons, List.map_nil, List.singleton_append] using
      (TypeReads.bool (rest := rest))
  · intro signed width interval valid rest closed
    cases interval with
    | none =>
        simpa only [WrittenType.printPieces, hpInt, List.map_cons, List.map_nil, List.singleton_append] using
          (TypeReads.integer (signed := signed) (width := width) valid closed)
    | some bounds =>
        have loRead := signed_printReads bounds.1 (closedRange :: (signedPieces bounds.2).map PrintedToken.value ++ rest)
        have hiRead := signed_printReads bounds.2 rest
        simpa only [WrittenType.printPieces, hpInt, hpIn, hpRange, List.map_append, List.map_cons, List.map_nil,
          List.singleton_append, List.append_assoc, List.cons_append, List.nil_append] using
          (TypeReads.interval (signed := signed) (width := width) valid loRead hiRead)

  · intro element count elementPrint valid rest _
    have boundRead : ExprReads [] 0 (.natural count :: closeBracket :: rest)
        (Expr.lit count) (closeBracket :: rest) :=
      .atom .lit (.stop noOperatorAtCloseBracket)
    have elementRead := elementPrint valid (semicolon :: .natural count :: closeBracket :: rest)
      (by intro more impossible; cases impossible)
    simpa only [WrittenType.printPieces, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, hpOpenBracket, hpCloseBracket, hpSemicolon, hpNat] using
      (TypeReads.array count (Expr.lit count) elementRead boundRead)
  · intro first second tail firstPrint secondPrint tailPrint valid rest _
    have tailRead := tailPrint valid.2.2 rest
    let afterSecond := tail.printTail.map PrintedToken.value ++ (closeParen :: rest)
    let secondInput := second.printPieces.map PrintedToken.value ++ afterSecond
    have secondRead := secondPrint valid.2.1 afterSecond
      (by
        intro more h
        cases tail <;> simp only [afterSecond, WrittenTypes.printTail, List.map_nil,
          List.nil_append, List.map_cons, List.cons_append, hpComma] at h <;> cases h)
    have firstRead := firstPrint valid.1 (comma :: secondInput)
      (by intro more impossible; cases impossible)
    simpa only [WrittenType.printPieces, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, hpOpen, hpClose, hpComma, afterSecond, secondInput] using
      (TypeReads.tuple firstRead secondRead tailRead)
  · intro capacity _ rest _
    exact .text
  · intro carrier count valid rest _
    exact .index carrier valid
  · intro carrier count valid rest _
    exact .indexOption carrier valid
  · intro space _ rest _
    simpa only [WrittenType.printPieces, LowLevel.AddressSpace.printTokens, LowLevel.AddressSpace.tokens,
      List.cons_append, List.nil_append] using
      (TypeReads.address (rest := rest) space)
  · intro _ rest _
    exact .ownedRegion
  · intro space recht referent referentPrint valid rest closed
    have hpPtr : printPtr.value = keyword "ptr" := by rfl
    have hpLt : Compare.lt.print.value = .punctuation ['<'] := by rfl
    have hpGt : Compare.gt.print.value = .punctuation ['>'] := by rfl
    have hpSpace : space.print.value = keyword space.name := by cases space <;> rfl
    have hpRecht : recht.print.value = recht.token := recht.printTokens
    have referentRead := referentPrint valid rest closed
    simpa only [WrittenType.printPieces, hpPtr, hpLt, hpSpace, hpComma, hpRecht, hpGt,
      List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] using
      (TypeReads.ptr (space := space) (recht := recht) valid referentRead)
  · intro secret base basePrint valid rest _
    have read := basePrint valid (closeParen :: rest) (by intro more same; cases same)
    simpa only [WrittenType.printPieces, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, hpOpen, hpClose,
      (show printTypeAttribute.value = .punctuation ['@'] from rfl)] using
      (TypeReads.classified secret read)
  · intro inner innerPrint valid rest closed
    have innerRead := innerPrint (by simpa only [WrittenType.valid] using valid) rest closed
    simpa only [WrittenType.printPieces, hpWrapping, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] using
      (TypeReads.wrap valid innerRead)
  · intro base field hi lo scale basePrint fieldPrint valid rest _
    have validUnfold : base.valid scope ∧ field.valid scope ∧ lo ≤ hi := by
      simpa only [WrittenType.valid] using valid
    have baseValid : base.valid scope := validUnfold.1
    have fieldValid : field.valid scope := validUnfold.2.1
    have baseRead := basePrint baseValid (comma :: field.printPieces.map PrintedToken.value ++
      (openBracket :: .natural hi :: colon :: .natural lo :: closeBracket ::
        keyword "scale" :: .natural scale :: rest))
      (by intro more h; cases h)
    have fieldRead := fieldPrint fieldValid
      (openBracket :: .natural hi :: colon :: .natural lo :: closeBracket ::
        keyword "scale" :: .natural scale :: rest)
      (by intro more h; cases h)
    simpa only [WrittenType.printPieces, hpEmbeds, hpComma, hpOpenBracket, hpNat, hpColon,
      hpCloseBracket, hpScale, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] using
      (TypeReads.embed valid baseRead fieldRead)
  · intro spelling denotation denotationPrint valid rest closed
    have hpSpell : (PrintedToken.textLiteral spelling).value = .string spelling := rfl
    have denotationRead := denotationPrint (by simpa only [WrittenType.valid] using valid) rest closed
    simpa only [WrittenType.printPieces, hpRaw, hpOpenBrace, hpSpell, hpCloseBrace, hpIs,
      List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] using
      (TypeReads.raw valid denotationRead)
  · intro params _ rest _
    have hpSpell : (PrintedToken.textLiteral params).value = .string params := rfl
    simpa only [WrittenType.printPieces, hpEntry, hpFnWord, hpSpell, hpReturns, hpNothing,
      hpOpen, hpClose, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] using
      (TypeReads.entryVoid)
  · intro params result resultPrint valid rest closed
    have hpSpell : (PrintedToken.textLiteral params).value = .string params := rfl
    have resultRead := resultPrint (by simpa only [WrittenType.valid] using valid) rest closed
    simpa only [WrittenType.printPieces, hpEntry, hpFnWord, hpSpell, hpOpen, hpClose, hpArrow,
      List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] using
      (TypeReads.entryResult valid resultRead)
  · intro spec effects closedTy closedPrint valid rest closed
    have hpSpell : (PrintedToken.textLiteral spec).value = .string spec := rfl
    have closedRead := closedPrint (by simpa only [WrittenType.valid] using valid) rest closed
    cases effects with
    | none =>
      simpa only [WrittenType.printPieces, hpDyn, hpSpell, hpEffects, hpNone, hpIs,
        List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] using
        (TypeReads.dynPlain valid closedRead)
    | some eff =>
      have hpEff : (PrintedToken.textLiteral eff).value = .string eff := rfl
      simpa only [WrittenType.printPieces, hpDyn, hpSpell, hpEffects, hpOpenBrace, hpEff,
        hpCloseBrace, hpIs, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] using
        (TypeReads.dynEffects valid closedRead)
  · intro _ rest
    exact .close
  · intro head tail headPrint tailPrint valid rest
    have tailRead := tailPrint valid.2 rest
    have headRead := headPrint valid.1
      (tail.printTail.map PrintedToken.value ++ closeParen :: rest)
      (by cases tail <;> intro more h <;> cases h)
    simpa only [WrittenTypes.printTail, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, hpComma] using (TypeItemsTail.comma headRead tailRead)

end Gabbro.Core.Ast
