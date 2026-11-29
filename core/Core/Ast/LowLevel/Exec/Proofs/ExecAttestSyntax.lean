module

public import Core.Ast.LowLevel.Exec.Proofs.ExecCpuShared

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

private theorem attMeasureKeyword : (lowWord 'm' "easure").value = keyword "measure" := by rfl
private theorem attIntoKeyword : (lowWord 'i' "nto").value = keyword "into" := by rfl
private theorem attTestKeyword : (lowWord 'a' "ttest").value = keyword "attest" := by rfl
private theorem attElseKeyword : (lowWord 'e' "lse").value = keyword "else" := by rfl
private theorem attSemicolon : printSemicolon.value = semicolon := by rfl
private theorem attIdent (i : Identifier) : i.print.value = Token.word i.val := by rfl

private theorem attMeasurePrintValues (region reg : Identifier) :
    (ExecTree.measure region reg).printPieces.map PrintedToken.value =
      [keyword "measure", .word region.val, keyword "into", .word reg.val, semicolon] := by
  simp only [ExecTree.printPieces, List.map_cons, List.map_nil,
    attMeasureKeyword, attIdent, attIntoKeyword, attSemicolon]

private theorem attTestPrintValues (nonce dest failure : Identifier) :
    (ExecTree.attest nonce dest failure).printPieces.map PrintedToken.value =
      [keyword "attest", .word nonce.val, keyword "into", .word dest.val,
        keyword "else", .word failure.val, semicolon] := by
  simp only [ExecTree.printPieces, List.map_cons, List.map_nil,
    attTestKeyword, attIdent, attIntoKeyword, attElseKeyword, attSemicolon]

private theorem attMeasurePrints (tree : ExecTree .measure) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | measure region reg =>
      rw [attMeasurePrintValues]
      rfl

private theorem attTestPrints (tree : ExecTree .attest) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | attest nonce dest failure =>
      rw [attTestPrintValues]
      rfl

private theorem attDerivesSymbols {form : ExecForm} (ts : List LocatedToken) :
    DerivesSymbols (tokenGrammar (fun tokens (t : ExecTree form) => t.production tokens))
      (ts.map Symbol.terminal) ts := by
  induction ts with
  | nil => exact DerivesSymbols.nil
  | cons t ts ih => exact DerivesSymbols.terminal ih

private theorem attParseOfPrint (tree : ExecTree form)
    (prints : tree.production (tree.printPieces.map PrintedToken.value)) :
    ExecParse tree.print tree := by
  obtain ⟨pieces, lexical, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨True.intro, pieces, lexical, ?_⟩
  refine Derives.production ⟨semanticTokens pieces, rfl, ?_⟩
    (attDerivesSymbols (semanticTokens pieces))
  change tree.production (canonicalTokens pieces)
  rw [align]
  exact prints

private theorem attParse {form : ExecForm} : ExecParseAussage form := by
  intro text tree
  constructor
  · intro parsed
    rcases parsed with ⟨root, pieces, lex, derives⟩
    refine ⟨pieces, lex, ?_⟩
    cases derives with
    | production production children =>
        obtain ⟨expected, rfl, reads⟩ := production
        simpa only [canonicalTokens, children.terminalTokens] using reads
  · rintro ⟨pieces, lex, prod⟩
    refine ⟨True.intro, pieces, lex, ?_⟩
    refine Derives.production ⟨semanticTokens pieces, rfl, ?_⟩
      (attDerivesSymbols (semanticTokens pieces))
    simpa only [canonicalTokens] using prod

private theorem attMeasureInversion : ExecInversionAussage .measure := by
  intro tree tokens prod
  obtain ⟨pieces, lex, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨pieces, lex, ?_⟩
  cases tree with
  | measure region reg =>
      simp only [ExecTree.production] at prod
      rw [attMeasurePrintValues] at align
      exact align.trans prod.symm

private theorem attTestInversion : ExecInversionAussage .attest := by
  intro tree tokens prod
  obtain ⟨pieces, lex, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨pieces, lex, ?_⟩
  cases tree with
  | attest nonce dest failure =>
      simp only [ExecTree.production] at prod
      rw [attTestPrintValues] at align
      exact align.trans prod.symm

private theorem attMeasureEindeutig : ExecEindeutigAussage .measure := by
  intro first second tokens hfirst hsecond
  cases first with
  | measure region reg =>
      cases second with
      | measure region' reg' =>
          simp only [ExecTree.production] at hfirst hsecond
          have h := hfirst.symm.trans hsecond
          injection h with _ h1
          injection h1 with hr h2
          injection h2 with _ h3
          injection h3 with rg _
          have hreg : region = region' := Subtype.ext (by injection hr)
          have hreg' : reg = reg' := Subtype.ext (by injection rg)
          subst region'
          subst reg'
          rfl

private theorem attTestEindeutig : ExecEindeutigAussage .attest := by
  intro first second tokens hfirst hsecond
  cases first with
  | attest nonce dest failure =>
      cases second with
      | attest nonce' dest' failure' =>
          simp only [ExecTree.production] at hfirst hsecond
          have h := hfirst.symm.trans hsecond
          injection h with _ h1
          injection h1 with hn h2
          injection h2 with _ h3
          injection h3 with hd h4
          injection h4 with _ h5
          injection h5 with hf _
          have hn' : nonce = nonce' := Subtype.ext (by injection hn)
          have hd' : dest = dest' := Subtype.ext (by injection hd)
          have hf' : failure = failure' := Subtype.ext (by injection hf)
          subst nonce'
          subst dest'
          subst failure'
          rfl

private theorem attMeasureDruck : ExecDruckAussage .measure := by
  intro tree
  exact ⟨attMeasurePrints tree, attParseOfPrint tree (attMeasurePrints tree)⟩

private theorem attTestDruck : ExecDruckAussage .attest := by
  intro tree
  exact ⟨attTestPrints tree, attParseOfPrint tree (attTestPrints tree)⟩

theorem measure_meaning : MeasureMeaningAussage := by
  intro digestSlot regSlot s c frame heval
  change (if (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted then
    (s.lokal c).measureFrame digestSlot regSlot else none) = some frame at heval
  split at heval
  · cases hwd : (s.lokal c).werte digestSlot with
    | none =>
        simp only [ExecFrame.measureFrame, hwd] at heval
        cases heval
    | some digest =>
        cases hrg : (s.lokal c).werte regSlot with
        | none =>
            simp only [ExecFrame.measureFrame, hwd, hrg] at heval
            cases heval
        | some register =>
            simp only [ExecFrame.measureFrame, hwd, hrg] at heval
            have hframe := Option.some.inj heval
            subst frame
            exact ⟨digest, register, rfl, rfl, rfl, rfl, rfl⟩
  · cases heval

theorem attest_reflects_measurements : AttestReflectsAussage := by
  intro nonceSlot destSlot failure s c frame heval quote hquote
  change (if (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted then
    (s.lokal c).attestFrame nonceSlot destSlot failure else none) = some frame at heval
  split at heval
  · cases hn : (s.lokal c).werte nonceSlot with
    | none =>
        simp only [ExecFrame.attestFrame, hn] at heval
        have hframe := Option.some.inj heval
        subst frame
        cases Option.some.inj hquote
    | some nonce =>
        cases hr : (s.lokal c).attestation.row with
        | none =>
            simp only [ExecFrame.attestFrame, hn, hr] at heval
            have hframe := Option.some.inj heval
            subst frame
            cases Option.some.inj hquote
        | some row =>
            by_cases hwf : attestationRowWellFormedStatement row
            · have hnot : ¬ ¬ attestationRowWellFormedStatement row := by
                intro bad
                exact bad hwf
              simp only [ExecFrame.attestFrame, hn, hr, if_neg hnot] at heval
              have hframe := Option.some.inj heval
              subst frame
              cases Option.some.inj hquote
              refine ⟨nonce, row, rfl, rfl, hwf, rfl, rfl, rfl, rfl, ?_⟩
              simp only [Function.update_self]
            · simp only [ExecFrame.attestFrame, hn, hr, if_pos hwf] at heval
              have hframe := Option.some.inj heval
              subst frame
              cases Option.some.inj hquote
  · cases heval

theorem attest_else : AttestElseAussage := by
  intro nonceSlot destSlot failure s c frame heval hfailed
  change (if (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted then
    (s.lokal c).attestFrame nonceSlot destSlot failure else none) = some frame at heval
  split at heval
  · cases hn : (s.lokal c).werte nonceSlot with
    | none =>
        simp only [ExecFrame.attestFrame, hn] at heval
        have hframe := Option.some.inj heval
        subst frame
        exact ⟨rfl, rfl⟩
    | some nonce =>
        cases hr : (s.lokal c).attestation.row with
        | none =>
            simp only [ExecFrame.attestFrame, hn, hr] at heval
            have hframe := Option.some.inj heval
            subst frame
            exact ⟨rfl, rfl⟩
        | some row =>
            by_cases hwf : attestationRowWellFormedStatement row
            · have hnot : ¬ ¬ attestationRowWellFormedStatement row := by
                intro bad
                exact bad hwf
              simp only [ExecFrame.attestFrame, hn, hr, if_neg hnot] at heval
              have hframe := Option.some.inj heval
              subst frame
              simp only [Option.some.injEq] at hfailed
              cases hfailed
            · simp only [ExecFrame.attestFrame, hn, hr, if_pos hwf] at heval
              have hframe := Option.some.inj heval
              subst frame
              exact ⟨rfl, rfl⟩
  · cases heval

end Gabbro.Core.Ast.LowLevel
