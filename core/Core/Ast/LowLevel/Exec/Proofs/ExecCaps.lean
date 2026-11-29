module

public import Core.Ast.LowLevel.Exec.Proofs.ExecCpuShared

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

private theorem capsLetVal : letName.print.value = letKeyword := by rfl
private theorem capsCpuVal : (lowWord 'c' "pu").value = keyword "cpu" := by rfl
private theorem capsCapsVal : (lowWord 'c' "aps").value = keyword "caps" := by rfl
private theorem capsHasVal : (lowWord 'h' "as").value = keyword "has" := by rfl
private theorem capsAssignVal : printAssignment.value = assignment := by rfl
private theorem capsDotVal : printDot.value = dot := by rfl
private theorem capsOpenVal : printOpen.value = openParen := by rfl
private theorem capsCloseVal : printClose.value = closeParen := by rfl
private theorem capsSemicolonVal : printSemicolon.value = semicolon := by rfl
private theorem capsIdentVal (i : Identifier) : i.print.value = Token.word i.val := by rfl

private theorem capsPrints (tree : ExecTree .cpuCaps) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | cpuCaps dest feature =>
    cases feature with
    | none =>
      simp only [ExecTree.production, ExecTree.printPieces, Option.isNone_none,
        Option.map_none, Option.getD_none, List.map_cons, List.map_append, List.map_nil,
        capsLetVal, capsIdentVal, capsAssignVal, capsCpuVal, capsDotVal, capsCapsVal,
        capsSemicolonVal, true_and]
    | some f =>
      simp only [ExecTree.production, Option.isNone_some, false_and,
        ExecTree.printPieces, Option.map_some, List.map_cons, List.map_append, List.map_nil,
        capsLetVal, capsIdentVal, capsAssignVal, capsCpuVal, capsDotVal, capsCapsVal,
        capsHasVal, capsOpenVal, capsCloseVal, capsSemicolonVal, exists_eq_left']

private theorem capsDerivesSymbols {form : ExecForm} (ts : List LocatedToken) :
    DerivesSymbols (tokenGrammar (fun tokens (t : ExecTree form) => t.production tokens))
      (ts.map Symbol.terminal) ts := by
  induction ts with
  | nil => exact DerivesSymbols.nil
  | cons t ts ih => exact DerivesSymbols.terminal ih

private theorem capsParseOfPrint (tree : ExecTree form)
    (prints : tree.production (tree.printPieces.map PrintedToken.value)) :
    ExecParse tree.print tree := by
  obtain ⟨pieces, lexical, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨True.intro, pieces, lexical, ?_⟩
  refine Derives.production ⟨semanticTokens pieces, rfl, ?_⟩
    (capsDerivesSymbols (semanticTokens pieces))
  change tree.production (canonicalTokens pieces)
  rw [align]
  exact prints

private theorem capsParse : ExecParseAussage .cpuCaps := by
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
      (capsDerivesSymbols (semanticTokens pieces))
    simpa only [canonicalTokens] using prod

private theorem capsInversion : ExecInversionAussage .cpuCaps := by
  intro tree tokens prod
  obtain ⟨pieces, lex, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨pieces, lex, ?_⟩
  cases tree with
  | cpuCaps dest feature =>
    cases feature with
    | none =>
      simp only [ExecTree.production, Option.isNone_none] at prod
      rw [align]
      simp only [ExecTree.printPieces, Option.map_none, Option.getD_none] at align
      exact align.symm.trans prod.symm
    | some f =>
      simp only [ExecTree.production, Option.isNone_some, false_and] at prod
      obtain ⟨_, rfl, htok⟩ := prod
      rw [← htok]
      simp only [ExecTree.printPieces, Option.map_some]

private theorem capsEindeutig : ExecEindeutigAussage .cpuCaps := by
  intro first second tokens hfirst hsecond
  cases first with
  | cpuCaps d1 f1 =>
    cases second with
    | cpuCaps d2 f2 =>
      cases f1 with
      | none =>
        cases f2 with
        | none =>
          simp only [ExecTree.production, Option.isNone_none] at hfirst hsecond
          have ht : ([letKeyword, Token.word d1.val, assignment, keyword "cpu", dot,
              keyword "caps", semicolon] : List Token) =
              [letKeyword, Token.word d2.val, assignment, keyword "cpu", dot,
                keyword "caps", semicolon] := hfirst.trans hsecond.symm
          injection ht with _ htail
          injection htail with hw _
          have hdval : d1.val = d2.val := by injection hw
          have hd : d1 = d2 := Subtype.ext hdval
          subst d2
          rfl
        | some f2 =>
          simp only [ExecTree.production, Option.isNone_none, Option.isNone_some,
            false_and] at hfirst hsecond
          cases hsecond
      | some f1 =>
        cases f2 with
        | none =>
          simp only [ExecTree.production, Option.isNone_some, false_and] at hfirst hsecond
          cases hfirst
        | some f2 =>
          simp only [ExecTree.production, Option.isNone_some, false_and] at hfirst hsecond
          obtain ⟨_, rfl, ht1⟩ := hfirst
          obtain ⟨_, rfl, ht2⟩ := hsecond
          have ht : ([letKeyword, Token.word d1.val, assignment, keyword "cpu", dot,
              keyword "caps", dot, keyword "has", openParen, Token.word f1.val, closeParen,
              semicolon] : List Token) =
              [letKeyword, Token.word d2.val, assignment, keyword "cpu", dot,
                keyword "caps", dot, keyword "has", openParen, Token.word f2.val, closeParen,
                semicolon] := ht1.trans ht2.symm
          injection ht with _ htail
          injection htail with hw htail
          injection htail with _ htail
          injection htail with _ htail
          injection htail with _ htail
          injection htail with _ htail
          injection htail with _ htail
          injection htail with _ htail
          injection htail with hf _
          have hdval : d1.val = d2.val := by injection hw
          have hfval : f1.val = f2.val := by injection hf
          have hd : d1 = d2 := Subtype.ext hdval
          have hfe : f1 = f2 := Subtype.ext hfval
          subst d2
          subst f2
          rfl

private theorem capsDruck : ExecDruckAussage .cpuCaps := by
  intro tree
  constructor
  · exact capsPrints tree
  · exact capsParseOfPrint tree (capsPrints tree)

private theorem capsMeaning : CapsMeaningAussage := by
  intro dest feature s c frame heval
  change (if (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted then
    some { (s.lokal c) with
      werte := Function.update (s.lokal c).werte dest (some (capsWert (s.lokal c) dest feature))
      result := some (.capsRead dest feature) } else none) = some frame at heval
  split at heval
  · rename_i hcond
    cases heval
    constructor
    · exact hcond.1
    constructor
    · exact hcond.2
    refine ⟨capsWert (s.lokal c) dest feature, ?_, ?_, ?_, rfl⟩
    · simp only [Function.update_self]
    · cases feature <;> simp only [capsWert]
    · intro f hf
      subst f
      simp only [capsWert]
      constructor
      · omega
      · intro k
        have hz : k.plattform.ziel.features = [] := by
          cases k.plattform <;> rfl
        have ho : k.plattform.ziel.verfuegbarkeit 0 = .offen :=
          zielVerfuegbarkeit_leer _ _ hz
        rw [zielFeatureErlaubt_offen _ _ _ ho]
        omega
  · cases heval

end Gabbro.Core.Ast.LowLevel
