module

public import Core.Ast.LowLevel.Exec.Proofs.Platform.ExecCommon
public import Core.Ast.LowLevel.Exec.Proofs.Platform.ExecMicrocode

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

private theorem scWordStart : (lowWord 's' "tart").value = keyword "start" := by rfl
private theorem scWordCore : (lowWord 'c' "ore").value = keyword "core" := by rfl
private theorem scWordAt : (lowWord 'a' "t").value = keyword "at" := by rfl
private theorem scWordStack : (lowWord 's' "tack").value = keyword "stack" := by rfl
private theorem scWordElse : (lowWord 'e' "lse").value = keyword "else" := by rfl

private theorem startCorePrints (tree : ExecTree .startCore) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | startCore core target arguments stack failure =>
      simp only [ExecTree.production, ExecTree.printPieces, List.map_append, List.map_cons,
        List.map_nil, scWordStart, scWordCore, scWordAt, scWordStack, scWordElse,
        execIdentVal, execOpenVal, execCloseVal, execCommaVal, execSemiVal, execPrintArgs]

private theorem startCoreEindeutig : ExecEindeutigAussage .startCore := by
  intro first second tokens hfirst hsecond
  cases first with
  | startCore core target arguments stack failure =>
      cases second with
      | startCore core' target' arguments' stack' failure' =>
          simp only [ExecTree.production] at hfirst hsecond
          have hcore : core = core' := by
            have h1 : tokens[2]? = some (Token.word core.val) := by rw [hfirst]; rfl
            have h2 : tokens[2]? = some (Token.word core'.val) := by rw [hsecond]; rfl
            have hw := h1.symm.trans h2
            simp only [Option.some.injEq] at hw
            exact Subtype.ext (by simpa only [Token.word.injEq] using hw)
          have htarget : target = target' := by
            have h1 : tokens[4]? = some (Token.word target.val) := by rw [hfirst]; rfl
            have h2 : tokens[4]? = some (Token.word target'.val) := by rw [hsecond]; rfl
            have hw := h1.symm.trans h2
            simp only [Option.some.injEq] at hw
            exact Subtype.ext (by simpa only [Token.word.injEq] using hw)
          have hstack : stack = stack' := by
            have h1 : execFourthLast tokens = some (Token.word stack.val) := by
              rw [hfirst]
              exact execStartCoreStackTokens core target stack failure arguments
            have h2 : execFourthLast tokens = some (Token.word stack'.val) := by
              rw [hsecond]
              exact execStartCoreStackTokens core' target' stack' failure' arguments'
            have hw := h1.symm.trans h2
            simp only [Option.some.injEq] at hw
            exact Subtype.ext (by simpa only [Token.word.injEq] using hw)
          have hfailure : failure = failure' := by
            have h1 : execSecondLast tokens = some (Token.word failure.val) := by
              rw [hfirst]
              exact execStartCoreFailureTokens core target stack failure arguments
            have h2 : execSecondLast tokens = some (Token.word failure'.val) := by
              rw [hsecond]
              exact execStartCoreFailureTokens core' target' stack' failure' arguments'
            have hw := h1.symm.trans h2
            simp only [Option.some.injEq] at hw
            exact Subtype.ext (by simpa only [Token.word.injEq] using hw)
          have hargs : arguments = arguments' := by
            have hs1 : (tokens.drop 6).takeWhile (fun t => t != closeParen) =
                (arguments.map (fun a => Token.word a.val)).intersperse comma := by
              rw [hfirst]
              change ((arguments.map (fun a => Token.word a.val)).intersperse comma ++
                closeParen :: [keyword "stack", Token.word stack.val, keyword "else",
                  Token.word failure.val, semicolon]).takeWhile (fun t => t != closeParen) =
                (arguments.map (fun a => Token.word a.val)).intersperse comma
              exact execArgsTakeWhile arguments [keyword "stack", Token.word stack.val,
                keyword "else", Token.word failure.val, semicolon]
            have hs2 : (tokens.drop 6).takeWhile (fun t => t != closeParen) =
                (arguments'.map (fun a => Token.word a.val)).intersperse comma := by
              rw [hsecond]
              change ((arguments'.map (fun a => Token.word a.val)).intersperse comma ++
                closeParen :: [keyword "stack", Token.word stack'.val, keyword "else",
                  Token.word failure'.val, semicolon]).takeWhile (fun t => t != closeParen) =
                (arguments'.map (fun a => Token.word a.val)).intersperse comma
              exact execArgsTakeWhile arguments' [keyword "stack", Token.word stack'.val,
                keyword "else", Token.word failure'.val, semicolon]
            exact execIdentListOfTokens (hs1.symm.trans hs2)
          subst core'
          subst target'
          subst arguments'
          subst stack'
          subst failure'
          rfl

private theorem startCoreParse : ExecParseAussage .startCore := execParseAll .startCore
private theorem startCoreInversion : ExecInversionAussage .startCore := by
  intro tree tokens prod
  obtain ⟨pieces, lex, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨pieces, lex, ?_⟩
  rw [align]
  have hprint := startCorePrints tree
  cases tree
  simp only [ExecTree.production] at prod hprint
  exact hprint.trans prod.symm
private theorem startCoreDruck : ExecDruckAussage .startCore :=
  execDruckAll .startCore startCorePrints

private theorem startCoreMeaning : StartCoreMeaningAussage := by
  intro core target args stack failure s c frame h
  simp only [ExecInstruction.evaluate] at h
  split at h
  · rename_i hcond
    split at h
    · rename_i hans
      cases h
      refine ⟨hcond.1, hcond.2, ?_, ?_, rfl⟩
      · intro hf
        rw [hans] at hf
        cases hf
      · intro _ht
        exact ⟨rfl, rfl⟩
    · rename_i hans
      cases h
      refine ⟨hcond.1, hcond.2, ?_, ?_, rfl⟩
      · intro _hf
        exact ⟨rfl, rfl, rfl⟩
      · intro ht
        have hf' : (s.lokal c).serviceAntwort = false := by
          cases hb : (s.lokal c).serviceAntwort
          · rfl
          · exfalso
            exact hans hb
        rw [hf'] at ht
        cases ht
  · cases h

private def scStateName : Identifier := keywordName 's' [] (by decide) (by intro c h; cases h)
private def scTargetName : Identifier := keywordName 'f' [] (by decide) (by intro c h; cases h)
private def scFailureName : Identifier := keywordName 'g' [] (by decide) (by intro c h; cases h)
private def scCoreName : Identifier := keywordName 'k' [] (by decide) (by intro c h; cases h)
private def scValueName : Identifier := keywordName 'x' [] (by decide) (by intro c h; cases h)
private def scStackName : Identifier := keywordName 't' [] (by decide) (by intro c h; cases h)

private def scScope : ExecScope :=
  ⟨[scStateName], [], [scStackName], [(scTargetName, scStateName), (scFailureName, scStateName)],
    [], [scCoreName, scValueName], []⟩

private def scDecl : ExecStateDecl := ⟨64, .kernel, .off, []⟩

private def scState (answer : Bool) : ExecState :=
  let k : Katalog := Plattform.x86_64.katalog
  let start : AussenStart :=
    ⟨0, (fun i => if i = 0 then some 0 else none), [], (fun _ => none), AussenSicht.leer⟩
  let s0 : ExecState := (I.startzustand (execProgram k []) start).2
  let base : ExecFrame := { (s0.lokal entryContext) with
    states := [scDecl]
    current := some 0
    serviceAntwort := answer }
  { s0 with lokal := Function.update s0.lokal entryContext base }

private theorem scElab : elaborateExec scScope
    (ExecTree.startCore scCoreName scTargetName [scValueName] scStackName scFailureName) =
    some (ExecInstruction.startCore 0 0 [1] 0 1) := by rfl

private theorem startCoreJoint : StartCoreJointAussage := by
  constructor
  · let tree : ExecTree .startCore :=
      .startCore scCoreName scTargetName [scValueName] scStackName scFailureName
    let op : ExecInstruction := .startCore 0 0 [1] 0 1
    let s := scState true
    let next : ExecFrame := { (s.lokal entryContext) with
      result := some (.coreStarted 0 0) }
    have heval : op.evaluate s entryContext = some next := by
      simp only [op, ExecInstruction.evaluate, s, scState, Function.update_self, next,
        I.startzustand, execProgram, Zustand.start, execBoot, entryContext,
        Option.isSome_some, Option.getD_some, not_false_eq_true, and_true, true_and,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, List.find?_cons, List.find?_nil,
      beq_iff_eq, decide_eq_true_eq, execOneBeqOne]
    refine ⟨scScope, tree, op, s, entryContext, next, scElab, heval, ?_⟩
    rfl
  · let tree : ExecTree .startCore :=
      .startCore scCoreName scTargetName [scValueName] scStackName scFailureName
    let op : ExecInstruction := .startCore 0 0 [1] 0 1
    let s := scState false
    let next : ExecFrame := { (s.lokal entryContext) with
      result := some (.coreStartElse 1) }
    have heval : op.evaluate s entryContext = some next := by
      simp only [op, ExecInstruction.evaluate, s, scState, Function.update_self, next,
        I.startzustand, execProgram, Zustand.start, execBoot, entryContext,
        Option.isSome_some, Option.getD_some, not_false_eq_true, and_true, true_and,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, List.find?_cons, List.find?_nil,
      beq_iff_eq, decide_eq_true_eq, execOneBeqOne]
    refine ⟨scScope, tree, op, s, entryContext, next, scElab, heval, ?_⟩
    rfl

theorem startCore_aussage : StartCoreAussage := by
  refine ⟨?_, startCoreMeaning, coreArrival, startCoreJoint⟩
  unfold execObligationsKern
  exact ⟨startCoreParse, startCoreInversion, startCoreEindeutig, startCoreDruck,
    execElaboriert .startCore, execRealisiert .startCore, execAnnahme .startCore,
    execIdeal .startCore, execEinheit .startCore, execImpl .startCore,
    execFortschritt .startCore, execErhaltung .startCore, execSicher .startCore,
    execRegelAntwortSicher .startCore, execAussen .startCore, execKosten .startCore,
    execSchranken, execEtiketten, execFluss⟩

end Gabbro.Core.Ast.LowLevel
