module

public import Core.Ast.LowLevel.Exec.Proofs.Platform.ExecCommon

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

private theorem ssWordSuspend : (lowWord 's' "uspend").value = keyword "suspend" := by rfl
private theorem ssWordSystem : (lowWord 's' "ystem").value = keyword "system" := by rfl
private theorem ssWordResume : (lowWord 'r' "esume").value = keyword "resume" := by rfl
private theorem ssWordAt : (lowWord 'a' "t").value = keyword "at" := by rfl
private theorem ssWordElse : (lowWord 'e' "lse").value = keyword "else" := by rfl
private theorem ssWordCore : (lowWord 'c' "ore").value = keyword "core" := by rfl
private theorem ssWordArrival : (lowWord 'a' "rrival").value = keyword "arrival" := by rfl

private theorem suspendSystemPrints (tree : ExecTree .suspendSystem) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | suspendSystem resume arguments failure =>
      simp only [ExecTree.production, ExecTree.printPieces, List.map_append, List.map_cons,
        List.map_nil, ssWordSuspend, ssWordSystem, ssWordResume, ssWordAt, ssWordElse,
        execIdentVal, execOpenVal, execCloseVal, execCommaVal, execSemiVal, execPrintArgs]

private theorem suspendCorePrints (tree : ExecTree .suspendCore) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | suspendCore resume =>
      simp only [ExecTree.production, ExecTree.printPieces, List.map_cons, List.map_nil,
        ssWordSuspend, ssWordCore, ssWordResume, ssWordAt, execIdentVal, execSemiVal]

private theorem resumeArrivalPrints (tree : ExecTree .resumeArrival) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | resumeArrival state =>
      simp only [ExecTree.production, ExecTree.printPieces, List.map_cons, List.map_nil,
        ssWordResume, ssWordArrival, execIdentVal, execSemiVal]

private theorem suspendSystemEindeutig : ExecEindeutigAussage .suspendSystem := by
  intro first second tokens hfirst hsecond
  cases first with
  | suspendSystem resume arguments failure =>
      cases second with
      | suspendSystem resume' arguments' failure' =>
          simp only [ExecTree.production] at hfirst hsecond
          have hres : resume = resume' := by
            have h1 : tokens[4]? = some (Token.word resume.val) := by rw [hfirst]; rfl
            have h2 : tokens[4]? = some (Token.word resume'.val) := by rw [hsecond]; rfl
            have hw := h1.symm.trans h2
            simp only [Option.some.injEq] at hw
            exact Subtype.ext (by simpa only [Token.word.injEq] using hw)
          have hfailure : failure = failure' := by
            have h1 : execSecondLast tokens = some (Token.word failure.val) := by
              rw [hfirst]
              exact execSuspendFailureTokens resume failure arguments
            have h2 : execSecondLast tokens = some (Token.word failure'.val) := by
              rw [hsecond]
              exact execSuspendFailureTokens resume' failure' arguments'
            have hw := h1.symm.trans h2
            simp only [Option.some.injEq] at hw
            exact Subtype.ext (by simpa only [Token.word.injEq] using hw)
          have hargs : arguments = arguments' := by
            have hs1 : (tokens.drop 6).takeWhile (fun t => t != closeParen) =
                (arguments.map (fun a => Token.word a.val)).intersperse comma := by
              rw [hfirst]
              change ((arguments.map (fun a => Token.word a.val)).intersperse comma ++
                closeParen :: [keyword "else", Token.word failure.val, semicolon]).takeWhile
                  (fun t => t != closeParen) =
                (arguments.map (fun a => Token.word a.val)).intersperse comma
              exact execArgsTakeWhile arguments [keyword "else", Token.word failure.val, semicolon]
            have hs2 : (tokens.drop 6).takeWhile (fun t => t != closeParen) =
                (arguments'.map (fun a => Token.word a.val)).intersperse comma := by
              rw [hsecond]
              change ((arguments'.map (fun a => Token.word a.val)).intersperse comma ++
                closeParen :: [keyword "else", Token.word failure'.val, semicolon]).takeWhile
                  (fun t => t != closeParen) =
                (arguments'.map (fun a => Token.word a.val)).intersperse comma
              exact execArgsTakeWhile arguments' [keyword "else", Token.word failure'.val, semicolon]
            exact execIdentListOfTokens (hs1.symm.trans hs2)
          subst resume'
          subst arguments'
          subst failure'
          rfl

private theorem suspendCoreEindeutig : ExecEindeutigAussage .suspendCore := by
  intro first second tokens hfirst hsecond
  cases first with
  | suspendCore resume =>
      cases second with
      | suspendCore resume' =>
          simp only [ExecTree.production] at hfirst hsecond
          have h1 : tokens[4]? = some (Token.word resume.val) := by rw [hfirst]; rfl
          have h2 : tokens[4]? = some (Token.word resume'.val) := by rw [hsecond]; rfl
          have hw := h1.symm.trans h2
          simp only [Option.some.injEq] at hw
          have hres : resume = resume' := Subtype.ext (by simpa only [Token.word.injEq] using hw)
          subst resume'
          rfl

private theorem resumeArrivalEindeutig : ExecEindeutigAussage .resumeArrival := by
  intro first second tokens hfirst hsecond
  cases first with
  | resumeArrival state =>
      cases second with
      | resumeArrival state' =>
          simp only [ExecTree.production] at hfirst hsecond
          have h1 : tokens[2]? = some (Token.word state.val) := by rw [hfirst]; rfl
          have h2 : tokens[2]? = some (Token.word state'.val) := by rw [hsecond]; rfl
          have hw := h1.symm.trans h2
          simp only [Option.some.injEq] at hw
          have hst : state = state' := Subtype.ext (by simpa only [Token.word.injEq] using hw)
          subst state'
          rfl

private theorem suspendSystemParse : ExecParseAussage .suspendSystem := execParseAll .suspendSystem
private theorem suspendCoreParse : ExecParseAussage .suspendCore := execParseAll .suspendCore
private theorem resumeArrivalParse : ExecParseAussage .resumeArrival := execParseAll .resumeArrival

private theorem suspendSystemInversion : ExecInversionAussage .suspendSystem := by
  intro tree tokens prod
  obtain ⟨pieces, lex, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨pieces, lex, ?_⟩
  rw [align]
  have hprint := suspendSystemPrints tree
  cases tree
  simp only [ExecTree.production] at prod hprint
  exact hprint.trans prod.symm

private theorem suspendCoreInversion : ExecInversionAussage .suspendCore := by
  intro tree tokens prod
  obtain ⟨pieces, lex, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨pieces, lex, ?_⟩
  rw [align]
  have hprint := suspendCorePrints tree
  cases tree
  simp only [ExecTree.production] at prod hprint
  exact hprint.trans prod.symm

private theorem resumeArrivalInversion : ExecInversionAussage .resumeArrival := by
  intro tree tokens prod
  obtain ⟨pieces, lex, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨pieces, lex, ?_⟩
  rw [align]
  have hprint := resumeArrivalPrints tree
  cases tree
  simp only [ExecTree.production] at prod hprint
  exact hprint.trans prod.symm

private theorem suspendSystemDruck : ExecDruckAussage .suspendSystem :=
  execDruckAll .suspendSystem suspendSystemPrints
private theorem suspendCoreDruck : ExecDruckAussage .suspendCore :=
  execDruckAll .suspendCore suspendCorePrints
private theorem resumeArrivalDruck : ExecDruckAussage .resumeArrival :=
  execDruckAll .resumeArrival resumeArrivalPrints

private theorem suspendSystemMeaning : SuspendSystemMeaningAussage := by
  intro resume arguments failure s c frame h
  simp only [ExecInstruction.evaluate] at h
  split at h
  · rename_i hcond
    split at h
    · rename_i hans
      cases h
      refine ⟨hcond.1, hcond.2.1, hcond.2.2, ?_, ?_, rfl, ?_⟩
      · intro hf
        rw [hans] at hf
        cases hf
      · intro _ht
        exact ⟨rfl, rfl, rfl⟩
      · intro a ha
        rfl
    · rename_i hans
      cases h
      refine ⟨hcond.1, hcond.2.1, hcond.2.2, ?_, ?_, rfl, ?_⟩
      · intro _hf
        have hs : (s.lokal c).suspended = false := by
          cases hb : (s.lokal c).suspended
          · rfl
          · exfalso
            exact hcond.2.2 hb
        exact ⟨rfl, hs, rfl⟩
      · intro ht
        have hf' : (s.lokal c).serviceAntwort = false := by
          cases hb : (s.lokal c).serviceAntwort
          · rfl
          · exfalso
            exact hans hb
        rw [hf'] at ht
        cases ht
      · intro a ha
        rfl
  · cases h

private theorem suspendCoreMeaning : SuspendCoreMeaningAussage := by
  intro resume s c frame h
  simp only [ExecInstruction.evaluate] at h
  split at h
  · rename_i hcond
    cases h
    exact ⟨hcond.1, hcond.2.1, hcond.2.2, rfl, rfl, rfl⟩
  · cases h

private theorem resumeMeaning : ResumeMeaningAussage := by
  intro state s c frame h
  simp only [ExecInstruction.evaluate] at h
  split at h
  · rename_i hstate
    cases h
    refine ⟨hstate, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [ExecFrame.resumeFrame, ExecFrame.verwerfen]
    · simp only [ExecFrame.resumeFrame, ExecFrame.verwerfen]
    · simp only [ExecFrame.resumeFrame, ExecFrame.verwerfen]
    · simp only [ExecFrame.resumeFrame, ExecFrame.verwerfen]
    · intro i
      rfl
  · cases h

private theorem resumeWiederanlauf : ResumeWiederanlaufAussage := by
  intro s arrival core t
  refine ⟨execResumeFrame s arrival core t, ?_, ?_, ?_, rfl⟩
  · simp only [execResumeState, Zustand.wiederanlauf, Zustand.start, execWiederanlauf,
      ↓reduceIte, Bool.true_eq_false]
  · simp only [execResumeState, Zustand.wiederanlauf, Zustand.start, execWiederanlauf,
      ↓reduceIte, Bool.true_eq_false]
  · simp only [execResumeState, Zustand.wiederanlauf, Zustand.start, execWiederanlauf,
      ↓reduceIte, Bool.true_eq_false]

private def susStateName : Identifier := keywordName 's' [] (by decide) (by intro c h; cases h)
private def susResumeName : Identifier := keywordName 'f' [] (by decide) (by intro c h; cases h)
private def susFailureName : Identifier := keywordName 'g' [] (by decide) (by intro c h; cases h)
private def susValue0 : Identifier := keywordName 'x' [] (by decide) (by intro c h; cases h)
private def susValue1 : Identifier := keywordName 'y' [] (by decide) (by intro c h; cases h)

private def susScope : ExecScope :=
  ⟨[susStateName], [], [], [(susResumeName, susStateName), (susFailureName, susStateName)],
    [], [susValue0, susValue1], []⟩

private def susDecl : ExecStateDecl := ⟨64, .kernel, .off, []⟩

private def susState (answer : Bool) : ExecState :=
  let k : Katalog := Plattform.x86_64.katalog
  let start : AussenStart :=
    ⟨0, (fun i => if i = 0 then some 0 else none), [], (fun _ => none), AussenSicht.leer⟩
  let s0 : ExecState := (I.startzustand (execProgram k []) start).2
  let base : ExecFrame := { (s0.lokal entryContext) with
    states := [susDecl]
    current := some 0
    serviceAntwort := answer }
  { s0 with lokal := Function.update s0.lokal entryContext base }

private theorem susElabSS : elaborateExec susScope (ExecTree.suspendSystem susResumeName [susValue1] susFailureName) =
    some (ExecInstruction.suspendSystem 0 [1] 1) := by rfl
private theorem susElabSC : elaborateExec susScope (ExecTree.suspendCore susResumeName) =
    some (ExecInstruction.suspendCore 0) := by rfl
private theorem susElabRA : elaborateExec susScope (ExecTree.resumeArrival susStateName) =
    some (ExecInstruction.resumeArrival 0) := by rfl

private theorem suspendSystemJoint : SuspendSystemJointAussage := by
  constructor
  · let tree : ExecTree .suspendSystem := .suspendSystem susResumeName [susValue1] susFailureName
    let op : ExecInstruction := .suspendSystem 0 [1] 1
    let s := susState true
    let next : ExecFrame := { (s.lokal entryContext) with
      result := some (.systemSuspended 0 1)
      suspended := true }
    have heval : op.evaluate s entryContext = some next := by
      simp only [op, ExecInstruction.evaluate, s, susState, Function.update_self, next,
      I.startzustand, execProgram, Zustand.start, execBoot, entryContext,
      Option.isSome_some, Option.getD_some, not_false_eq_true, and_true, true_and,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, List.find?_cons, List.find?_nil,
      beq_iff_eq, decide_eq_true_eq, execOneBeqOne, List.length_cons, List.length_nil, Nat.zero_lt_succ]
    refine ⟨susScope, tree, op, s, entryContext, next, susElabSS, heval, ?_, rfl⟩
    rfl
  · let tree : ExecTree .suspendSystem := .suspendSystem susResumeName [susValue1] susFailureName
    let op : ExecInstruction := .suspendSystem 0 [1] 1
    let s := susState false
    let next : ExecFrame := { (s.lokal entryContext) with
      result := some (.systemSuspendElse 1)
      suspended := false }
    have heval : op.evaluate s entryContext = some next := by
      simp only [op, ExecInstruction.evaluate, s, susState, Function.update_self, next,
      I.startzustand, execProgram, Zustand.start, execBoot, entryContext,
      Option.isSome_some, Option.getD_some, not_false_eq_true, and_true, true_and,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, List.find?_cons, List.find?_nil,
      beq_iff_eq, decide_eq_true_eq, execOneBeqOne, List.length_cons, List.length_nil, Nat.zero_lt_succ]
    refine ⟨susScope, tree, op, s, entryContext, next, susElabSS, heval, ?_, rfl⟩
    rfl

private theorem suspendCoreJoint : SuspendCoreJointAussage := by
  let tree : ExecTree .suspendCore := .suspendCore susResumeName
  let op : ExecInstruction := .suspendCore 0
  let s := susState true
  let next : ExecFrame := { (s.lokal entryContext) with
    result := some (.coreSuspended 0)
    suspended := true }
  have heval : op.evaluate s entryContext = some next := by
    simp only [op, ExecInstruction.evaluate, s, susState, Function.update_self, next,
      I.startzustand, execProgram, Zustand.start, execBoot, entryContext,
      Option.isSome_some, Option.getD_some, not_false_eq_true, and_true, true_and,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, List.find?_cons, List.find?_nil,
      beq_iff_eq, decide_eq_true_eq, execOneBeqOne, List.length_cons, List.length_nil, Nat.zero_lt_succ]
  refine ⟨susScope, tree, op, s, entryContext, next, susElabSC, heval, ?_, rfl⟩
  rfl

private theorem resumeJoint : ResumeJointAussage := by
  let tree : ExecTree .resumeArrival := .resumeArrival susStateName
  let op : ExecInstruction := .resumeArrival 0
  let s := susState true
  let next : ExecFrame := (s.lokal entryContext).resumeFrame 0
  have heval : op.evaluate s entryContext = some next := by
    simp only [op, ExecInstruction.evaluate, s, susState, Function.update_self, next,
      I.startzustand, execProgram, Zustand.start, execBoot, entryContext,
      Option.isSome_some, Option.getD_some, not_false_eq_true, and_true, true_and,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, List.find?_cons, List.find?_nil,
      beq_iff_eq, decide_eq_true_eq, execOneBeqOne, List.length_cons, List.length_nil, Nat.zero_lt_succ]
  refine ⟨susScope, tree, op, s, entryContext, next, susElabRA, heval, 0, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl

theorem suspendSystem_aussage : SuspendSystemAussage := by
  refine ⟨?_, suspendSystemMeaning, suspendSystemJoint⟩
  unfold execObligationsKern
  exact ⟨suspendSystemParse, suspendSystemInversion, suspendSystemEindeutig,
    suspendSystemDruck, execElaboriert .suspendSystem, execRealisiert .suspendSystem,
    execAnnahme .suspendSystem, execIdeal .suspendSystem, execEinheit .suspendSystem,
    execImpl .suspendSystem, execFortschritt .suspendSystem, execErhaltung .suspendSystem,
    execSicher .suspendSystem, execRegelAntwortSicher .suspendSystem, execAussen .suspendSystem,
    execKosten .suspendSystem, execSchranken, execEtiketten, execFluss⟩

theorem suspendCore_aussage : SuspendCoreAussage := by
  refine ⟨?_, suspendCoreMeaning, suspendCoreJoint⟩
  unfold execObligationsKern
  exact ⟨suspendCoreParse, suspendCoreInversion, suspendCoreEindeutig,
    suspendCoreDruck, execElaboriert .suspendCore, execRealisiert .suspendCore,
    execAnnahme .suspendCore, execIdeal .suspendCore, execEinheit .suspendCore,
    execImpl .suspendCore, execFortschritt .suspendCore, execErhaltung .suspendCore,
    execSicher .suspendCore, execRegelAntwortSicher .suspendCore, execAussen .suspendCore,
    execKosten .suspendCore, execSchranken, execEtiketten, execFluss⟩

theorem resumeArrival_aussage : ResumeArrivalAussage := by
  refine ⟨?_, resumeMeaning, resumeWiederanlauf, resumeJoint⟩
  unfold execObligationsKern
  exact ⟨resumeArrivalParse, resumeArrivalInversion, resumeArrivalEindeutig,
    resumeArrivalDruck, execElaboriert .resumeArrival, execRealisiert .resumeArrival,
    execAnnahme .resumeArrival, execIdeal .resumeArrival, execEinheit .resumeArrival,
    execImpl .resumeArrival, execFortschritt .resumeArrival, execErhaltung .resumeArrival,
    execSicher .resumeArrival, execRegelAntwortSicher .resumeArrival, execAussen .resumeArrival,
    execKosten .resumeArrival, execSchranken, execEtiketten, execFluss⟩

end Gabbro.Core.Ast.LowLevel
