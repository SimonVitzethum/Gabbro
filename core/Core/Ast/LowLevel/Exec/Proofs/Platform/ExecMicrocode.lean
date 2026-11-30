module

public import Core.Ast.LowLevel.Exec.Proofs.Platform.ExecCommon

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

private theorem mcWordCpu : (lowWord 'c' "pu").value = keyword "cpu" := by rfl
private theorem mcWordUpdate : (lowWord 'u' "pdate").value = keyword "update" := by rfl
private theorem mcWordMicrocode : (lowWord 'm' "icrocode").value = keyword "microcode" := by rfl
private theorem mcWordElse : (lowWord 'e' "lse").value = keyword "else" := by rfl

private theorem microcodePrints (tree : ExecTree .cpuUpdateMicrocode) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | cpuUpdateMicrocode blob failure =>
      simp only [ExecTree.production, ExecTree.printPieces, List.map_cons, List.map_nil,
        mcWordCpu, mcWordUpdate, mcWordMicrocode, mcWordElse, execIdentVal, execCommaVal,
        execSemiVal, execDotVal]

private theorem microcodeEindeutig : ExecEindeutigAussage .cpuUpdateMicrocode := by
  intro first second tokens hfirst hsecond
  cases first with
  | cpuUpdateMicrocode blob failure =>
      cases second with
      | cpuUpdateMicrocode blob' failure' =>
          simp only [ExecTree.production] at hfirst hsecond
          have hb : blob = blob' := by
            have h1 : tokens[4]? = some (Token.word blob.val) := by rw [hfirst]; rfl
            have h2 : tokens[4]? = some (Token.word blob'.val) := by rw [hsecond]; rfl
            have hw := h1.symm.trans h2
            simp only [Option.some.injEq] at hw
            exact Subtype.ext (by simpa only [Token.word.injEq] using hw)
          have hf : failure = failure' := by
            have h1 : execSecondLast tokens = some (Token.word failure.val) := by
              rw [hfirst]
              exact execMicrocodeFailureTokens blob failure
            have h2 : execSecondLast tokens = some (Token.word failure'.val) := by
              rw [hsecond]
              exact execMicrocodeFailureTokens blob' failure'
            have hw := h1.symm.trans h2
            simp only [Option.some.injEq] at hw
            exact Subtype.ext (by simpa only [Token.word.injEq] using hw)
          subst blob'
          subst failure'
          rfl

private theorem microcodeParse : ExecParseAussage .cpuUpdateMicrocode := execParseAll .cpuUpdateMicrocode
private theorem microcodeInversion : ExecInversionAussage .cpuUpdateMicrocode := by
  intro tree tokens prod
  obtain ⟨pieces, lex, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨pieces, lex, ?_⟩
  rw [align]
  have hprint := microcodePrints tree
  cases tree
  simp only [ExecTree.production] at prod hprint
  exact hprint.trans prod.symm
private theorem microcodeDruck : ExecDruckAussage .cpuUpdateMicrocode :=
  execDruckAll .cpuUpdateMicrocode microcodePrints

private theorem microcodeMeaning : MicrocodeMeaningAussage := by
  intro blob failure s c frame h
  simp only [ExecInstruction.evaluate] at h
  by_cases hcond : (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted
  · rw [if_pos hcond] at h
    cases hrow : microcodeRowOf (s.lokal c) blob with
    | none =>
        rw [hrow] at h
        cases h
        refine ⟨hcond.1, hcond.2, ?_⟩
        simp only [hrow]
        trivial
    | some row =>
        rw [hrow] at h
        cases h
        refine ⟨hcond.1, hcond.2, ?_⟩
        simp only [hrow]
        trivial
  · rw [if_neg hcond] at h
    cases h

theorem coreArrival : CoreArrivalAussage := by
  intro regions core
  simp only [execBoot, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  trivial

private def mcStateName' : Identifier := keywordName 's' [] (by decide) (by intro c h; cases h)
private def mcCodeName : Identifier := keywordName 'f' [] (by decide) (by intro c h; cases h)
private def mcFailureName : Identifier := keywordName 'g' [] (by decide) (by intro c h; cases h)
private def mcBlobName : Identifier := keywordName 'x' [] (by decide) (by intro c h; cases h)

private def mcScope : ExecScope :=
  ⟨[mcStateName'], [], [], [(mcCodeName, mcStateName'), (mcFailureName, mcStateName')],
    [], [mcBlobName], []⟩

private def mcDecl : ExecStateDecl := ⟨64, .kernel, .off, []⟩

private def mcState (rows : List MicrocodeRow) : ExecState :=
  let k : Katalog := Plattform.x86_64.katalog
  let start : AussenStart :=
    ⟨0, (fun i => if i = 0 then some 0 else none), [], (fun _ => none), AussenSicht.leer⟩
  let s0 : ExecState := (I.startzustand (execProgram k []) start).2
  let base : ExecFrame := { (s0.lokal entryContext) with
    states := [mcDecl]
    current := some 0
    werte := Function.update (fun _ => none) 0 (some 1)
    microcodeRows := rows }
  { s0 with lokal := Function.update s0.lokal entryContext base }

private theorem mcElab : elaborateExec mcScope (ExecTree.cpuUpdateMicrocode mcBlobName mcFailureName) =
    some (ExecInstruction.updateMicrocode 0 1) := by rfl

private theorem microcodeJoint : MicrocodeJointAussage := by
  let row : MicrocodeRow := ⟨1, Plattform.x86_64.katalog.plattform.ziel⟩
  constructor
  · let tree : ExecTree .cpuUpdateMicrocode := .cpuUpdateMicrocode mcBlobName mcFailureName
    let op : ExecInstruction := .updateMicrocode 0 1
    let s := mcState [row]
    let next : ExecFrame := { (s.lokal entryContext) with
      activeRevision := some 1
      result := some (.microcodeUpdated 1) }
    have heval : op.evaluate s entryContext = some next := by
      simp only [op, ExecInstruction.evaluate, microcodeRowOf, s, mcState,
        Function.update_self, next, row, I.startzustand, execProgram, Zustand.start,
        execBoot, entryContext, Option.isSome_some, Option.getD_some, not_false_eq_true, and_true, true_and,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, List.find?_cons, List.find?_nil,
      beq_iff_eq, decide_eq_true_eq, execOneBeqOne]
    refine ⟨mcScope, tree, op, s, entryContext, next, mcElab, heval, 1, ?_, rfl⟩
    rfl
  · let tree : ExecTree .cpuUpdateMicrocode := .cpuUpdateMicrocode mcBlobName mcFailureName
    let op : ExecInstruction := .updateMicrocode 0 1
    let s := mcState []
    let next : ExecFrame := { (s.lokal entryContext) with
      result := some (.microcodeElse 1) }
    have heval : op.evaluate s entryContext = some next := by
      simp only [op, ExecInstruction.evaluate, microcodeRowOf, s, mcState,
        Function.update_self, next, row, I.startzustand, execProgram, Zustand.start,
        execBoot, entryContext, Option.isSome_some, Option.getD_some, not_false_eq_true, and_true, true_and,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, List.find?_cons, List.find?_nil,
      beq_iff_eq, decide_eq_true_eq, execOneBeqOne]
    refine ⟨mcScope, tree, op, s, entryContext, next, mcElab, heval, ?_⟩
    rfl

theorem cpuUpdateMicrocode_aussage : CpuUpdateMicrocodeAussage := by
  refine ⟨?_, microcodeMeaning, microcodeHardware, microcodeJoint⟩
  unfold execObligationsKern
  exact ⟨microcodeParse, microcodeInversion, microcodeEindeutig, microcodeDruck,
    execElaboriert .cpuUpdateMicrocode, execRealisiert .cpuUpdateMicrocode,
    execAnnahme .cpuUpdateMicrocode, execIdeal .cpuUpdateMicrocode,
    execEinheit .cpuUpdateMicrocode, execImpl .cpuUpdateMicrocode,
    execFortschritt .cpuUpdateMicrocode, execErhaltung .cpuUpdateMicrocode,
    execSicher .cpuUpdateMicrocode, execRegelAntwortSicher .cpuUpdateMicrocode,
    execAussen .cpuUpdateMicrocode, execKosten .cpuUpdateMicrocode,
    execSchranken, execEtiketten, execFluss⟩

end Gabbro.Core.Ast.LowLevel
