module

public import Core.Ast.LowLevel.Exec.Proofs.ExecAttestJoint

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

theorem measureJoint : MeasureJointAussage := by
  let k : Katalog := Plattform.x86_64.katalog
  let decl : ExecStateDecl := ⟨64, .kernel, .off, []⟩
  let row := attRow
  let op : ExecInstruction := .measure 0 1
  let pre := attMeasurePrefix decl row
  obtain ⟨env, hw, start, hzul⟩ := attSetup
  let E : ExecUnit := execProgram k (pre ++ [op])
  obtain ⟨s, hreach, hsstatus, hspc, hlog, hrow, hnonce, hw0, hw1, hcurrent, hhalted⟩ :=
    attPrefixReachable k decl pre op row env start attDeclWellFormed rfl
  let next : ExecFrame := { (s.lokal entryContext) with
    attestation := { (s.lokal entryContext).attestation with
      measurements := (s.lokal entryContext).attestation.measurements.extend ⟨1, 1⟩ }
    result := some (.measured ⟨1, 1⟩) }
  have hcond : (s.lokal entryContext).current.isSome ∧ ¬ (s.lokal entryContext).halted :=
    ⟨hcurrent, hhalted⟩
  have heval : op.evaluate s entryContext = some next := by
    change (if (s.lokal entryContext).current.isSome ∧ ¬ (s.lokal entryContext).halted then
      (s.lokal entryContext).measureFrame 0 1 else none) = some next
    rw [if_pos hcond]
    simp only [ExecFrame.measureFrame, hw0, hw1, next]
  have hhead : E.system.kopf s entryContext = some op := by
    change execHead (pre ++ [op]) s entryContext = some (.measure 0 1 : ExecInstruction)
    apply attHeadLast
    · exact hsstatus
    · rw [hspc]
      simp only [pre, attMeasurePrefix, List.length_cons, List.length_nil]
    · rw [heval]
      rfl
  have haccepted : Annahme.Akzeptiert E := by
    change Annahme.Akzeptiert (execProgram k (pre ++ [op]))
    exact execProgramAkzeptiert k (by simpa only [k] using Plattform.katalog_wohlgeformt .x86_64) (pre ++ [op])
  refine ⟨k, attScope, attMeasureTree, op, env, start, attMeasureTree.print, pre, s, next, ?_⟩
  dsimp only
  refine ⟨?_, hw, hzul, haccepted, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreach, hhead, heval, ?_, ?_⟩
  · exact ⟨decl, row, rfl, rfl⟩
  · exact List.nodup_nil
  · exact List.nodup_nil
  · exact List.nodup_nil
  · exact List.nodup_nil
  · exact ⟨attMeasureTree, (attMeasureDruck attMeasureTree).2, ⟨op, attMeasureElab, rfl⟩⟩
  · exact (attMeasureDruck attMeasureTree).2
  · exact attMeasureElab
  · exact ⟨op, hhead, ⟨next, heval, rfl, rfl⟩⟩
  · exact ⟨op, hhead, ⟨next, heval, rfl, rfl⟩⟩

private theorem attJointWitness (row : AttestationRow) (wf : attestationRowWellFormedStatement row) :
    ExecErfuellbarNach .attest fun «prefix» op =>
      ∃ decl, «prefix» = attMeasurePrefix decl row ∧ op = .attest 2 3 4 := by
  let k : Katalog := Plattform.x86_64.katalog
  let decl : ExecStateDecl := ⟨64, .kernel, .off, []⟩
  let op : ExecInstruction := .attest 2 3 4
  let pre := attMeasurePrefix decl row
  obtain ⟨env, hw, start, hzul⟩ := attSetup
  let E : ExecUnit := execProgram k (pre ++ [op])
  obtain ⟨s, hreach, hsstatus, hspc, hlog, hrow, hnonce, hw0, hw1, hcurrent, hhalted⟩ :=
    attPrefixReachable k decl pre op row env start attDeclWellFormed rfl
  have hcond : (s.lokal entryContext).current.isSome ∧ ¬ (s.lokal entryContext).halted :=
    ⟨hcurrent, hhalted⟩
  let quote : Quote := ⟨row.keyClass, [⟨1, 1⟩, ⟨1, 1⟩], 1⟩
  let next : ExecFrame := { (s.lokal entryContext) with
    werte := Function.update (s.lokal entryContext).werte 3 (some 1)
    attestation := { (s.lokal entryContext).attestation with quote := some quote }
    result := some (.attested quote) }
  have hnot : ¬ ¬ attestationRowWellFormedStatement row := by
    intro bad
    exact bad wf
  have heval : op.evaluate s entryContext = some next := by
    change (if (s.lokal entryContext).current.isSome ∧ ¬ (s.lokal entryContext).halted then
      (s.lokal entryContext).attestFrame 2 3 4 else none) = some next
    rw [if_pos hcond]
    simp only [ExecFrame.attestFrame, hnonce, hrow, next, hnot]
  have hhead : E.system.kopf s entryContext = some op := by
    change execHead (pre ++ [op]) s entryContext = some (.attest 2 3 4 : ExecInstruction)
    apply attHeadLast
    · exact hsstatus
    · rw [hspc]
      simp only [pre, attMeasurePrefix, List.length_cons, List.length_nil]
    · rw [heval]
      rfl
  have haccepted : Annahme.Akzeptiert E := by
    change Annahme.Akzeptiert (execProgram k (pre ++ [op]))
    exact execProgramAkzeptiert k (by simpa only [k] using Plattform.katalog_wohlgeformt .x86_64) (pre ++ [op])
  refine ⟨k, attScope, attTestTree, op, env, start, attTestTree.print, pre, s, next, ?_⟩
  dsimp only
  refine ⟨?_, hw, hzul, haccepted, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreach, hhead, heval, ?_, ?_⟩
  · exact ⟨decl, row, rfl, rfl⟩
  · exact List.nodup_nil
  · exact List.nodup_nil
  · exact List.nodup_nil
  · exact List.nodup_nil
  · exact ⟨attTestTree, (attTestDruck attTestTree).2, ⟨op, attTestElab, rfl⟩⟩
  · exact (attTestDruck attTestTree).2
  · exact attTestElab
  · exact ⟨op, hhead, ⟨next, heval, rfl, rfl⟩⟩
  · exact ⟨op, hhead, ⟨next, heval, rfl, rfl⟩⟩

private theorem attElseWitness (row : AttestationRow)
    (bad : ¬ attestationRowWellFormedStatement row) :
    ExecErfuellbarNach .attest fun «prefix» op =>
      ∃ decl, «prefix» = attMeasurePrefix decl row ∧ op = .attest 2 3 4 := by
  let k : Katalog := Plattform.x86_64.katalog
  let decl : ExecStateDecl := ⟨64, .kernel, .off, []⟩
  let op : ExecInstruction := .attest 2 3 4
  let pre := attMeasurePrefix decl row
  obtain ⟨env, hw, start, hzul⟩ := attSetup
  let E : ExecUnit := execProgram k (pre ++ [op])
  obtain ⟨s, hreach, hsstatus, hspc, hlog, hrow, hnonce, hw0, hw1, hcurrent, hhalted⟩ :=
    attPrefixReachable k decl pre op row env start attDeclWellFormed rfl
  have hcond : (s.lokal entryContext).current.isSome ∧ ¬ (s.lokal entryContext).halted :=
    ⟨hcurrent, hhalted⟩
  let next : ExecFrame := { (s.lokal entryContext) with result := some (.attestFailed 4) }
  have heval : op.evaluate s entryContext = some next := by
    change (if (s.lokal entryContext).current.isSome ∧ ¬ (s.lokal entryContext).halted then
      (s.lokal entryContext).attestFrame 2 3 4 else none) = some next
    rw [if_pos hcond]
    simp only [ExecFrame.attestFrame, hnonce, hrow, next, bad]
  have hhead : E.system.kopf s entryContext = some op := by
    change execHead (pre ++ [op]) s entryContext = some (.attest 2 3 4 : ExecInstruction)
    apply attHeadLast
    · exact hsstatus
    · rw [hspc]
      simp only [pre, attMeasurePrefix, List.length_cons, List.length_nil]
    · rw [heval]
      rfl
  have haccepted : Annahme.Akzeptiert E := by
    change Annahme.Akzeptiert (execProgram k (pre ++ [op]))
    exact execProgramAkzeptiert k (by simpa only [k] using Plattform.katalog_wohlgeformt .x86_64) (pre ++ [op])
  refine ⟨k, attScope, attTestTree, op, env, start, attTestTree.print, pre, s, next, ?_⟩
  dsimp only
  refine ⟨?_, hw, hzul, haccepted, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreach, hhead, heval, ?_, ?_⟩
  · exact ⟨decl, row, rfl, rfl⟩
  · exact List.nodup_nil
  · exact List.nodup_nil
  · exact List.nodup_nil
  · exact List.nodup_nil
  · exact ⟨attTestTree, (attTestDruck attTestTree).2, ⟨op, attTestElab, rfl⟩⟩
  · exact (attTestDruck attTestTree).2
  · exact attTestElab
  · exact ⟨op, hhead, ⟨next, heval, rfl, rfl⟩⟩
  · exact ⟨op, hhead, ⟨next, heval, rfl, rfl⟩⟩

theorem attestJoint : AttestJointAussage := by
  intro prefix op hprefix
  rcases hprefix with ⟨decl, row, hpre, wf, hop⟩
  exact (attJointWitness row wf) prefix op ⟨decl, hpre, hop⟩

theorem attestElseJoint : AttestElseJointAussage := by
  intro prefix op hprefix
  rcases hprefix with ⟨decl, row, hpre, bad, hop⟩
  exact (attElseWitness row bad) prefix op ⟨decl, hpre, hop⟩

theorem measureAttestJoint : MeasureAttestJointAussage :=
  ⟨attestJoint, attestElseJoint⟩

theorem measure_aussage : MeasureAussage := by
  refine ⟨?_, measure_meaning, measureJoint⟩
  unfold execObligationsKern
  exact ⟨attParse, attMeasureInversion, attMeasureEindeutig, attMeasureDruck,
    execElaboriert .measure, execRealisiert .measure, execAnnahme .measure, execIdeal .measure,
    execEinheit .measure, execImpl .measure, execFortschritt .measure, execErhaltung .measure,
    execRegelSicher .measure, execRegelAntwortSicher .measure, execAussen .measure,
    execKosten .measure, execSchranken, execEtiketten, execFluss⟩

theorem attest_aussage : AttestAussage := by
  refine ⟨?_, attest_reflects_measurements, attest_else, attestJoint, measureAttestJoint⟩
  unfold execObligationsKern
  exact ⟨attParse, attTestInversion, attTestEindeutig, attTestDruck,
    execElaboriert .attest, execRealisiert .attest, execAnnahme .attest, execIdeal .attest,
    execEinheit .attest, execImpl .attest, execFortschritt .attest, execErhaltung .attest,
    execRegelSicher .attest, execRegelAntwortSicher .attest, execAussen .attest,
    execKosten .attest, execSchranken, execEtiketten, execFluss⟩

end Gabbro.Core.Ast.LowLevel
