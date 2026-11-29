module

public import Core.Ast.LowLevel.Exec.Proofs.ExecAttestSyntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

def attR : Identifier := keywordName 'r' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def attG : Identifier := keywordName 'g' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def attN : Identifier := keywordName 'n' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def attD : Identifier := keywordName 'd' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
def attF : Identifier := keywordName 'f' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

def attScope : ExecScope := ⟨[], [], [], [], [], [attR, attG, attN, attD, attF], []⟩

def attMeasureTree : ExecTree .measure := .measure attR attG
def attTestTree : ExecTree .attest := .attest attN attD attF

def attRow : AttestationRow := ⟨⟨4, 64⟩, .hardwareBound⟩
def attBadRow : AttestationRow := ⟨⟨0, 64⟩, .hardwareBound⟩

theorem attRowWellFormed : attestationRowWellFormedStatement attRow := by
  dsimp only [attestationRowWellFormedStatement, QuoteKeyClass.exportable, attRow]
  exact ⟨by omega, by omega, rfl⟩

theorem attBadRowNotWellFormed : ¬ attestationRowWellFormedStatement attBadRow := by
  dsimp only [attestationRowWellFormedStatement, attBadRow]
  intro h
  exact Nat.not_lt_zero 0 h.1

theorem attMeasureElab : elaborateExec attScope attMeasureTree = some (.measure 0 1) := by
  change (do
    let digest ← attScope.slotWert attR
    let register ← attScope.slotWert attG
    pure (ExecInstruction.measure digest register)) = some (ExecInstruction.measure 0 1)
  have hr : attScope.slotWert attR = some 0 := by
    change [attR.val, attG.val, attN.val, attD.val, attF.val].idxOf? attR.val = some 0
    simp only [List.idxOf?_cons, beq_self_eq_true, if_true]
  have hg : attScope.slotWert attG = some 1 := by
    change [attR.val, attG.val, attN.val, attD.val, attF.val].idxOf? attG.val = some 1
    have hne : attR.val ≠ attG.val := by intro h; cases h; rfl
    simp only [List.idxOf?_cons, beq_self_eq_true, beq_eq_false_iff_ne.mpr hne, if_false, if_true,
      Bool.false_eq_true, Option.map_some, Nat.reduceAdd]
  rw [hr, hg]
  rfl

theorem attTestElab : elaborateExec attScope attTestTree = some (.attest 2 3 4) := by
  change (do
    let nonce ← attScope.slotWert attN
    let dest ← attScope.slotWert attD
    let handler ← attScope.slotWert attF
    pure (ExecInstruction.attest nonce dest handler)) = some (ExecInstruction.attest 2 3 4)
  have hn : attScope.slotWert attN = some 2 := by
    change [attR.val, attG.val, attN.val, attD.val, attF.val].idxOf? attN.val = some 2
    have h1 : attR.val ≠ attN.val := by intro h; cases h; rfl
    have h2 : attG.val ≠ attN.val := by intro h; cases h; rfl
    simp only [List.idxOf?_cons, beq_self_eq_true, beq_eq_false_iff_ne.mpr h1,
      beq_eq_false_iff_ne.mpr h2, if_false, if_true, Bool.false_eq_true, Option.map_some,
      Nat.reduceAdd]
  have hd : attScope.slotWert attD = some 3 := by
    change [attR.val, attG.val, attN.val, attD.val, attF.val].idxOf? attD.val = some 3
    have h1 : attR.val ≠ attD.val := by intro h; cases h; rfl
    have h2 : attG.val ≠ attD.val := by intro h; cases h; rfl
    have h3 : attN.val ≠ attD.val := by intro h; cases h; rfl
    simp only [List.idxOf?_cons, beq_self_eq_true, beq_eq_false_iff_ne.mpr h1,
      beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, if_false, if_true,
      Bool.false_eq_true, Option.map_some, Nat.reduceAdd]
  have hf : attScope.slotWert attF = some 4 := by
    change [attR.val, attG.val, attN.val, attD.val, attF.val].idxOf? attF.val = some 4
    have h1 : attR.val ≠ attF.val := by intro h; cases h; rfl
    have h2 : attG.val ≠ attF.val := by intro h; cases h; rfl
    have h3 : attN.val ≠ attF.val := by intro h; cases h; rfl
    have h4 : attD.val ≠ attF.val := by intro h; cases h; rfl
    simp only [List.idxOf?_cons, beq_self_eq_true, beq_eq_false_iff_ne.mpr h1,
      beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4,
      if_false, if_true, Bool.false_eq_true, Option.map_some, Nat.reduceAdd]
  rw [hn, hd, hf]
  rfl

theorem attHeadAt (code : List ExecInstruction) (s : ExecState) (pc : Nat)
    (op : ExecInstruction) (hstatus : s.status entryContext = .laeuft)
    (hpc : (s.lokal entryContext).pc = pc) (hget : code[pc]? = some op)
    (heval : (op.evaluate s entryContext).isSome = true) :
    execHead code s entryContext = some op := by
  unfold execHead
  rw [if_pos rfl, hstatus, hpc, hget]
  dsimp
  rw [if_pos heval]

theorem attHeadLast (pre : List ExecInstruction) (op : ExecInstruction) (s : ExecState)
    (hstatus : s.status entryContext = .laeuft) (hpc : (s.lokal entryContext).pc = pre.length)
    (heval : (op.evaluate s entryContext).isSome = true) :
    execHead (pre ++ [op]) s entryContext = some op := by
  unfold execHead
  rw [if_pos rfl, hstatus, hpc]
  dsimp
  rw [List.getElem?_append_right]
  · simp only [List.getElem?_cons_zero, List.getElem?_nil, Nat.sub_self, if_true, Option.bind_some]
    rw [if_pos heval]
  · omega

theorem attStepAfter (k : Katalog) (code : List ExecInstruction) {s0 s : ExecState}
    {op : ExecInstruction} {next : ExecFrame}
    (hreach : (execProgram k code).system.IErreichbar s0 s)
    (hhead : (execProgram k code).system.kopf s entryContext = some op)
    (heval : op.evaluate s entryContext = some next) :
    (execProgram k code).system.IErreichbar s0 (next.advance entryContext s) := by
  apply System.IErreichbar.schritt entryContext () [plan] hreach
  refine ⟨op, hhead, ?_⟩
  change ∃ frame : ExecFrame, op.evaluate s entryContext = some frame ∧
    [plan] = [plan] ∧ next.advance entryContext s = frame.advance entryContext s
  exact ⟨next, heval, rfl, rfl⟩

def attSicht : Nat → AussenVerlauf → AussenSicht := fun _ _ => AussenSicht.leer

theorem attSetup :
    ∃ env : Katalog.Umgebung, Hardware Plattform.x86_64.katalog env ∧
      ∃ start : AussenStart, Katalog.ZulStart Plattform.x86_64.katalog env image start := by
  let k : Katalog := Plattform.x86_64.katalog
  let env : Katalog.Umgebung := Katalog.Umgebung.referenz k 1 attSicht
  have hardware : Hardware k env := by
    apply Katalog.Umgebung.referenz_hardware k 1 attSicht
    · simpa only [k] using Plattform.katalog_wohlgeformt .x86_64
    · omega
  obtain ⟨start, hstart⟩ := Katalog.zulStart_erfuellbar (k := k) (h := env) (bild := image) hardware
    (by
      refine ⟨List.Mem.head _, ?_, ?_⟩
      · intro a byte present
        change (if a = 0 then some 0 else none) = some byte at present
        split at present
        · rename_i atZero
          subst a
          exact Nat.pow_pos (Nat.zero_lt_succ _)
        · cases present
      · intro a mem
        have h : a = 0 := List.mem_singleton.mp mem
        subst a
        exact ⟨0, rfl⟩)
  exact ⟨env, hardware, start, by change Katalog.ZulStart k env image start; exact hstart⟩

theorem attDeclWellFormed : (⟨64, .kernel, .off, []⟩ : ExecStateDecl).wellformed := by
  dsimp only [ExecStateDecl.wellformed]
  omega

theorem attPrefixReachable (k : Katalog) (decl : ExecStateDecl) (pre : List ExecInstruction)
    (op : ExecInstruction) (row : AttestationRow) (env : Katalog.Umgebung) (start : AussenStart)
    (hwfDecl : decl.wellformed)
    (hpre : pre = [.declareState decl, .readCaps 0 none, .readCycles 1, .measure 0 1,
      .measure 0 1, .setAttestationRow row, .readCaps 2 none]) :
    ∃ s : ExecState,
      (execProgram k (pre ++ [op])).system.IErreichbar
          (I.startzustand (execProgram k (pre ++ [op])) start).2 s ∧
      s.status entryContext = .laeuft ∧ (s.lokal entryContext).pc = 7 ∧
      (s.lokal entryContext).attestation.measurements.entries = [⟨1, 1⟩, ⟨1, 1⟩] ∧
      (s.lokal entryContext).attestation.row = some row ∧
      (s.lokal entryContext).werte 2 = some 1 ∧
      (s.lokal entryContext).werte 0 = some 1 ∧
      (s.lokal entryContext).werte 1 = some 1 ∧
      (s.lokal entryContext).current.isSome ∧ ¬ (s.lokal entryContext).halted := by
  subst pre
  let E : ExecUnit := execProgram k ([.declareState decl, .readCaps 0 none, .readCycles 1,
    .measure 0 1, .measure 0 1, .setAttestationRow row, .readCaps 2 none] ++ [op])
  let s0 : ExecState := (I.startzustand E start).2
  have hs0status : s0.status entryContext = .laeuft := by
    simp only [s0, I.startzustand, E, execProgram, execBoot, Zustand.start, entryContext,
      ↓reduceIte]
  have hs0pc : (s0.lokal entryContext).pc = 0 := by rfl
  have hs0states : (s0.lokal entryContext).states = [] := by rfl
  have hwf : decl.wellformed := hwfDecl
  let frame0 : ExecFrame := (s0.lokal entryContext).declare decl
  have heval0 : (.declareState decl : ExecInstruction).evaluate s0 entryContext = some frame0 := by
    change (if decl.wellformed then some ((s0.lokal entryContext).declare decl) else none) = some frame0
    rw [if_pos hwf]
  have hhead0 : E.system.kopf s0 entryContext = some (.declareState decl : ExecInstruction) := by
    change execHead ([.declareState decl, .readCaps 0 none, .readCycles 1, .measure 0 1,
      .measure 0 1, .setAttestationRow row, .readCaps 2 none] ++ [op]) s0 entryContext =
      some (.declareState decl : ExecInstruction)
    apply attHeadAt
    · exact hs0status
    · exact hs0pc
    · rfl
    · rw [heval0]
      rfl
  let s1 := frame0.advance entryContext s0
  have hreach1 : E.system.IErreichbar s0 s1 := attStepAfter k _ System.IErreichbar.start hhead0 heval0
  have hs1status : s1.status entryContext = .laeuft := by
    simpa only [s1, ExecFrame.advance] using hs0status
  have hs1pc : (s1.lokal entryContext).pc = 1 := by
    simp only [s1, ExecFrame.advance, Function.update_self, hs0pc]
  have hc1 : (s1.lokal entryContext).current.isSome ∧ ¬ (s1.lokal entryContext).halted := by
    refine ⟨?_, ?_⟩
    · simp only [s1, ExecFrame.advance, Function.update_self, frame0, ExecFrame.declare, hs0states]
      rfl
    · have hh : (s0.lokal entryContext).halted = false := by rfl
      simp only [s1, ExecFrame.advance, Function.update_self, frame0, ExecFrame.declare, hh]
      decide
  let frame1 : ExecFrame := { (s1.lokal entryContext) with
    werte := Function.update (s1.lokal entryContext).werte 0 (some 1)
    result := some (.capsRead 0 none) }
  have heval1 : (.readCaps 0 none : ExecInstruction).evaluate s1 entryContext = some frame1 := by
    change (if (s1.lokal entryContext).current.isSome ∧ ¬ (s1.lokal entryContext).halted then
      some { (s1.lokal entryContext) with
        werte := Function.update (s1.lokal entryContext).werte 0 (some (capsWert (s1.lokal entryContext) 0 none))
        result := some (.capsRead 0 none) } else none) = some frame1
    rw [if_pos hc1]
    simp only [capsWert, frame1]
  have hhead1 : E.system.kopf s1 entryContext = some (.readCaps 0 none : ExecInstruction) := by
    change execHead ([.declareState decl, .readCaps 0 none, .readCycles 1, .measure 0 1,
      .measure 0 1, .setAttestationRow row, .readCaps 2 none] ++ [op]) s1 entryContext =
      some (.readCaps 0 none : ExecInstruction)
    apply attHeadAt
    · exact hs1status
    · exact hs1pc
    · rfl
    · rw [heval1]
      rfl
  let s2 := frame1.advance entryContext s1
  have hreach2 : E.system.IErreichbar s0 s2 := attStepAfter k _ hreach1 hhead1 heval1
  have hs2status : s2.status entryContext = .laeuft := by
    simpa only [s2, ExecFrame.advance] using hs1status
  have hs2pc : (s2.lokal entryContext).pc = 2 := by
    simp only [s2, ExecFrame.advance, Function.update_self, hs1pc]
  have hc2 : (s2.lokal entryContext).current.isSome ∧ ¬ (s2.lokal entryContext).halted := by
    exact ⟨hc1.1, hc1.2⟩
  let frame2 : ExecFrame := { (s2.lokal entryContext) with
    werte := Function.update (s2.lokal entryContext).werte 1 (some 1)
    result := some (.cyclesRead 1) }
  have heval2 : (.readCycles 1 : ExecInstruction).evaluate s2 entryContext = some frame2 := by
    change (if (s2.lokal entryContext).current.isSome ∧ ¬ (s2.lokal entryContext).halted then
      some { (s2.lokal entryContext) with
        werte := Function.update (s2.lokal entryContext).werte 1 (some (cyclesWert (s2.lokal entryContext) 1))
        result := some (.cyclesRead 1) } else none) = some frame2
    rw [if_pos hc2]
    have hw1s2 : (s2.lokal entryContext).werte 1 = none := by rfl
    simp only [cyclesWert, hw1s2, Option.getD_none, frame2]
  have hhead2 : E.system.kopf s2 entryContext = some (.readCycles 1 : ExecInstruction) := by
    change execHead ([.declareState decl, .readCaps 0 none, .readCycles 1, .measure 0 1,
      .measure 0 1, .setAttestationRow row, .readCaps 2 none] ++ [op]) s2 entryContext =
      some (.readCycles 1 : ExecInstruction)
    apply attHeadAt
    · exact hs2status
    · exact hs2pc
    · rfl
    · rw [heval2]
      rfl
  let s3 := frame2.advance entryContext s2
  have hreach3 : E.system.IErreichbar s0 s3 := attStepAfter k _ hreach2 hhead2 heval2
  have hs3status : s3.status entryContext = .laeuft := by
    simpa only [s3, ExecFrame.advance] using hs2status
  have hs3pc : (s3.lokal entryContext).pc = 3 := by
    simp only [s3, ExecFrame.advance, Function.update_self, hs2pc]
  have hc3 : (s3.lokal entryContext).current.isSome ∧ ¬ (s3.lokal entryContext).halted := by
    exact ⟨hc2.1, hc2.2⟩
  let frame3 : ExecFrame := { (s3.lokal entryContext) with
    attestation := { (s3.lokal entryContext).attestation with
      measurements := (s3.lokal entryContext).attestation.measurements.extend ⟨1, 1⟩ }
    result := some (.measured ⟨1, 1⟩) }
  have hw0 : (s3.lokal entryContext).werte 0 = some 1 := by rfl
  have hw1 : (s3.lokal entryContext).werte 1 = some 1 := by rfl
  have heval3 : (.measure 0 1 : ExecInstruction).evaluate s3 entryContext = some frame3 := by
    change (if (s3.lokal entryContext).current.isSome ∧ ¬ (s3.lokal entryContext).halted then
      (s3.lokal entryContext).measureFrame 0 1 else none) = some frame3
    rw [if_pos hc3]
    simp only [ExecFrame.measureFrame, hw0, hw1, frame3]
  have hhead3 : E.system.kopf s3 entryContext = some (.measure 0 1 : ExecInstruction) := by
    change execHead ([.declareState decl, .readCaps 0 none, .readCycles 1, .measure 0 1,
      .measure 0 1, .setAttestationRow row, .readCaps 2 none] ++ [op]) s3 entryContext =
      some (.measure 0 1 : ExecInstruction)
    apply attHeadAt
    · exact hs3status
    · exact hs3pc
    · rfl
    · rw [heval3]
      rfl
  let s4 := frame3.advance entryContext s3
  have hreach4 : E.system.IErreichbar s0 s4 := attStepAfter k _ hreach3 hhead3 heval3
  have hs4status : s4.status entryContext = .laeuft := by
    simpa only [s4, ExecFrame.advance] using hs3status
  have hs4pc : (s4.lokal entryContext).pc = 4 := by
    simp only [s4, ExecFrame.advance, Function.update_self, hs3pc]
  have hc4 : (s4.lokal entryContext).current.isSome ∧ ¬ (s4.lokal entryContext).halted := by
    exact ⟨hc3.1, hc3.2⟩
  let frame4 : ExecFrame := { (s4.lokal entryContext) with
    attestation := { (s4.lokal entryContext).attestation with
      measurements := (s4.lokal entryContext).attestation.measurements.extend ⟨1, 1⟩ }
    result := some (.measured ⟨1, 1⟩) }
  have hw0' : (s4.lokal entryContext).werte 0 = some 1 := by rfl
  have hw1' : (s4.lokal entryContext).werte 1 = some 1 := by rfl
  have heval4 : (.measure 0 1 : ExecInstruction).evaluate s4 entryContext = some frame4 := by
    change (if (s4.lokal entryContext).current.isSome ∧ ¬ (s4.lokal entryContext).halted then
      (s4.lokal entryContext).measureFrame 0 1 else none) = some frame4
    rw [if_pos hc4]
    simp only [ExecFrame.measureFrame, hw0', hw1', frame4]
  have hhead4 : E.system.kopf s4 entryContext = some (.measure 0 1 : ExecInstruction) := by
    change execHead ([.declareState decl, .readCaps 0 none, .readCycles 1, .measure 0 1,
      .measure 0 1, .setAttestationRow row, .readCaps 2 none] ++ [op]) s4 entryContext =
      some (.measure 0 1 : ExecInstruction)
    apply attHeadAt
    · exact hs4status
    · exact hs4pc
    · rfl
    · rw [heval4]
      rfl
  let s5 := frame4.advance entryContext s4
  have hreach5 : E.system.IErreichbar s0 s5 := attStepAfter k _ hreach4 hhead4 heval4
  have hs5status : s5.status entryContext = .laeuft := by
    simpa only [s5, ExecFrame.advance] using hs4status
  have hs5pc : (s5.lokal entryContext).pc = 5 := by
    simp only [s5, ExecFrame.advance, Function.update_self, hs4pc]
  have hc5 : (s5.lokal entryContext).current.isSome ∧ ¬ (s5.lokal entryContext).halted := by
    exact ⟨hc4.1, hc4.2⟩
  let frame5 : ExecFrame := { (s5.lokal entryContext) with
    attestation := { (s5.lokal entryContext).attestation with row := some row } }
  have heval5 : (.setAttestationRow row : ExecInstruction).evaluate s5 entryContext = some frame5 := by
    change (if (s5.lokal entryContext).current.isSome ∧ ¬ (s5.lokal entryContext).halted then
      some { (s5.lokal entryContext) with
        attestation := { (s5.lokal entryContext).attestation with row := some row } }
      else none) = some frame5
    rw [if_pos hc5]
  have hhead5 : E.system.kopf s5 entryContext = some (.setAttestationRow row : ExecInstruction) := by
    change execHead ([.declareState decl, .readCaps 0 none, .readCycles 1, .measure 0 1,
      .measure 0 1, .setAttestationRow row, .readCaps 2 none] ++ [op]) s5 entryContext =
      some (.setAttestationRow row : ExecInstruction)
    apply attHeadAt
    · exact hs5status
    · exact hs5pc
    · rfl
    · rw [heval5]
      rfl
  let s6 := frame5.advance entryContext s5
  have hreach6 : E.system.IErreichbar s0 s6 := attStepAfter k _ hreach5 hhead5 heval5
  have hs6status : s6.status entryContext = .laeuft := by
    simpa only [s6, ExecFrame.advance] using hs5status
  have hs6pc : (s6.lokal entryContext).pc = 6 := by
    simp only [s6, ExecFrame.advance, Function.update_self, hs5pc]
  have hc6 : (s6.lokal entryContext).current.isSome ∧ ¬ (s6.lokal entryContext).halted := by
    exact ⟨hc5.1, hc5.2⟩
  let frame6 : ExecFrame := { (s6.lokal entryContext) with
    werte := Function.update (s6.lokal entryContext).werte 2 (some 1)
    result := some (.capsRead 2 none) }
  have heval6 : (.readCaps 2 none : ExecInstruction).evaluate s6 entryContext = some frame6 := by
    change (if (s6.lokal entryContext).current.isSome ∧ ¬ (s6.lokal entryContext).halted then
      some { (s6.lokal entryContext) with
        werte := Function.update (s6.lokal entryContext).werte 2 (some (capsWert (s6.lokal entryContext) 2 none))
        result := some (.capsRead 2 none) } else none) = some frame6
    rw [if_pos hc6]
    simp only [capsWert, frame6]
  have hhead6 : E.system.kopf s6 entryContext = some (.readCaps 2 none : ExecInstruction) := by
    change execHead ([.declareState decl, .readCaps 0 none, .readCycles 1, .measure 0 1,
      .measure 0 1, .setAttestationRow row, .readCaps 2 none] ++ [op]) s6 entryContext =
      some (.readCaps 2 none : ExecInstruction)
    apply attHeadAt
    · exact hs6status
    · exact hs6pc
    · rfl
    · rw [heval6]
      rfl
  let s := frame6.advance entryContext s6
  have hreach : E.system.IErreichbar s0 s := attStepAfter k _ hreach6 hhead6 heval6
  have hsstatus : s.status entryContext = .laeuft := by
    simpa only [s, ExecFrame.advance] using hs6status
  have hspc : (s.lokal entryContext).pc = 7 := by
    simp only [s, ExecFrame.advance, Function.update_self, hs6pc]
  have hlog : (s.lokal entryContext).attestation.measurements.entries = [⟨1, 1⟩, ⟨1, 1⟩] := by
    rfl
  have hrow : (s.lokal entryContext).attestation.row = some row := by rfl
  have hnonce : (s.lokal entryContext).werte 2 = some 1 := by rfl
  have hw0 : (s.lokal entryContext).werte 0 = some 1 := by rfl
  have hw1 : (s.lokal entryContext).werte 1 = some 1 := by rfl
  have hcurrent : (s.lokal entryContext).current.isSome := by rfl
  have hhFinal : (s.lokal entryContext).halted = false := by rfl
  have hhalted : ¬ (s.lokal entryContext).halted := by
    rw [hhFinal]
    decide
  exact ⟨s, hreach, hsstatus, hspc, hlog, hrow, hnonce, hw0, hw1, hcurrent, hhalted⟩

end Gabbro.Core.Ast.LowLevel
