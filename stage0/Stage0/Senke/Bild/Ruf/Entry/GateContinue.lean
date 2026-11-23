module

public import Stage0.Senke.Bild.Ruf.Entry.Gate
public import Stage0.Senke.Bild.Ruf.Entry.GateReject
import Stage0.Senke.Anweisung.Bindung.TorLauf
import Stage0.Senke.Bild.Ruf.Idle.Gates
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

/-- A returning scalar gate continues the actual scheduler step at the
    next typed source boundary when both sides keep shared memory. -/
theorem ImageRegisteredBody.continue_pure_scalar_gate {history ir state thread request resume}
    (matched : ImageIRState output E O history ir state)
    (body : ImageRegisteredBody output E O history ir state thread (.ask (.sys request) resume))
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe}
    {issuer stack rootArgs entry available callees l Γ Λ τ}
    {routine : (declOf output.compiled.unit).Ax} {gate : TorB}
    {arguments : Args (declOf output.compiled.unit).mitRuhe Γ Λ
      ((declOf output.compiled.unit).mitRuhe.aparams routine)}
    {he : (declOf output.compiled.unit).mitRuhe.aerg routine = some τ} {hw hg hd hgd}
    {rest : Endblock _ (vertragVon _ B.f) l (τ :: Γ) Λ}
    {pc : W} {memory : Mem} {view world env}
    (position : body.positions thread = MLage.atBoundary B issuer stack rootArgs entry available callees
      (.bindAxiom routine arguments he hw hg hd hgd rest) pc memory view world env)
    (scalar : ptrParam ((declOf output.compiled.unit).aparams routine) = none)
    (scalarIdle : ptrParam ((declOf output.compiled.unit).mitRuhe.aparams routine) = none)
    (noArea : usesArea B.L routine = false) (selected : B.L.tor routine = some gate)
    (frameScope : ∀ byte, inSlots B.fp 0 B.Ks byte → body.snapshot.F byte ∧ ¬ InWelt output.image.Y byte)
    (frameWrites : ∀ byte, inSlots B.fp 0 B.Ks byte → body.snapshot.Wr byte)
    (textScope : ∀ byte : W, byte.toNat < output.image.fp0 → body.snapshot.F byte)
    (decoderInText : ∀ code top check,
      lowR B.L arguments (frei Γ B.reserved + 1) B.reserved = some (code, top) →
      chkC (some τ) (frei Γ B.reserved) = some check →
      let start := pc + BitVec.ofNat 64
        (16 * (code.length + (6 - ((declOf output.compiled.unit).mitRuhe.aparams routine).length))) + 16 + 16
      start.toNat + 16 * check.length ≤ output.image.fp0)
    (represented : WeltAt (ir.ms.1.view thread) B.L world)
    (answers : ImageGateAnswers output.image.Y O)
    {answer : Ans} {after : Cfg imageTSO (Res T)}
    (observed : ProcessStep imageTSO actI ir [(thread, request, answer)] after)
    (sameMemory : after.ms = ir.ms) (oracle : GutO O.mitRuhe) (free : FreiA available state.m thread)
    (returnsType : τ ≠ .never)
    (decodes :
      let input := foreignCallKey (D := (declOf output.compiled.unit).mitRuhe) routine arguments world env
      ∀ word : W, (O.mitRuhe.wirkt routine input.2.1 input.2.2).2 = word.toInt →
        (einpassenErg O.mitRuhe.zeiger ((declOf output.compiled.unit).mitRuhe.aerg routine) word.toInt).isSome = true)
    (contract : TorOK output.image.Y O)
    (current : world.speicher = state.m.speicher)
    (unchanged :
      let input := foreignCallKey (D := (declOf output.compiled.unit).mitRuhe) routine arguments world env
      (O.mitRuhe.wirkt routine input.2.1 input.2.2).1.speicher = state.m.speicher) :
    ∃ next, ImageIRState output E O (history ++ [(thread, request, answer)]) after next ∧
      ImageReach output E O state next ∧ ImageObservation output E O state next after (thread, request, answer) := by
  let D := (declOf output.compiled.unit).mitRuhe
  let read := world.lese Λ arguments.orte
  let input := foreignCallKey (D := D) routine arguments world env
  let resultWorld := (O.mitRuhe.wirkt routine input.2.1 input.2.2).1
  have carriers (carrier) (_ : ¬ GeteiltV (D := declOf output.compiled.unit) E.P E.ws carrier) :
      TraegerGleich world.speicher state.m.speicher carrier := by
    rw [current]
    exact traegerGleich_refl _ _
  obtain ⟨next, value, log, reached, shape, event, slots, _, _, fixed, holdings, keeps, controls,
    head, _, _, result, _⟩ := body.scalar_bindAxiom_answer position scalar scalarIdle noArea selected
      frameScope textScope decoderInText represented answers matched.slots matched.foreignTrace
      observed oracle carriers returnsType decodes
  obtain ⟨code, top, check, word, extra, lowered, _, checking, room, raw, decoded, _, checkPre, slot, prepare⟩ := result
  let start := pc + BitVec.ofNat 64
    (16 * (code.length + (6 - (D.aparams routine).length))) + 16 + 16
  let rawStore := wr64 (Runner.IR.slot B.fp (BitVec.ofNat 64 (frei Γ B.reserved))) word (⟨start, B.fp⟩ : T)
  have control : resume answer = rawStore := by
    rw [controls, List.getElem?_set_self (List.getElem?_eq_some_iff.mp body.running).1] at slot
    exact Option.some.inj (Option.some.inj slot)
  have pending : after.ths = ir.ths.set thread (some rawStore) := by rw [controls, control]
  have installed (byte : W) (low : start.toNat ≤ byte.toNat)
      (high : byte.toNat < start.toNat + 16 * check.length) : body.snapshot.F byte :=
    textScope byte (high.trans_le (decoderInText code top check lowered checking))
  have frameReads (byte : W) (inside : inSlots B.fp 0 B.Ks byte) : body.snapshot.F byte :=
    (frameScope byte inside).1
  have program := body.related.prog thread body.snapshot body.present
  have boundary := body.related.lage thread body.snapshot body.present
  rw [position] at boundary program
  have layout : B.L = output.image.Y.withIdle := program.2.2.2
  have outputStorage : resultWorld.speicher = state.m.speicher := unchanged
  have committed := keeps outputStorage
  have sourceHeld : HeldB (vertragVon D B.f).boden Λ (offen resultWorld.spur) := by
    have same := ((oracle routine input.2.1 input.2.2).2.1).trans
      ((fragt_haelt read (.inl routine)).trans (lese_haelt world Λ arguments.orte))
    change offen resultWorld.spur = offen world.spur at same
    rw [same]
    exact boundary.rand.2.2.1
  have freeAfter : FreiA available next.m thread := by
    intro lock allowed other different
    rw [fixed other different]
    exact free lock allowed other different
  obtain ⟨_, noReasons, _, _, _, worldAtCall, _, _⟩ := body.scalar_bindAxiom_packet position scalarIdle noArea selected
  haveI : TorOK output.image.Y.withIdle O.mitRuhe := contract.withIdle
  have gatePresent : output.image.Y.withIdle.tor routine ≠ none := by
    rw [← layout, selected]
    exact Option.some_ne_none _
  have decoder : ScalarResultDecoder output.image.Y.withIdle τ check (frei Γ B.reserved) word (ergWert he value) :=
    ScalarResultDecoder.of_answer he checking decoded fun n ref nonnegative =>
      TorOK.ref_answer (O := O.mitRuhe) (L := output.image.Y.withIdle) routine n (he.trans (congrArg some ref))
        gatePresent input.2.1 input.2.2 word.toInt (.inl ⟨noReasons, raw.symm⟩) nonnegative
  have worldAtStore : WeltAt body.snapshot.m B.L resultWorld := by
    have memoryEq := outputStorage.trans current.symm
    have exactWorld : resultWorld = world.speicher.welt resultWorld.spur :=
      (Speicher.welt_speicher resultWorld).symm.trans (congrArg (fun storage => storage.welt resultWorld.spur) memoryEq)
    rw [exactWorld]
    exact worldAtCall
  have continued := body.reanchor_scalar_reply matched observed (shape ▸ event) (shape ▸ slots) fixed holdings committed
    sameMemory pending checking decoder (layout ▸ checkPre) room frameReads frameWrites installed (by
      intro finish frame stored
      have worldAtFinish := weltAt_stab (fp := B.fp) (K := B.Ks) boundary.geometry.lay boundary.geometry.lo
        body.snapshot.m finish worldAtStore (frame.mono (Nat.zero_le _))
      have tail := prepare frame (layout.symm ▸ stored) worldAtFinish
      refine ⟨MLage.atBoundary B thread stack rootArgs entry available callees rest
        (start + BitVec.ofNat 64 (16 * check.length)) finish next.m resultWorld (.cons (ergWert he value) env),
        rfl, rfl, ?_, rfl, program, rfl⟩
      apply MLage.Ok.atBoundary ⟨tail, ⟨log, head, committed.trans outputStorage.symm⟩, sourceHeld, freeAfter⟩
        boundary.geometry boundary.resultOffset boundary.calls)
  exact ⟨next, shape.symm ▸ continued, reached, .inl event⟩

/-- Classify the real scalar reply by the GX decoder at this call. With
    shared storage intact, both outcomes retain the full runtime partition. -/
theorem ImageRegisteredBody.pure_scalar_gate_step {history ir state thread request resume}
    (matched : ImageIRState output E O history ir state)
    (body : ImageRegisteredBody output E O history ir state thread (.ask (.sys request) resume))
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe}
    {issuer stack rootArgs entry available callees l Γ Λ τ}
    {routine : (declOf output.compiled.unit).Ax} {gate : TorB}
    {arguments : Args (declOf output.compiled.unit).mitRuhe Γ Λ
      ((declOf output.compiled.unit).mitRuhe.aparams routine)}
    {he : (declOf output.compiled.unit).mitRuhe.aerg routine = some τ} {hw hg hd hgd}
    {rest : Endblock _ (vertragVon _ B.f) l (τ :: Γ) Λ}
    {pc : W} {memory : Mem} {view world env}
    (position : body.positions thread = MLage.atBoundary B issuer stack rootArgs entry available callees
      (.bindAxiom routine arguments he hw hg hd hgd rest) pc memory view world env)
    (scalar : ptrParam ((declOf output.compiled.unit).aparams routine) = none)
    (scalarIdle : ptrParam ((declOf output.compiled.unit).mitRuhe.aparams routine) = none)
    (noArea : usesArea B.L routine = false) (selected : B.L.tor routine = some gate)
    (frameScope : ∀ byte, inSlots B.fp 0 B.Ks byte → body.snapshot.F byte ∧ ¬ InWelt output.image.Y byte)
    (frameWrites : ∀ byte, inSlots B.fp 0 B.Ks byte → body.snapshot.Wr byte)
    (frameStack : ∀ byte, inSlots B.fp 0 B.Ks byte → imageStackFootprint output thread byte)
    (textScope : ∀ byte : W, byte.toNat < output.image.fp0 → body.snapshot.F byte)
    (decoderInText : ∀ code top check,
      lowR B.L arguments (frei Γ B.reserved + 1) B.reserved = some (code, top) →
      chkC (some τ) (frei Γ B.reserved) = some check →
      let start := pc + BitVec.ofNat 64
        (16 * (code.length + (6 - ((declOf output.compiled.unit).mitRuhe.aparams routine).length))) + 16 + 16
      start.toNat + 16 * check.length ≤ output.image.fp0)
    (represented : WeltAt (ir.ms.1.view thread) B.L world)
    (answers : ImageGateAnswers output.image.Y O) (contract : TorOK output.image.Y O)
    {answer : Ans} {after : Cfg imageTSO (Res T)}
    (observed : ProcessStep imageTSO actI ir [(thread, request, answer)] after)
    (sameMemory : after.ms = ir.ms) (oracle : GutO O.mitRuhe) (free : FreiA available state.m thread)
    (reached : ImageReach output E O (imageSourceStart E) state)
    (nonempty : ¬ AntwortLeer (declOf output.compiled.unit).mitRuhe
      ((declOf output.compiled.unit).mitRuhe.aerg routine))
    (current : world.speicher = state.m.speicher)
    (unchanged :
      let input := foreignCallKey (D := (declOf output.compiled.unit).mitRuhe) routine arguments world env
      (O.mitRuhe.wirkt routine input.2.1 input.2.2).1.speicher = state.m.speicher)
    (privateWrites : ∀ {snapshots positions committed},
      MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
        ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body.body⟩
        state snapshots positions committed →
      ∀ s, snapshots thread = some s → ∀ byte, s.Wr byte → imageStackFootprint output thread byte) :
    let trace := history ++ [(thread, request, answer)]
    (∃ next, ImageIRState output E O trace after next ∧
      ImageReach output E O state next ∧ ImageObservation output E O state next after (thread, request, answer)) ∨
    (ImageIRState output E O trace after state (fun memory i control =>
        ImagePendingEntry output E trace state memory i control ∨
        ImageRejectedContinuation output E O trace state i control memory) ∧
      ImageObservation output E O state state after (thread, request, answer)) := by
  intro trace
  let D := (declOf output.compiled.unit).mitRuhe
  let input := foreignCallKey (D := D) routine arguments world env
  let raw := (O.mitRuhe.wirkt routine input.2.1 input.2.2).2
  cases decoded : einpassenErg O.mitRuhe.zeiger (D.aerg routine) raw with
  | some value =>
    have returning : τ ≠ .never := by
      intro never
      exact nonempty ((he.trans (congrArg some never)).symm ▸ antwortLeer_never)
    refine .inl (body.continue_pure_scalar_gate matched position scalar scalarIdle noArea selected
      frameScope frameWrites textScope decoderInText represented answers observed sameMemory oracle free
      returning ?_ contract current unchanged)
    change ∀ word : W, raw = word.toInt →
      (einpassenErg O.mitRuhe.zeiger (D.aerg routine) word.toInt).isSome = true
    intro word exactWord
    rw [← exactWord, decoded]
    rfl
  | none =>
    obtain ⟨event, _, calls, controls, tail⟩ := body.reject_scalar_bindAxiom position scalar scalarIdle noArea selected
      frameScope frameStack textScope decoderInText represented answers matched.foreignTrace reached observed
      current nonempty decoded
    have slots := matched.slots.follow_host_reply (request := request) (answer := answer)
      body.running controls (next := state) .start rfl (fun _ _ => rfl)
    have partition := body.retain_rejected_continuation controls sameMemory tail privateWrites
    have committed : after.ms.1.m = ir.ms.1.m := congrArg (fun x : imageTSO.St => x.1.m) sameMemory
    exact .inr ⟨⟨slots, calls, ⟨_, partition⟩, committed.symm ▸ matched.locks, matched.ready,
      matched.allocatedBuffers.follow (.ofStep observed)⟩, event⟩

end Gabbro.Stage0
