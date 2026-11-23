module

public import Stage0.Senke.Bild.Ruf.Entry.Gate
import Stage0.Senke.Bild.Ruf.GateReply
import Stage0.Senke.Anweisung.Bindung.TorLauf
import Stage0.Senke.Welt.Spans.IdleValue
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

/-- A scalar answer rejected by the source decoder leaves GX at the
    live call head and contributes only the actual runner event. -/
theorem ImageRegisteredBody.reject_scalar_bindAxiom {history ir state thread request resume}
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
    (frameStack : ∀ byte, inSlots B.fp 0 B.Ks byte → imageStackFootprint output thread byte)
    (textScope : ∀ byte : W, byte.toNat < output.image.fp0 → body.snapshot.F byte)
    (decoderInText : ∀ code top check,
      lowR B.L arguments (frei Γ B.reserved + 1) B.reserved = some (code, top) →
      chkC (some τ) (frei Γ B.reserved) = some check →
      let next := pc + BitVec.ofNat 64
        (16 * (code.length + (6 - ((declOf output.compiled.unit).mitRuhe.aparams routine).length))) + 16 + 16
      next.toNat + 16 * check.length ≤ output.image.fp0)
    (represented : WeltAt (ir.ms.1.view thread) B.L world)
    (answers : ImageGateAnswers output.image.Y O)
    (calls : ImageForeignTrace output O history state)
    (reached : ImageReach output E O (imageSourceStart E) state)
    {answer : Ans} {after : Cfg imageTSO (Res T)}
    (observed : ProcessStep imageTSO actI ir [(thread, request, answer)] after)
    (current : world.speicher = state.m.speicher)
    (nonempty : ¬ AntwortLeer (declOf output.compiled.unit).mitRuhe
      ((declOf output.compiled.unit).mitRuhe.aerg routine))
    (rejected : ∀ word extra, answer = some (word, extra) →
      einpassenErg O.mitRuhe.zeiger ((declOf output.compiled.unit).mitRuhe.aerg routine) word.toInt = none) :
    ImageObservation output E O state state after (thread, request, answer) ∧
    ImageRejectedGate output O state (thread, request, answer) ∧
    ImageForeignTrace output O (history ++ [(thread, request, answer)]) state ∧
    after.ths = ir.ths.set thread (some (resume answer)) ∧
    ImageRejectedContinuation output E O (history ++ [(thread, request, answer)]) state thread (resume answer)
      (after.ms.1.view thread) := by
  let D := (declOf output.compiled.unit).mitRuhe
  let input := foreignCallKey (D := D) routine arguments world env
  obtain ⟨transport, noReasons, number, registers, unused, _, _, code, top, check, lowered,
    checking, room, checkPre, resumeAt, _⟩ :=
    body.scalar_bindAxiom_packet position scalarIdle noArea selected
  have program := body.related.prog thread body.snapshot body.present
  have index := (body.indices thread body.snapshot body.present).1
  have runnable := body.related.lebtG thread body.snapshot body.present
  rw [position] at program index runnable
  change issuer = thread at index
  change state.lebt issuer = true ∧ state.wartet issuer = [] at runnable
  rw [index] at runnable
  have layout : B.L = output.image.Y.withIdle := program.2.2.2
  have gateAt : output.image.Y.tor routine = some gate := by rw [layout] at selected; exact selected
  have gateFits : gate.nr < 2 ^ 64 := by
    have width := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp transport).2).1
    have bounded := of_decide_eq_true (Bool.and_eq_true_iff.mp width).2
    change (gate.nr : Int) < 2 ^ 31 at bounded
    omega
  have returning : (declOf output.compiled.unit).aerg routine ≠ some .never := by
    intro never
    have neverIdle : D.aerg routine = some .never := by
      change ((declOf output.compiled.unit).aerg routine).map tyR = some .never
      rw [never]
      rfl
    exact nonempty (neverIdle.symm ▸ antwortLeer_never)
  have ordinary := output.returning_gate_ordinary (output.image_tor ▸ gateAt) returning gateFits number
  obtain ⟨controls, answered⟩ := image_step_ordinary_host_response observed body.running ordinary
  let σ := worldZ input.2.1
  let ρ := envZ (Γ := (declOf output.compiled.unit).aparams routine) input.2.2
  have worldEq : worldR σ = input.2.1 := worldR_worldZ _
  have argsEq : envR ρ = input.2.2 := envR_envZ _
  have arity : (D.aparams routine).length = ((declOf output.compiled.unit).aparams routine).length :=
    List.length_map _
  have packetArgs : ArgsW output.image.Y (reqArg request) ρ := by
    apply (ArgsW.withIdle_iff ρ _).mp
    rw [argsEq, ← layout]
    exact registers
  have packetWorld : WeltAt (ir.ms.1.view thread) output.image.Y σ := by
    apply WeltAt.withIdle_iff.mp
    rw [worldEq, ← layout]
    exact represented
  have allowed : torGut gate ((declOf output.compiled.unit).aparams routine).length = true := by
    rw [← arity]
    exact transport
  obtain ⟨word, extra, reply, frame, _, raw, _⟩ :=
    image_plain_gate_response answers ordinary answered routine gate gateAt allowed scalar σ ρ number packetArgs
      (by rw [← arity]; exact unused) packetWorld
  have rawWord : rohW gate (D.agruende routine) word = word.toInt := by
    have plain : D.agruende routine = 0 := noReasons
    simp only [rohW, plain, ite_true]
  have rawIdle : (O.mitRuhe.wirkt routine input.2.1 input.2.2).2 =
      rohW gate (D.agruende routine) word := by
    rw [← worldEq, ← argsEq, wirkt_mitRuhe]
    exact raw
  obtain ⟨log, active⟩ := body.source_end position
  have sourceWorld : state.m.weltVon thread = world := by
    rw [RufMaschineG.weltVon, ← current, active]
    exact Speicher.welt_speicher world
  let read := world.lese Λ arguments.orte
  have none : (axiomAntwort O.mitRuhe routine read (evalArgs read arguments read env)).2 = none := by
    rw [axiomAntwort_eq]
    change einpassenErg O.mitRuhe.zeiger (D.aerg routine)
      (O.mitRuhe.wirkt routine input.2.1 input.2.2).2 = none
    rw [rawIdle, rawWord]
    exact rejected word extra reply
  have stopped : ImageHardwareCause O.mitRuhe output.image.passes state.m thread (.annahme routine) := by
    unfold ImageHardwareCause
    rw [active]
    refine ⟨l, Γ, Λ, env, .ende (.bindAxiom routine arguments he hw hg hd hgd rest), rfl, ?_, ?_⟩
    · rw [sourceWorld]
      exact ⟨none, nonempty⟩
    · change execEnd O.mitRuhe output.image.passes keinRuf
        (.bindAxiom routine arguments he hw hg hd hgd rest) (state.m.weltVon thread) env = .hardware (.annahme routine)
      rw [sourceWorld, execEnd]
      generalize equation : axiomAntwort O.mitRuhe routine read (evalArgs read arguments read env) = result at none ⊢
      rcases result with ⟨next, value⟩
      rw [show value = Option.none from none]
  have noResultArea := Option.isNone_iff_eq_none.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp transport).2).2
  have exactSite : ImageRejectedGate output O state (thread, request, answer) := by
    refine ⟨routine, input.2.1, input.2.2, gate, word, extra, runnable.1, ?_, layout ▸ selected,
      noResultArea, number, layout ▸ registers, reply, rawIdle, .inl ⟨noReasons, ?_⟩, stopped⟩
    · unfold RufMaschineG.foreignCallKey
      rw [sourceWorld, active]
      rfl
    · rw [rawWord]
      exact rejected word extra reply
  have installed := decoderInText code top check lowered checking
  have pre := body.scalar_decoder_view frameScope textScope installed frame checkPre (by omega)
  obtain ⟨exit, exitNumber, exitStatus, tail⟩ := image_scalar_rejection_continuation he checking
    (fun _ stackByte => Or.inl stackByte) frameStack
    (fun _ _ upper => Or.inr (upper.trans_le installed)) pre room (rejected word extra reply)
  refine ⟨.inr (.inr ⟨state, .start, .start, exactSite, rfl⟩), exactSite, calls.appendRejected exactSite rfl,
    controls, ?_⟩
  have control := (congrArg resume reply).trans (congrFun resumeAt (some (word, extra)))
  exact control.symm ▸ ImageRejectedContinuation.of_reply (history := history) exactSite reached exitNumber exitStatus tail

/-- A rejected gate that keeps shared memory moves its issuing slot
    from the running body to the pending decoder on the exact host endpoint. -/
theorem ImageRegisteredBody.retain_rejected_continuation {history ir state thread request resume}
    (body : ImageRegisteredBody output E O history ir state thread (.ask (.sys request) resume))
    {answer : Ans} {after : Cfg imageTSO (Res T)}
    (controls : after.ths = ir.ths.set thread (some (resume answer))) (sameMemory : after.ms = ir.ms)
    (phase : ImageRejectedContinuation output E O (history ++ [(thread, request, answer)]) state thread
      (resume answer) (after.ms.1.view thread))
    (privateWrites : ∀ {snapshots positions committed},
      MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
        ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body.body⟩
        state snapshots positions committed →
      ∀ s, snapshots thread = some s → ∀ byte, s.Wr byte → imageStackFootprint output thread byte) :
    ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m) output E O
      (history ++ [(thread, request, answer)]) after state (body.body.set thread none)
      (fun memory i control =>
        ImagePendingEntry output E (history ++ [(thread, request, answer)]) state memory i control ∨
        ImageRejectedContinuation output E O (history ++ [(thread, request, answer)]) state i control memory) := by
  have exactAfter : after = ⟨ir.ms, ir.ths.set thread (some (resume answer))⟩ := by
    cases after
    simp only [Cfg.mk.injEq]
    exact ⟨sameMemory, controls⟩
  subst after
  apply body.partition.leave_body (List.getElem?_eq_some_iff.mp body.running).1 privateWrites
  · intro control exactControl
    exact .inr (Option.some.inj exactControl ▸ phase)
  · intro _ _ _ pending
    rcases pending with ⟨stub, inputs⟩ | prologue
    · exact .inl (.inl ⟨stub.advance_source (fun _ _ initial => initial) rfl, inputs⟩)
    · exact .inl (.inr prologue)

/-- Follow the stopped thread's private decoder across an actual quiet
    scheduler step. A different issuer can update the checked world. -/
theorem ImageRejectedContinuation.silent_step {history before after state thread control}
    (phase : ImageRejectedContinuation output E O history state thread control (before.ms.1.view thread))
    (running : before.ths[thread]? = some (some control))
    (step : ProcessStep imageTSO actI before [] after)
    (buffers : PrivateBuffers (Faeden.imageRuntimeFootprint output E state.m) before.ms.1)
    (targets : ∀ {issuer address expected replacement resume answer memory}, issuer ≠ thread →
      before.ths[issuer]? = some (some (.ask (.cas address expected replacement) resume)) →
      imageTSO.ans before.ms issuer (.cas address expected replacement) answer memory →
      output.image.Y.lo ≤ address.toNat ∧ address.toNat + 8 ≤ 2 ^ 64) :
    ∃ residual, after.ths[thread]? = some (some residual) ∧
      ImageRejectedContinuation output E O history state thread residual (after.ms.1.view thread) := by
  refine image_scoped_silent_step (output := output) phase running step rfl ?_ ImageRejectedContinuation.begin
    ImageRejectedContinuation.answer ?_ ?_
  · intro _ _ _ pending stable
    have alive : state.lebt thread = true := by
      obtain ⟨_, _, _, _, _, _, _, alive, _⟩ := pending
      exact alive
    simpa only [List.append_nil] using pending.transport (events := []) .start rfl alive rfl stable
  · intro _ flush
    exact image_flush_root_reads buffers flush thread
  · intro _ _ _ _ _ _ different active selected answered quiet
    exact image_other_silent_answer_keeps_root different active selected answered quiet targets

/-- A host event from another issuer preserves the exact rejected reply
    and the decoder's place in the failing thread's private stack. -/
theorem ImageRejectedContinuation.other_observation {history before after state next thread control event}
    (phase : ImageRejectedContinuation output E O history state thread control (before.ms.1.view thread))
    (running : before.ths[thread]? = some (some control))
    (observed : ProcessStep imageTSO actI before [event] after) (different : thread ≠ event.1)
    (buffers : PrivateBuffers (Faeden.imageRuntimeFootprint output E state.m) before.ms.1)
    (advanced : ImageReach output E O state next)
    (head : next.m.faeden thread = state.m.faeden thread) (alive : next.lebt thread = true)
    (keeps : event.2.1 ≠ cloneReq →
      Kern.ans event.2.1 (before.ms.1.view event.1) event.2.2 (after.ms.1.view event.1) →
      GleichAuf (imageRootReads output thread) (after.ms.1.view event.1) (before.ms.1.view event.1)) :
    after.ths[thread]? = some (some control) ∧
      ImageRejectedContinuation output E O (history ++ [event]) next thread control (after.ms.1.view thread) := by
  obtain ⟨same, stable⟩ := image_view_other_observation buffers (List.getElem?_eq_some_iff.mp running).1
    observed different keeps
  have silent : [event].filter (fun event => event.1 == thread) = [] := by
    simp only [List.filter_cons, beq_eq_false_iff_ne.mpr different.symm, Bool.false_eq_true, if_false, List.filter_nil]
  exact ⟨same.trans running, phase.transport advanced head alive silent stable⟩

end Gabbro.Stage0
