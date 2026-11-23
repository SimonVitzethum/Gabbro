module

public import Stage0.Senke.Bild.Ruf.Entry.Body
public import Stage0.Senke.Bild.Ruf.Entry.Call
public import Stage0.Senke.Bild.Ruf.Entry.Return
public import Stage0.Senke.Bild.Ruf.Entry.Worker
import Stage0.Senke.Bild.Ruf.Entry.Commit
import Stage0.Senke.Bild.Ruf.ExpressionMemory
import Stage0.Senke.Anweisung.Faelle.Schleifen.Runtime.Teil1

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

/-- A certificate for the selected running slot of a registered body. -/
structure ImageRegisteredBody (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (history : List Ev) (ir : Cfg imageTSO (Res T))
    (state : FadenMaschine (declOf output.compiled.unit).mitRuhe) (thread : Nat) (control : Res T) where
  body : List (Option (Res T))
  snapshots : Nat → Option Solo
  positions : Nat → MLage (declOf output.compiled.unit).mitRuhe
  committed : Mem
  snapshot : Solo
  partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
    output E O history ir state body (ImagePendingEntry output E history state)
  related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
    ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
    state snapshots positions committed
  indices : ∀ i s, snapshots i = some s →
    (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s
  present : snapshots thread = some snapshot
  controlAt : snapshot.r = control

/-- The registered control occupies the corresponding concrete IR slot. -/
theorem ImageRegisteredBody.running {history ir state thread control}
    (body : ImageRegisteredBody output E O history ir state thread control) :
    ir.ths[thread]? = some (some control) := by
  have slot := body_slot_present body.partition.2.2.2 (body.related.zustand thread body.snapshot body.present)
  rw [body.controlAt] at slot
  exact slot

/-- The typed end boundary retains the entire live source head, including
    its original frame, argument environment and thread trace. -/
theorem ImageRegisteredBody.source_end {history ir state thread control}
    (body : ImageRegisteredBody output E O history ir state thread control)
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe}
    {issuer stack rootArgs entry available callees l Γ Λ}
    {ending : Endblock _ (vertragVon _ B.f) l Γ Λ}
    {pc : W} {memory : Mem} {view world env}
    (position : body.positions thread = MLage.atBoundary B issuer stack rootArgs entry available callees
      ending pc memory view world env) :
    ∃ log, state.m.faeden thread =
      ⟨stack, ⟨B.f, rootArgs, entry, ⟨l, Γ, Λ, env, .ende ending⟩⟩, world.spur, log⟩ := by
  have boundary := body.related.lage thread body.snapshot body.present
  have identity := (body.indices thread body.snapshot body.present).1
  have retained := body.related.amRand thread body.snapshot body.present
  rw [position] at boundary identity retained
  change issuer = thread at identity
  subst issuer
  obtain ⟨log, saved⟩ := boundary.rand.2.1
  exact ⟨log, retained.trans saved.1⟩

/-- The real host request of a registered body follows the scoped solo
    execution starting at its typed source boundary. -/
theorem ImageRegisteredBody.host_run {history ir state thread request resume}
    (body : ImageRegisteredBody output E O history ir state thread (.ask (.sys request) resume)) :
    SoloLauf (body.positions thread).start (body.positions thread).mb (.ask (.sys request) resume)
      body.snapshot.m := by
  have complete := body.related.solo thread body.snapshot body.present
  have outside : ¬ MemoryScopedControl body.snapshot.F body.snapshot.Wr body.snapshot.r := by
    rw [body.controlAt]
    intro internal
    exact Bool.noConfusion internal.1
  have executed := (complete.blocked outside).run
  rw [body.controlAt] at executed
  exact executed

/-- The exact hardware status proved at a source boundary is the status
    of the registered body's actual terminal request. -/
theorem ImageRegisteredBody.hardware_stop {history ir state thread request resume cause}
    (body : ImageRegisteredBody output E O history ir state thread (.ask (.sys request) resume))
    (failed : ImageHardwareCause O.mitRuhe output.image.passes state.m thread cause)
    (reference : @Stops ‹Kern›.withoutSyscalls (body.positions thread).start (body.positions thread).mb (hwCode cause)) :
    ImageStopMatches output O state history [(thread, request, none)] (.exit request.a1) := by
  have ⟨number, status⟩ := SoloLauf.stop_matches reference body.host_run
  have index := (body.indices thread body.snapshot body.present).1
  have alive := (body.related.lebtG thread body.snapshot body.present).1
  exact ⟨thread, request, rfl, by rw [number]; rfl, rfl,
    .inr (.inr (.inl ⟨index ▸ alive, cause, failed, status⟩))⟩

/-- The emitted zero-counter arm explains the actual exit at a named
    source budget stop, including the exact Linux request and status. -/
theorem ImageRegisteredBody.budget_stop {history ir state thread request resume dest jump pad slots scratch}
    (body : ImageRegisteredBody output E O history ir state thread (.ask (.sys request) resume))
    (spent : HaltBenannt O.mitRuhe output.image.passes state.m .budget thread)
    (goal : ImageGoalAt output E O state) :
    let position := body.positions thread
    InsAt position.mb position.start.pc 19 dest jump pad →
    position.mb.rd64 (slot position.start.fp (sx dest)) = some 0 →
    CodeAt position.mb (position.start.pc + sx jump) (stopC 111 scratch) →
    CodeFar (position.start.pc + sx jump) 3 position.start.fp slots →
    FrameOK position.mb position.start.fp slots → scratch + 8 ≤ slots → slots < 2 ^ 31 →
    Tr imageTSO actI ir [(thread, request, none)] (.exit request.a1) 1 ∧
      ImageStopMatches output O state history [(thread, request, none)] (.exit request.a1) ∧
      ImageGoalAt output E O state := by
  intro position instruction zero code separated frame room small
  let stops := @counter_budget_stop_code ‹Kern›.withoutSyscalls
  have reference := stops instruction zero code separated frame room small
  obtain ⟨number, status⟩ := SoloLauf.stop_matches reference body.host_run
  have exitNumber : request.nr.toNat = NR_EXIT_GROUP := by rw [number]; rfl
  have index := (body.indices thread body.snapshot body.present).1
  have alive := (body.related.lebtG thread body.snapshot body.present).1
  exact ⟨.exitGroup body.running rfl exitNumber,
    ⟨thread, request, rfl, exitNumber, rfl, .inr (.inr (.inr (.inr (.inr ⟨index ▸ alive, spent, status⟩))))⟩, goal⟩

/-- If an ordinary binding is followed by a request outside the
    registered private scope, the actual IR prefix has already
    completed the binding. Publish it at the exact continuation. -/
theorem ImageRegisteredBody.advance_binding {history ir state thread control}
    (matched : ImageIRState output E O history ir state)
    (body : ImageRegisteredBody output E O history ir state thread control)
    (outside : ¬ ImFuss body.snapshot)
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe} {issuer stack args entry available callees l Γ Λ τ}
    {bound : Expr (declOf output.compiled.unit).mitRuhe Γ Λ τ}
    {rest : Endblock _ (vertragVon _ B.f) l (τ :: Γ) Λ}
    {pc : W} {memory : Mem} {view world env} {code : List II} {top : Nat}
    (position : body.positions thread = MLage.atBoundary B issuer stack args entry available callees
      (.bind bound rest) pc memory view world env)
    (lowered : lowE (reserved := B.reserved) B.L bound (frei Γ B.reserved) = some (code, top))
    (frame : ∀ byte, inSlots B.fp 0 B.Ks byte → body.snapshot.Wr byte)
    (text : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * code.length → body.snapshot.F byte)
    (reads : ∀ cell : Zelle (declOf output.compiled.unit).mitRuhe, cell.da B.L → cell.carrier ∈ bound.orte →
      ∀ byte : W, cell.adr B.L ≤ byte.toNat → byte.toNat < cell.adr B.L + cell.bytes → body.snapshot.F byte)
    (agrees : OrtGleich (fun cell => cell ∈ bound.orte) world (state.m.speicher.welt world.spur))
    (free : FreiA available state.m issuer) :
    ∃ next, ImageIRState output E O history ir next ∧ ImageReach output E O state next ∧
      imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf := by
  have boundary := body.related.lage thread body.snapshot body.present
  have path := body.related.solo thread body.snapshot body.present
  rw [position] at boundary path
  have atBind : B.RandIR (.bind bound rest) pc memory world env := boundary.rand.1
  have frameReads := fun byte inside => body.related.mem.wrF thread body.snapshot body.present byte (frame byte inside)
  have blocked : ¬ MemoryScopedControl body.snapshot.F body.snapshot.Wr body.snapshot.r := by
    intro localRequest
    apply outside
    intro request resume current
    rw [current] at localRequest
    exact localRequest.2
  obtain ⟨_, splitPrefix⟩ := BodyFrame.bind_reference boundary.geometry boundary.resultOffset
    atBind lowered body.snapshot.F frameReads text reads
  rcases splitPrefix (path.blocked blocked) with request | ⟨finish, _, suffix, _, continued⟩
  · exact (outside (fun _ _ atRequest => by
      rw [atRequest] at request
      exact ⟨request.2.1, fun writes byte touched => frame byte (request.2.2 writes byte touched)⟩)).elim
  · exact matched.publish_binding body.partition body.related body.indices body.present
      position agrees free continued suffix

/-- Every live physical slot selects its actual root, prologue or
    registered body certificate in the runtime partition. -/
theorem ImageIRState.active_control {history ir state thread control}
    (matched : ImageIRState output E O history ir state)
    (running : ir.ths[thread]? = some (some control)) :
    Nonempty (ImageRegisteredBody output E O history ir state thread control) ∨
      ∃ body, ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
        output E O history ir state body (ImagePendingEntry output E history state) ∧
        body[thread]? = some none ∧
        ImagePendingEntry output E history state (ir.ms.1.view thread) thread control := by
  obtain ⟨body, partition⟩ := matched.runtime
  rcases partition.2.2.2 thread with same | ⟨pending, vacant, active, root⟩
  · have ready := same.trans running
    rcases partition.2.2.1 with ⟨empty, _⟩ | ⟨snapshots, positions, committed, related, indices⟩
    · exact (empty thread control ready).elim
    · obtain ⟨snapshot, present⟩ := related.lebend thread control ready
      exact .inl ⟨⟨body, snapshots, positions, committed, snapshot, partition, related,
        indices, present, related.zustand_eq present ready⟩⟩
  · have exactControl := Option.some.inj (Option.some.inj (active.symm.trans running))
    exact .inr ⟨body, partition, vacant, exactControl ▸ root⟩

/-- The observed host operation comes from a registered body or a root
    stub. A lowered prologue has no host operation. -/
theorem ImageIRState.host_control {history ir state after event}
    (matched : ImageIRState output E O history ir state)
    (observed : ProcessStep imageTSO actI ir [event] after) :
    ∃ resume, ir.ths[event.1]? = some (some (.ask (.sys event.2.1) resume)) ∧
      (Nonempty (ImageRegisteredBody output E O history ir state event.1 (.ask (.sys event.2.1) resume)) ∨
        ImageRootPhase output E history (ir.ms.1.view event.1) event.1 (.ask (.sys event.2.1) resume) state) := by
  obtain ⟨resume, running, _⟩ := (image_step_host_origin observed).1
  refine ⟨resume, running, ?_⟩
  rcases matched.active_control running with body | ⟨_, _, _, stub | entering⟩
  · exact .inl body
  · exact .inr stub.1
  · obtain ⟨phase⟩ := entering
    exact (IRContinuation.noHost phase.scope.running).elim

/-- Follow every quiet step after an observed negative clone reply up
    to the exact terminal request, including other threads' requests. -/
theorem ImageIRState.clone_refusal_silent {history before after state control}
    (matched : ImageIRState output E O history before state)
    (running : before.ths[0]? = some (some control))
    (refusal : output.CloneRefusal control (before.ms.1.view 0))
    (step : ProcessStep imageTSO actI before [] after)
    (targets : ∀ {issuer address expected replacement resume answer memory}, issuer ≠ 0 →
      before.ths[issuer]? = some (some (.ask (.cas address expected replacement) resume)) →
      imageTSO.ans before.ms issuer (.cas address expected replacement) answer memory →
      output.image.Y.lo ≤ address.toNat ∧ address.toNat + 8 ≤ 2 ^ 64) :
    ∃ residual, after.ths[0]? = some (some residual) ∧ output.CloneRefusal residual (after.ms.1.view 0) := by
  apply image_scoped_silent_step refusal running step rfl Emitted.CloneRefusal.transport
    Emitted.CloneRefusal.begin Emitted.CloneRefusal.answer
  · intro _ flushed
    exact matched.flush_root_reads flushed 0
  · intro _ _ _ _ _ _ different active selected answered quiet
    exact image_other_silent_answer_keeps_root different active selected answered quiet targets

/-- A different issuer's observed request leaves the remembered clone
    refusal and the parent's exact pending exit intact. -/
theorem ImageIRState.clone_refusal_other_observation {history before after state event control id extra}
    (matched : ImageIRState output E O history before state)
    (running : before.ths[0]? = some (some control))
    (refusal : output.CloneRefusal control (before.ms.1.view 0))
    (last : (history.filter (fun event => event.1 == 0)).getLast? = some (0, cloneReq, some (id, extra)))
    (observed : ProcessStep imageTSO actI before [event] after) (different : 0 ≠ event.1)
    (keeps : event.2.1 ≠ cloneReq →
      Kern.ans event.2.1 (before.ms.1.view event.1) event.2.2 (after.ms.1.view event.1) →
      GleichAuf (imageRootReads output 0) (after.ms.1.view event.1) (before.ms.1.view event.1)) :
    after.ths[0]? = some (some control) ∧ output.CloneRefusal control (after.ms.1.view 0) ∧
      ((history ++ [event]).filter (fun event => event.1 == 0)).getLast? = some (0, cloneReq, some (id, extra)) := by
  obtain ⟨_, partition⟩ := matched.runtime
  obtain ⟨same, retained⟩ := image_view_other_observation partition.1
    (List.getElem?_eq_some_iff.mp running).1 observed different keeps
  exact ⟨same.trans running, refusal.transport retained, by
    simpa only [List.filter_append, List.filter_cons, beq_eq_false_iff_ne.mpr different.symm,
      Bool.false_eq_true, ite_false, List.filter_nil, List.append_nil] using last⟩

/-- The control that exposes the actual final IR event. -/
def IRTerminalControl (events : List Ev) (ending : Ende) (thread : Nat) (control : Res T) : Prop :=
  (events = [] ∧ Runner.Mach.Res.ende control = some ending) ∨
    ∃ request resume, control = .ask (.sys request) resume ∧ request.nr.toNat = NR_EXIT_GROUP ∧
      events = [(thread, request, none)] ∧ ending = .exit request.a1

/-- If the reached source head has a named hardware stop and the
    body reference implements it, every terminal control of that
    slot is the real matching host exit. -/
theorem ImageRegisteredBody.terminal_hardware {history ir state thread control events ending cause}
    (body : ImageRegisteredBody output E O history ir state thread control)
    (terminal : IRTerminalControl events ending thread control)
    (failed : ImageHardwareCause O.mitRuhe output.image.passes state.m thread cause)
    (reference : @Stops ‹Kern›.withoutSyscalls (body.positions thread).start (body.positions thread).mb (hwCode cause)) :
    ImageStopMatches output O state history events ending := by
  rcases terminal with ⟨_, fault⟩ | ⟨request, resume, rfl, _, rfl, rfl⟩
  · obtain ⟨_, _, _, run, stop, _, _⟩ := reference
    have safe := (body.related.solo thread body.snapshot body.present).no_end_before_stop run stop
    rw [body.controlAt, fault] at safe
    cases safe
  · exact body.hardware_stop failed reference

private theorem IRContinuation.no_terminal {target : T} {memory finish : Mem} {control : Res T}
    {events : List Ev} {ending : Ende} {thread : Nat}
    (proof : IRContinuation target finish control memory) :
    ¬ IRTerminalControl events ending thread control := by
  rintro (⟨_, stopped⟩ | ⟨request, resume, rfl, _, _, _⟩)
  · cases control with
    | next | ask => cases stopped
    | fault | unk => exact proof
  · exact IRContinuation.noHost proof

/-- The last process step identifies its exact issuing slot. The
    installed prologue always has a remaining host-free continuation,
    so the terminal case must come from a stub or a registered body. -/
theorem ImageIRState.terminal_control {history ir state events ending}
    (matched : ImageIRState output E O history ir state)
    (terminal : Tr imageTSO actI ir events ending 1) (stopped : ending ≠ .lauf) :
    ∃ thread control, ir.ths[thread]? = some (some control) ∧
      IRTerminalControl events ending thread control ∧
      (Nonempty (ImageRegisteredBody output E O history ir state thread control) ∨
        ImageRootPhase output E history (ir.ms.1.view thread) thread control state) := by
  have located : ∃ thread control, ir.ths[thread]? = some (some control) ∧
      IRTerminalControl events ending thread control := by
    rcases image_ir_terminal_step terminal stopped with ⟨quiet, thread, control, active, ended⟩ |
      ⟨thread, request, resume, active, number, event, status⟩
    · exact ⟨thread, control, active, .inl ⟨quiet, ended⟩⟩
    · exact ⟨thread, .ask (.sys request) resume, active, .inr ⟨request, resume, rfl, number, event, status⟩⟩
  obtain ⟨thread, control, active, ready⟩ := located
  refine ⟨thread, control, active, ready, ?_⟩
  rcases matched.active_control active with registered | ⟨_, _, _, pending⟩
  · exact .inl registered
  · rcases pending with stub | prologue
    · exact .inr stub.1
    · obtain ⟨phase⟩ := prologue
      exact (IRContinuation.no_terminal phase.scope.running ready).elim

/-- The remaining quiet steps have the exact real IR arguments needed
    by the source-backed rules for startup and shared operations. -/
inductive ImageQuietBoundary (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (history : List Ev) (before : Cfg imageTSO (Res T)) (state : FadenMaschine (declOf output.compiled.unit).mitRuhe) :
    Cfg imageTSO (Res T) → Prop where
  | stubDecode {thread pointer body}
      (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
        output E O history before state body (ImagePendingEntry output E history state))
      (vacant : body[thread]? = some none) (running : before.ths[thread]? = some (some (.next pointer)))
      (phase : ImageRootPhase output E history (before.ms.1.view thread) thread (.next pointer) state)
      (outside : ¬ ImageRootInstruction output thread pointer) :
      ImageQuietBoundary output E O history before state
        ⟨before.ms, before.ths.set thread (some (IR.step pointer))⟩
  | stubMemory {thread request resume answer memory body}
      (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
        output E O history before state body (ImagePendingEntry output E history state))
      (vacant : body[thread]? = some none) (running : before.ths[thread]? = some (some (.ask request resume)))
      (phase : ImageRootPhase output E history (before.ms.1.view thread) thread (.ask request resume) state)
      (ordinary : ReadOrStore request)
      (answered : imageTSO.ans before.ms thread request answer memory) :
      ImageQuietBoundary output E O history before state ⟨memory, before.ths.set thread (some (resume answer))⟩
  | bodyMemory {thread request resume answer memory}
      (body : ImageRegisteredBody output E O history before state thread (.ask request resume))
      (outside : ¬ ImFuss body.snapshot)
      (ordinary : ReadOrStore request)
      (answered : imageTSO.ans before.ms thread request answer memory) :
      ImageQuietBoundary output E O history before state ⟨memory, before.ths.set thread (some (resume answer))⟩
  | compareAndSwap {thread address expected replacement resume answer memory}
      (running : before.ths[thread]? = some (some (.ask (.cas address expected replacement) resume)))
      (answered : imageTSO.ans before.ms thread (.cas address expected replacement) answer memory) :
      ImageQuietBoundary output E O history before state ⟨memory, before.ths.set thread (some (resume answer))⟩
  | floating {thread kind left right resume answer memory}
      (running : before.ths[thread]? = some (some (.ask (.fp kind left right) resume)))
      (answered : imageTSO.ans before.ms thread (.fp kind left right) answer memory) :
      ImageQuietBoundary output E O history before state ⟨memory, before.ths.set thread (some (resume answer))⟩

/-- The mapped loader consumes the exact frame word and installs main's
    first stub. No buffer or source step is needed for its answer. -/
theorem ImageIRState.loader_answer {history before state thread request resume answer memory body}
    (matched : ImageIRState output E O history before state) (unit : ImageModelUnit output E)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingEntry output E history state))
    (vacant : body[thread]? = some none)
    (running : before.ths[thread]? = some (some (.ask request resume)))
    (entry : thread = 0) (loader : Res.ask request resume = t4)
    (initial : state = imageSourceStart E)
    (payload : BytesAt (before.ms.1.view thread) Runner.Prog.IMG output.bytes)
    (answered : imageTSO.ans before.ms thread request answer memory) :
    ImageIRState output E O history ⟨memory, before.ths.set thread (some (resume answer))⟩ state := by
  subst thread
  subst state
  change Res.ask request resume = .ask (.rd 8 (BitVec.ofNat 64 Runner.Prog.IMG))
    (fun reply => opt reply fun words => .next ⟨BitVec.ofNat 64 Runner.Prog.IMG + 16, words.1⟩) at loader
  obtain ⟨rfl, rfl⟩ := Res.ask.inj loader
  obtain ⟨same, extra, read⟩ := answered.1
  subst memory
  have frame := output.loader_frame payload
  have encoded : answer = some (BitVec.ofNat 64 output.image.fp0, extra) := by
    simpa only [rdN, frame, Option.map_some] using read
  rw [encoded] at answered ⊢
  let pointer : T := ⟨BitVec.ofNat 64 codeBase, BitVec.ofNat 64 output.image.fp0⟩
  have step : ProcessStep imageTSO actI before [] ⟨before.ms, before.ths.set 0 (some (.next pointer))⟩ :=
    .ask running rfl rfl answered rfl
  have root : ImageRootPhase output E history (before.ms.1.view 0) 0 (.next pointer) (imageSourceStart E) :=
    output.main_root_phase unit payload
  exact matched.stutter (.ofStep step) rfl ⟨body, partition.advance_pending vacant rfl
    (.inl ⟨root, RootEntrySource.initial E 0⟩) (fun _ _ => rfl) partition.1 id (fun related _ => ⟨_, related⟩)⟩

private theorem ImageIRState.dispatch_memory {history before state thread request resume answer memory}
    (matched : ImageIRState output E O history before state)
    (unit : ImageModelUnit output E)
    (running : before.ths[thread]? = some (some (.ask request resume)))
    (ordinary : ReadOrStore request)
    (answered : imageTSO.ans before.ms thread request answer memory) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    ImageIRState output E O history after state ∨ ImageQuietBoundary output E O history before state after := by
  classical
  rcases matched.private_answer running ordinary answered with advanced |
    ⟨body, partition, vacant, stub⟩ | ⟨body, snapshots, positions, committed, snapshot, partition,
      related, indices, present, control, outside⟩
  · exact .inl advanced.2
  · obtain ⟨stub, source⟩ := stub
    rcases stub with ⟨entry, loader, initial, payload⟩ | past
    · exact .inl (matched.loader_answer unit partition vacant running entry loader initial payload answered)
    · cases request with
      | rd width address =>
        by_cases localRead : (thread ≠ 0 ∨ Res.ask (.rd width address) resume ≠ t4) ∧
            (∀ byte, byteWindow (readWidth width) address byte → imageRootReads output thread byte)
        · exact .inl (matched.read_stub partition vacant running (.inr past) source localRead.1 localRead.2 answered).2
        · exact .inr (.stubMemory partition vacant running (.inr past) ordinary answered)
      | wr address value =>
        let frame := BitVec.ofNat 64 (output.image.fp0 + 8 * (output.image.Ks * thread))
        by_cases recorded : ∃ (index : Nat) (next : T),
            address = slot frame (BitVec.ofNat 64 index) ∧
            resume = (fun reply => opt reply fun _ => .next next) ∧
            index < output.image.Ks ∧ ImageRootInstruction output thread next ∧
            (∀ root, E.starts[thread]? = some root →
              ∀ i, i < (encodeEnv output.image.Y root.2).length → index ≠ FB + FB + i)
        · obtain ⟨index, next, rfl, rfl, inside, successor, apart⟩ := recorded
          have phase : ImageRootPhase output E history (before.ms.1.view thread) thread
              (wr64 (slot frame (BitVec.ofNat 64 index)) value next) state := .inr past
          have declared := phase.thread_bound unit
          have stored := (ImageRootPhase.store declared inside successor apart phase answered).1
          simp only [stored, opt_some]
          exact .inl (matched.write_stub partition vacant source declared inside
            successor apart running phase answered).2
        · exact .inr (.stubMemory partition vacant running (.inr past) ordinary answered)
      | cas | sys | fp => cases ordinary
  · exact .inr (.bodyMemory ⟨body, snapshots, positions, committed, snapshot, partition,
      related, indices, present, control⟩ outside ordinary answered)

private theorem ImageIRState.dispatch_floating {history before state thread kind left right resume answer memory}
    (matched : ImageIRState output E O history before state) (hardware : RootNativeFloat.Hardware)
    (running : before.ths[thread]? = some (some (.ask (.fp kind left right) resume)))
    (answered : imageTSO.ans before.ms thread (.fp kind left right) answer memory) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    ImageIRState output E O history after state ∨ ImageQuietBoundary output E O history before state after := by
  classical
  letI : RootNativeFloat.Hardware := hardware
  rcases matched.active_control running with registered | ⟨body, partition, vacant, pending⟩
  · exact .inr (.floating running answered)
  rcases pending with stub | entering
  · exact .inr (.floating running answered)
  obtain ⟨phase⟩ := entering
  by_cases model : (∃ word, nativeFP kind left right = .word word) ∨
      ∃ value, nativeFP kind left right = .f64 value ∧ value.hwIsNaN = false
  · exact .inl (matched.prologue_native_answer partition vacant running phase
      (fun _ _ => nativePrologue_reply_unique model) answered).2
  · exact .inr (.floating running answered)

/-- Dispatch a real quiet microstep. Store-buffer drains, private
    memory answers and decoding in admitted code preserve the current
    source. Other steps expose the exact boundary that needs a GX rule. -/
theorem ImageIRState.dispatch_quiet {history before after state}
    (matched : ImageIRState output E O history before state)
    (unit : ImageModelUnit output E) (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) (gates : TorOK output.image.Y O) (visible : SichtOK O)
    {memory : imageTSO.St} (loaded : LoadedIRImage output memory)
    (step : ProcessStep imageTSO actI before [] after) :
    ImageIRState output E O history after state ∨ ImageQuietBoundary output E O history before state after := by
  classical
  suffices cover : ∀ {events}, ProcessStep imageTSO actI before events after → events = [] →
      ImageIRState output E O history after state ∨ ImageQuietBoundary output E O history before state after
    from cover step rfl
  intro events transition silent
  cases transition with
  | tau flushed => exact .inl (matched.flush unit hardware accepted duties flushed).2
  | priv running action =>
    rename_i thread control next
    cases control with
    | next pointer =>
      cases action
      rcases matched.decode_body_or_prologue unit hardware accepted duties gates visible loaded running with
        advanced | ⟨body, partition, vacant, stub⟩
      · exact .inl advanced.2
      · obtain ⟨stub, inputs⟩ := stub
        by_cases entry : ∃ site : ImageStartSite output, output.startSiteAt thread = some site ∧ pointer = site.entry
        · obtain ⟨site, found, rfl⟩ := entry
          obtain ⟨sameThread, declared⟩ := unit.start_site_declared found
          subst thread
          exact .inl (matched.decode_start_stub unit hardware accepted duties site declared partition
            vacant inputs.head (inputs.contracts declared) running stub).2
        · by_cases startup : ImageRootInstruction output thread pointer
          · exact .inl (matched.decode_stub partition vacant running stub inputs startup).2
          · exact .inr (.stubDecode partition vacant running stub startup)
    | ask | fault | unk => cases action
  | ask running action ordinary answered continued =>
    rename_i thread control next request resume answer finalMemory
    cases control with
    | next | fault | unk => cases action
    | ask operation continuation =>
      cases action
      cases continued
      cases request with
      | rd | wr => exact matched.dispatch_memory unit running trivial answered
      | cas => exact .inr (.compareAndSwap running answered)
      | fp => exact matched.dispatch_floating hardware running answered
      | sys => cases silent
  | exit | cloneNo | clone => cases silent

end Gabbro.Stage0
