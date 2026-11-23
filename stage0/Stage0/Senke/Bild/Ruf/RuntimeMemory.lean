module

public import Stage0.Senke.Bild.Ruf.BodyMemory
public import Stage0.Senke.Bild.Ruf.RootExit
import Stage0.Senke.Ausdruck.Aggregat.Werte.NativeFloat
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

/-- All pending stores that touch a declared stack belong to its slot.
    An unallocated stack consequently has no pending store at all. -/
theorem ImageIRState.stack_buffer_owner {history ir state}
    (matched : ImageIRState output E O history ir state) {thread owner : Nat}
    {store : W × W} (pending : store ∈ ir.ms.1.buf owner)
    {byte : W} (touched : fenster store.1 byte) (stack : imageStackFootprint output thread byte) :
    owner = thread := by
  obtain ⟨_, partition⟩ := matched.runtime
  exact ((partition.1 owner store pending byte touched).2 thread (.inl (.inl stack))).symm

theorem ImageIRState.unallocated_stack_not_buffered {history ir state}
    (matched : ImageIRState output E O history ir state) {thread owner : Nat}
    (vacant : ir.ths.length ≤ thread) {store : W × W} (pending : store ∈ ir.ms.1.buf owner)
    {byte : W} (stack : imageStackFootprint output thread byte) : ¬ fenster store.1 byte := by
  intro touched
  have ownerAt := matched.stack_buffer_owner pending touched stack
  rw [ownerAt, matched.allocatedBuffers thread vacant] at pending
  exact List.not_mem_nil pending

/-- Actual steps preserve an unallocated declared worker frame.
    Only direct host and CAS effects need their checked address scope. -/
theorem ImageIRState.step_keeps_dormant_stack {history ir state after events}
    (matched : ImageIRState output E O history ir state) {worker : Nat}
    (vacant : ir.ths.length ≤ worker)
    (step : ProcessStep imageTSO actI ir events after)
    (effects : ∀ {thread request resume reply memory},
      ir.ths[thread]? = some (some (.ask request resume)) →
      imageTSO.ans ir.ms thread request reply memory →
      match request with
      | .sys _ => GleichAuf (imageStackFootprint output worker) ir.ms.1.m memory.1.m
      | .cas address .. => ∀ byte, imageStackFootprint output worker byte → ¬ fenster address byte
      | _ => True) :
    GleichAuf (imageStackFootprint output worker) ir.ms.1.m after.ms.1.m :=
  matched.allocatedBuffers.step_preserves_unallocated_frame
    (fun _ _ pending _ touched stack => matched.stack_buffer_owner pending touched stack)
    effects step vacant

private theorem prologue_entry_ne_body {memory : Mem}
    {fn : (declOf output.compiled.unit).Fn}
    (prologue : FunctionIRPrologue output memory fn) (fp : W) :
    prologue.entry fp ≠ prologue.bodyEntry fp := by
  have nonempty : 0 < prologue.prefixCode.length := by
    rw [prologue.assembled]
    simp only [guardC, List.length_append, List.length_cons, List.length_nil]
    omega
  have codeBound := prologue.beforeStacks
  rw [List.length_append, Nat.mul_add] at codeBound
  obtain ⟨stackBound, addressSpace⟩ := output.stackReservation_bounds
  have entryFits : output.image.A fn < 2 ^ 64 := by omega
  have amountFits : 16 * prologue.prefixCode.length < 2 ^ 64 := by omega
  have bodyFits : output.image.A fn + 16 * prologue.prefixCode.length < 2 ^ 64 := by omega
  intro equal
  have addresses := congrArg (fun pointer : T => pointer.pc.toNat) equal
  simp only [FunctionIRPrologue.entry, FunctionIRPrologue.bodyEntry, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt entryFits, Nat.mod_eq_of_lt amountFits, Nat.mod_eq_of_lt bodyFits] at addresses
  omega

/-- At the emitted function entry, replace the startup stub's slot
    certificate by the prologue certificate for the same actual state.
    This leaves all other pending roots and registered bodies intact. -/
theorem ImageIRState.install_prologue {history ir state body thread}
    (unit : ImageModelUnit output E) (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E)
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingRoot output E history state))
    (vacant : body[thread]? = some none)
    (root : Σ f : (declOf output.compiled.unit).Fn, Env _ ((declOf output.compiled.unit).params f))
    (declared : E.starts[thread]? = some root)
    (unentered : state.m.faeden thread = (imageSourceStart E).m.faeden thread)
    (initial : RootContractsAtStart E root.1 state.m.speicher) :
    let memory := ir.ms.1.view thread
    let frame := imagePrologueFrame output thread
    let pointer : T := ⟨BitVec.ofNat 64 (output.image.A root.1), frame⟩
    ir.ths[thread]? = some (some (.next pointer)) →
    BytesAt memory codeBase (output.image.code.flatMap encII) →
    FrameOK memory frame (output.image.Ks - FB) →
    EnvAt output.image.Y memory frame root.2 →
    memory.rd64 (slot frame (BitVec.ofNat 64 2)) = some (BitVec.ofNat 64 output.image.depth) →
    ∃ phase : ImageProloguePhase output E thread (.next pointer) memory state,
      phase.root = root ∧ phase.header =
        (fun index => memory.rd64 (slot frame (BitVec.ofNat 64 index.val))) ∧
      let after : Cfg imageTSO (Res T) := ⟨ir.ms, ir.ths.set thread (some (IR.step pointer))⟩
      ProcessStep imageTSO actI ir [] after ∧ ImageIRState output E O history after state := by
  intro memory frame pointer running code room args depth
  have alive := (matched.slots.1 thread).2 (List.getElem?_eq_some_iff.mp running).1
  obtain ⟨phase, sameRoot, header, _⟩ := partition.at_prologue_entry unit hardware accepted duties
    vacant root declared alive unentered initial (fun byte _ => GleichAt.refl _ byte) code room args depth
  refine ⟨phase, sameRoot, header, ?_⟩
  rcases phase.decode with boundary | next
  · have entry : pointer = phase.lowered.entry frame := by
      simp only [pointer, FunctionIRPrologue.entry, sameRoot]
    exact (prologue_entry_ne_body phase.lowered frame (entry.symm.trans boundary.1)).elim
  · have step : ProcessStep imageTSO actI ir []
        ⟨ir.ms, ir.ths.set thread (some (IR.step pointer))⟩ := .priv running rfl
    exact ⟨step, matched.stutter (.ofStep step) rfl ⟨body,
      partition.advance_pending vacant rfl (.inr next) (fun _ _ => rfl) partition.1 id
        (fun related _ => ⟨_, related⟩)⟩⟩

/-- Advance a read or store in its solo scope.
    For a request outside that scope, expose its registered position. -/
theorem ImageIRState.private_answer {history before state thread request resume answer memory}
    (matched : ImageIRState output E O history before state)
    (running : before.ths[thread]? = some (some (.ask request resume)))
    (ordinary : ReadOrStore request)
    (answered : imageTSO.ans before.ms thread request answer memory) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    (ProcessStep imageTSO actI before [] after ∧ ImageIRState output E O history after state) ∨
    (∃ body, ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingRoot output E history state) ∧
      body[thread]? = some none ∧
      ImageRootPhase output E history (before.ms.1.view thread) thread (.ask request resume) state) ∨
    ∃ body snapshots positions committed solo,
      let footprint := Faeden.imageRuntimeFootprint output E state.m
      ImageRuntimePartition footprint output E O history before state body (ImagePendingRoot output E history state) ∧
      MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
        ⟨(projectSCState footprint before.ms).1, body⟩ state snapshots positions committed ∧
      (∀ j s, snapshots j = some s → (positions j).thr = j ∧ SoloFootprint footprint j s) ∧
      snapshots thread = some solo ∧ solo.r = .ask request resume ∧ ¬ ImFuss solo := by
  classical
  intro after
  have committed : memory.1.m = before.ms.1.m := by
    cases request with
    | rd width address => rw [answered.1.1]
    | wr address word =>
      rcases answered.1 with ⟨_, _, denied⟩ | ⟨_, _, queued⟩
      · rw [denied]
      · rw [queued]
        rfl
    | cas | fp | sys => cases ordinary
  obtain ⟨body, partition⟩ := matched.runtime
  have roots := partition.2.2.2
  rcases roots thread with same | ⟨control, vacant, active, phase⟩
  · have ready := same.trans running
    rcases partition.2.2.1 with ⟨empty, _⟩ | ⟨snapshots, positions, initial, related, indices⟩
    · exact (empty thread _ ready).elim
    · obtain ⟨solo, present⟩ := related.lebend thread _ ready
      have exactControl := Option.some.inj (Option.some.inj ((related.zustand thread solo present).symm.trans ready))
      by_cases scope : ImFuss solo
      · have blind := (related.solo thread solo present).blind
        obtain ⟨step, retained⟩ :=
          image_body_read_store partition.1 partition.2.1 related indices roots present scope blind
            exactControl (by cases request <;> exact ordinary) answered
        exact .inl ⟨step, matched.stutter (.ofStep step) committed ⟨_, retained⟩⟩
      · exact .inr (.inr ⟨body, snapshots, positions, initial, solo, partition, related,
          indices, present, exactControl, scope⟩)
  · have exactControl := Option.some.inj (Option.some.inj (active.symm.trans running))
    subst control
    rcases phase with stub | entering
    · exact .inr (.inl ⟨body, partition, vacant, stub⟩)
    · obtain ⟨prologue⟩ := entering
      suffices next : ProcessStep imageTSO actI before [] after ∧
          ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m) output E O history after state body
            (ImagePendingRoot output E history state) from
        .inl ⟨next.1, matched.stutter (.ofStep next.1) committed ⟨body, next.2⟩⟩
      cases request with
      | rd width addr =>
        exact partition.prologue_read_answer vacant running prologue
          (fun _ _ _ _ _ impossible => by cases impossible) rfl answered
      | wr addr word =>
        exact partition.prologue_store
          (fun _ _ owned => Faeden.imageRuntimeFootprint_placed output.layout_checked.1.withIdle owned)
          (fun _ stack => .inl (.inl stack)) vacant running prologue answered
      | fp | cas | sys => cases ordinary

/-- Native words and binary64 values other than NaNs have a determined
    encoding in the active function prologue. -/
theorem nativePrologue_reply_unique [RootNativeFloat.Hardware] {kind : NativeFPOp} {left right : W}
    (model : (∃ word, nativeFP kind left right = .word word) ∨
      ∃ value, nativeFP kind left right = .f64 value ∧ value.hwIsNaN = false)
    {first second : W} (fst : NativeFPEval kind left right first) (snd : NativeFPEval kind left right second) :
    first = second := by
  rcases model with ⟨word, exactWord⟩ | ⟨value, exactValue, defined⟩
  · simp only [NativeFPEval, exactWord, NativeFPValue.Matches] at fst snd
    exact fst.trans snd.symm
  · simp only [NativeFPEval, exactValue, NativeFPValue.Matches] at fst snd
    exact (nativeFloat_word_eq_nonNaN defined fst).trans (nativeFloat_word_eq_nonNaN defined snd).symm

/-- The actual native reply preserves the prologue whenever its
    validated continuation is insensitive to the choice of answer. -/
theorem ImageIRState.prologue_native_answer
    {history before state body thread kind left right resume answer memory}
    (matched : ImageIRState output E O history before state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingRoot output E history state))
    (vacant : body[thread]? = some none)
    (running : before.ths[thread]? = some (some (.ask (.fp kind left right) resume)))
    (phase : ImageProloguePhase output E thread (.ask (.fp kind left right) resume) (before.ms.1.view thread) state)
    (determined : ∀ fst snd, NativeFPEval kind left right fst → NativeFPEval kind left right snd → fst = snd)
    (answered : imageTSO.ans before.ms thread (.fp kind left right) answer memory) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    ProcessStep imageTSO actI before [] after ∧ ImageIRState output E O history after state := by
  have unique (op : NativeFPOp) (a b first second : W)
      (same : Op.fp kind left right = .fp op a b)
      (hfirst : NativeFPEval op a b first) (hsecond : NativeFPEval op a b second) : first = second := by
    cases same
    exact determined first second hfirst hsecond
  obtain ⟨step, retained⟩ := partition.prologue_read_answer vacant running phase unique rfl answered
  have committed : memory.1.m = before.ms.1.m := congrArg (fun st : imageTSO.St => st.1.m) answered.1.1
  exact ⟨step, matched.stutter (.ofStep step) committed ⟨body, retained⟩⟩

/-- Starting an installed stub instruction preserves the runtime relation. -/
theorem ImageIRState.decode_stub {history before state body thread pointer}
    (matched : ImageIRState output E O history before state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingRoot output E history state))
    (pending : body[thread]? = some none)
    (running : before.ths[thread]? = some (some (.next pointer)))
    (phase : ImageRootPhase output E history (before.ms.1.view thread) thread (.next pointer) state)
    (site : ImageRootInstruction output thread pointer) :
    let after : Cfg imageTSO (Res T) := ⟨before.ms, before.ths.set thread (some (IR.step pointer))⟩
    ProcessStep imageTSO actI before [] after ∧ ImageIRState output E O history after state := by
  obtain ⟨step, next⟩ := image_pending_root_begin partition pending running phase (fun h => .inl h) site
  exact ⟨step, matched.stutter (.ofStep step) rfl ⟨body, next⟩⟩

/-- The actual response to a scoped load in a stub preserves the runtime relation. -/
theorem ImageIRState.read_stub {history before state body thread width address resume answer memory}
    (matched : ImageIRState output E O history before state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingRoot output E history state))
    (pending : body[thread]? = some none)
    (running : before.ths[thread]? = some (some (.ask (.rd width address) resume)))
    (phase : ImageRootPhase output E history (before.ms.1.view thread) thread (.ask (.rd width address) resume) state)
    (pastLoader : thread ≠ 0 ∨ Res.ask (.rd width address) resume ≠ Runner.Beweis.t4)
    (scope : ∀ byte, byteWindow (readWidth width) address byte → imageRootReads output thread byte)
    (answered : imageTSO.ans before.ms thread (.rd width address) answer memory) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    ProcessStep imageTSO actI before [] after ∧ ImageIRState output E O history after state := by
  obtain ⟨step, next⟩ :=
    image_pending_root_read partition pending running phase (fun h => .inl h) pastLoader scope answered
  have committed : memory.1.m = before.ms.1.m := congrArg (fun st : imageTSO.St => st.1.m) answered.1.1
  exact ⟨step, matched.stutter (.ofStep step) committed ⟨body, next⟩⟩

/-- A private stub store keeps the serialized arguments and all other runtime phases. -/
theorem ImageIRState.write_stub {history before state body thread index next word answer memory}
    (matched : ImageIRState output E O history before state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingRoot output E history state))
    (pending : body[thread]? = some none)
    (declared : thread ≤ output.starts.length) (inside : index < output.image.Ks)
    (successor : ImageRootInstruction output thread next)
    (apart : ∀ start, E.starts[thread]? = some start →
      ∀ n, n < (encodeEnv output.image.Y start.2).length → index ≠ FB + FB + n) :
    let fp := BitVec.ofNat 64 (output.image.fp0 + 8 * (output.image.Ks * thread))
    let address := slot fp (BitVec.ofNat 64 index)
    before.ths[thread]? = some (some (wr64 address word next)) →
    ImageRootPhase output E history (before.ms.1.view thread) thread (wr64 address word next) state →
    imageTSO.ans before.ms thread (.wr address word) answer memory →
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (.next next))⟩
    ProcessStep imageTSO actI before [] after ∧ ImageIRState output E O history after state := by
  intro fp address running phase answered after
  obtain ⟨step, retained⟩ := image_pending_root_store partition
    (fun _ _ owned => Faeden.imageRuntimeFootprint_placed output.layout_checked.1.withIdle owned)
    (fun _ stack => .inl (.inl stack)) pending declared inside successor (fun h => .inl h)
    apart running phase answered
  have committed : memory.1.m = before.ms.1.m := by
    rcases answered.1 with ⟨_, _, denied⟩ | ⟨_, _, queued⟩
    · rw [denied]
    · rw [queued]
      rfl
  exact ⟨step, matched.stutter (.ofStep step) committed ⟨body, retained⟩⟩

/-- A refused startup clone records the observed host reply while the
    GX machine and both the prologue and body snapshots stay in place. -/
theorem ImageIRState.refused_clone {history before after state body parent child id extra}
    (matched : ImageIRState output E O history before state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingRoot output E history state))
    (pending : body[0]? = some none)
    (site : ImageRootInstruction output 0 parent)
    (waiting : before.ths[0]? = some (some (.ask (.sys cloneReq) fun answer =>
      opt answer fun pair => if pair.1 = 0 then .next child else ret1 parent pair.1)))
    (parentPhase : ImageRootPhase output E history (before.ms.1.view 0) 0
      (.ask (.sys cloneReq) fun answer =>
        opt answer fun pair => if pair.1 = 0 then .next child else ret1 parent pair.1) state)
    (refused : id.toInt < 0)
    (observed : ProcessStep imageTSO actI before [(0, cloneReq, some (id, extra))] after) :
    ImageIRState output E O (history ++ [(0, cloneReq, some (id, extra))]) after state ∧
      ImageObservation output E O state state after (0, cloneReq, some (id, extra)) := by
  have transport {m thread r} (other : thread ≠ 0) (prior : ImagePendingRoot output E history state m thread r) :
      ImagePendingRoot output E (history ++ [(0, cloneReq, some (id, extra))]) state m thread r := by
    rcases prior with stub | prologue
    · exact .inl (stub.advance_source (fun _ _ initial => initial) rfl)
    · exact .inr prologue
  obtain ⟨slots, trace, effect, runtime⟩ := image_refused_worker
    (phaseAt := fun events m thread r => ImagePendingRoot output E events state m thread r)
    partition matched.slots matched.foreignTrace
    pending site waiting parentPhase (fun h => .inl h) transport refused observed
  have exactAfter : after = ⟨before.ms, before.ths.set 0 (some (ret1 parent id))⟩ := by
    simpa only [ite_eq_right (not_lt_of_ge refused.le), List.append_nil] using (image_clone_response waiting observed).2
  have memory : after.ms.1.m = before.ms.1.m := congrArg (fun machine => machine.ms.1.m) exactAfter
  exact ⟨⟨slots, trace, ⟨body, runtime⟩, memory.symm ▸ matched.locks, matched.ready,
    matched.allocatedBuffers.step observed⟩, effect⟩

/-- The successful parent continuation ends at the next installed
    startup slot, with writes confined to main's private stack. -/
def Emitted.AcceptedCloneContinuation (output : Emitted src reserve options) (index : Nat)
    (control : Res T) (memory : Mem) : Prop :=
  ∃ finish, Nonempty (ScopedIRMemoryContinuation (imageRootReads output 0) (imageStackFootprint output 0)
    ⟨BitVec.ofNat 64 (codeBase + 16 * (10 * (index + 1))), BitVec.ofNat 64 output.image.fp0⟩
    finish control memory)

private theorem Emitted.accepted_clone_continuation (output : Emitted src reserve options)
    {index : Nat} {actual : Mem} {id : W} (declared : index < output.starts.length) (positive : 0 < id.toInt)
    (code : BytesAt actual codeBase (output.image.code.flatMap encII))
    (frame : FrameOK actual (BitVec.ofNat 64 output.image.fp0) output.image.Ks) :
    let parent : T := ⟨BitVec.ofNat 64 (codeBase + 16 * (10 * index + 2)), BitVec.ofNat 64 output.image.fp0⟩
    output.AcceptedCloneContinuation index (ret1 parent id) actual := by
  intro parent
  obtain ⟨store, finish, guard⟩ := output.clone_accepted_reference declared positive code frame
  have parentAddress : (⟨BitVec.ofNat 64 (codeBase + 16 * (10 * index)) + BitVec.ofNat 64 (16 * 2),
      BitVec.ofNat 64 output.image.fp0⟩ : T) = parent := by
    dsimp only [parent]
    rw [← BitVec.ofNat_add, Nat.mul_add, Nat.add_assoc]
  rw [parentAddress] at store guard
  exact ⟨finish, ⟨ScopedIRMemoryContinuation.of_mask (fun _ hit => .inl hit) (blind_ret1 parent id)
    (IRMemoryContinuation.of_instruction store guard)⟩⟩

/-- A successful startup clone adds the declared GX root and keeps the
    pending prologues, body snapshots and lock state of existing threads. -/
theorem ImageIRState.activate_worker {initial : imageTSO.St} (loaded : LoadedIRImage output initial)
    (unit : ImageModelUnit output E)
    (hardware : HardwareAnnahmenHw O E.Q)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) {history count index before after state id extra body}
    {root : Σ f : (declOf output.compiled.unit).Fn, Env _ ((declOf output.compiled.unit).params f)}
    (declared : output.starts[index]? = some root)
    (order : before.ths.length = index + 1)
    (path : ProcessPrefix imageTSO actI (output.irEntry initial) history count before)
    (reached : ImageReach output E O (imageSourceStart E) state)
    (buffers : ∀ {first : Cfg imageTSO (Res T)} {earlier : List Ev} {steps : Nat},
      ProcessPrefix imageTSO actI (output.irEntry initial) earlier steps first →
      ∀ owner store, store ∈ first.ms.1.buf owner → ∀ byte,
        fenster store.1 byte → imageStackFootprint output (index + 1) byte → owner = index + 1)
    (effects : ∀ {first : Cfg imageTSO (Res T)} {earlier : List Ev} {steps : Nat},
      ProcessPrefix imageTSO actI (output.irEntry initial) earlier steps first →
      first.ths.length ≤ index + 1 →
      ∀ {thread request resume reply memory}, first.ths[thread]? = some (some (.ask request resume)) →
      imageTSO.ans first.ms thread request reply memory →
      match request with
      | .sys _ => GleichAuf (imageStackFootprint output (index + 1)) first.ms.1.m memory.1.m
      | .cas address .. => ∀ byte, imageStackFootprint output (index + 1) byte → ¬ fenster address byte
      | _ => True)
    (code : BytesAt before.ms.1.m codeBase (output.image.code.flatMap encII))
    (matched : ImageIRState output E O history before state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingRoot output E history state))
    (entrySlot : body[0]? = some none) (parentReady : state.wartet 0 = [])
    (observed : ProcessStep imageTSO actI before [(0, cloneReq, some (id, extra))] after)
    (positive : 0 < id.toInt)
    (startup : ∃ seen resume, before.ths[0]? = some (some (.ask (.sys seen) resume)) ∧
      output.SpawnPrefix index (.ask (.sys seen) resume) (before.ms.1.view 0)) :
    ∃ next, ImageIRState output E O (history ++ [(0, cloneReq, some (id, extra))]) after next ∧
      ImageReach output E O state next ∧ ImageObservation output E O state next after (0, cloneReq, some (id, extra)) ∧
      RootContractsAtStart E root.1 next.m.speicher ∧
      ∃ control, after.ths[0]? = some (some control) ∧
        output.AcceptedCloneContinuation index control (after.ms.1.view 0) := by
  have parent (resume : Ans → Res T)
      (phase : ImagePendingRoot output E history state (before.ms.1.view 0) 0 (.ask (.sys cloneReq) resume)) :
      ImageRootPhase output E history (before.ms.1.view 0) 0 (.ask (.sys cloneReq) resume) state := by
    rcases phase with stub | entering
    · exact stub
    · obtain ⟨prologue⟩ := entering
      exact (IRContinuation.noHost prologue.scope.running).elim
  have transport {events next m thread r} (other : thread ≠ 0) (same : next.m = state.m)
      (alive : next.lebt thread = true) (prior : ImagePendingRoot output E history state m thread r) :
      ImagePendingRoot output E (history ++ events) next m thread r := by
    have head := congrArg (fun machine => machine.faeden thread) same
    rcases prior with stub | entering
    · exact .inl (stub.advance_source (fun zero _ _ => (other zero).elim) head)
    · obtain ⟨prologue⟩ := entering
      exact .inr ⟨prologue.transport (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) alive head⟩
  obtain ⟨next, machine, memory, ready, reach, slots, trace, effect, runtime⟩ := loaded.activate_worker
    (phaseAt := fun events source m thread r => ImagePendingRoot output E events source m thread r)
    unit declared order path reached buffers (by
      intro first earlier steps run bound thread request resume reply memory waiting answered
      cases request <;> exact effects run bound waiting answered) code partition matched.slots matched.foreignTrace
    entrySlot parent (fun h => .inl h) transport parentReady observed positive startup
  have dormant : state.lebt (index + 1) = false :=
    Bool.eq_false_iff.mpr (fun live => (Nat.lt_irrefl _) (order ▸ (matched.slots.1 _).mp live))
  have sourceRoot : E.starts[index + 1]? = some root := by rw [unit.starts]; exact declared
  refine ⟨next, ⟨slots, trace, ?_, ?_, ready.symm ▸ matched.ready,
    matched.allocatedBuffers.step observed⟩, reach, effect, ?_, ?_⟩
  · refine ⟨body ++ [none], ?_⟩
    rw [show Faeden.imageRuntimeFootprint output E next.m = Faeden.imageRuntimeFootprint output E state.m
      from congrArg (Faeden.imageRuntimeFootprint output E) machine]
    exact runtime
  · rw [memory, machine]
    exact matched.locks
  · rw [machine]
    exact RootContractsAtStart.dormant hardware accepted duties sourceRoot reached dormant
  · obtain ⟨request, resume, active, spawn⟩ := startup
    have listed := (List.getElem?_eq_some_iff.mp declared).1
    have waiting := (spawn.host_request listed) ▸ active
    have stub := parent _ (partition.pending_control entrySlot waiting)
    have main : E.starts[0]? = some ⟨output.compiled.main, output.args⟩ := by rw [unit.starts]; rfl
    have pastLoader (continuation : Ans → Res T) : (Res.ask (.sys cloneReq) continuation : Res T) ≠ Runner.Beweis.t4 := by intro same; cases same
    obtain ⟨installed, frame, _⟩ := stub.payload main (.inr (pastLoader _))
    have exactAfter := (image_clone_response waiting observed).2
    rw [if_pos positive] at exactAfter
    have present := (List.getElem?_eq_some_iff.mp waiting).1
    rw [exactAfter]
    refine ⟨_, ?_, output.accepted_clone_continuation listed positive installed frame⟩
    rw [List.getElem?_append_left (by simpa only [List.length_set] using present)]
    exact List.getElem?_set_self present

/-- The actual Linux thread exit removes its slot from the runtime
    partition. The other bodies and prologues keep their current phases,
    and the source head remains available for the retirement proof. -/
theorem ImageIRState.retire_thread {history before state thread request resume}
    (matched : ImageIRState output E O history before state)
    (reached : ImageReach output E O (imageSourceStart E) state)
    (ready : before.ths[thread]? = some (some (.ask (.sys request) resume)))
    (number : request.nr.toNat = NR_EXIT)
    (termination : FertigG state.m thread ∨ ImageNeverRequest output O state thread request)
    (privateWrites : ∀ {body snapshots positions committed},
      MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
        ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) before.ms).1, body⟩
        state snapshots positions committed →
      ∀ s, snapshots thread = some s → ∀ byte, s.Wr byte → imageStackFootprint output thread byte) :
    let after : Cfg imageTSO (Res T) := ⟨before.ms, before.ths.set thread none⟩
    let event : Ev := (thread, request, none)
    ProcessStep imageTSO actI before [event] after ∧
      ImageIRState output E O (history ++ [event]) after state ∧
      ImageObservation output E O state state after event := by
  intro after event
  obtain ⟨step, slots⟩ := matched.slots.retire reached ready number termination
  obtain ⟨body, buffers, size, admitted, roots⟩ := matched.runtime
  have inside : thread < before.ths.length := (List.getElem?_eq_some_iff.mp ready).1
  have bodyInside : thread < body.length := size.symm ▸ inside
  refine ⟨step, ⟨slots, matched.foreignTrace.retire number, ?_, matched.locks, matched.ready,
    matched.allocatedBuffers.step step⟩, .inr ⟨?_, rfl⟩⟩
  · refine ⟨body.set thread none, buffers, ?_, ?_, ?_⟩
    · simpa only [after, List.length_set] using size
    · rcases admitted with ⟨empty, world⟩ | ⟨snapshots, positions, committed, relation, indices⟩
      · refine .inl ⟨?_, world⟩
        intro j r active
        by_cases same : j = thread
        · subst j
          rw [List.getElem?_set_self bodyInside] at active
          cases active
        · rw [List.getElem?_set_ne (Ne.symm same)] at active
          exact empty j r active
      · obtain ⟨published, retained⟩ := relation.retire_stack bodyInside output.layout_checked.1.withIdle
          (fun s known byte writes => imageStackFootprint_before_world (privateWrites relation s known byte writes))
        refine .inr ⟨_, positions, published, retained, ?_⟩
        intro j s known
        by_cases same : j = thread
        · simp only [if_pos same, reduceCtorEq] at known
        · exact indices j s (by simpa only [if_neg same] using known)
    · intro j
      by_cases same : j = thread
      · subst j
        exact .inl ((List.getElem?_set_self bodyInside).trans (List.getElem?_set_self inside).symm)
      · have bodyUnchanged := List.getElem?_set_ne (l := body) (a := (none : Option (Res T))) (Ne.symm same)
        have runnerUnchanged : after.ths[j]? = before.ths[j]? := List.getElem?_set_ne (Ne.symm same)
        rw [bodyUnchanged, runnerUnchanged]
        rcases roots j with old | ⟨control, empty, running, retained⟩
        · exact .inl old
        · refine .inr ⟨control, empty, running, ?_⟩
          rcases retained with stub | prologue
          · exact .inl (stub.advance_source (fun _ _ initial => initial) rfl)
          · exact .inr prologue
  · simp only [event, imageCanBeInternal, number, true_or, or_true, decide_true]

end Gabbro.Stage0
