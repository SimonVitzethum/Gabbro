module

public import Stage0.Senke.Bild.Ruf.BodyMemory
public import Stage0.Senke.Bild.Ruf.RootExit
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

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
  obtain ⟨phase, sameRoot, header⟩ := partition.at_prologue_entry unit hardware accepted duties
    vacant root declared alive unentered initial code room args depth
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

/-- A thread-local read or buffered store preserves the complete runtime
    relation when the active instruction is in its scoped body or prologue.
    A root still in the startup stub is identified for the startup rules. -/
theorem ImageIRState.private_answer {history before state thread request resume answer memory}
    (matched : ImageIRState output E O history before state)
    (running : before.ths[thread]? = some (some (.ask request resume)))
    (ordinary : match request with | .rd .. | .wr .. => True | _ => False)
    (answered : imageTSO.ans before.ms thread request answer memory)
    (bodyScope : ∀ {body snapshots positions committed},
        MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
          ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) before.ms).1, body⟩
          state snapshots positions committed →
        ∀ {solo}, snapshots thread = some solo → solo.r = .ask request resume → ImFuss solo ∧ Blind solo.r) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    (ProcessStep imageTSO actI before [] after ∧ ImageIRState output E O history after state) ∨
      ImageRootPhase output E history (before.ms.1.view thread) thread (.ask request resume) state := by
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
      obtain ⟨scope, blind⟩ := bodyScope related present exactControl
      obtain ⟨step, retained⟩ :=
        image_body_read_store partition.1 partition.2.1 related indices roots present scope blind
          exactControl (by cases request <;> exact ordinary) answered
      exact .inl ⟨step, matched.stutter (.ofStep step) committed ⟨_, retained⟩⟩
  · have exactControl := Option.some.inj (Option.some.inj (active.symm.trans running))
    subst control
    rcases phase with stub | entering
    · exact .inr stub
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

/-- Native comparisons and other word-valued floating operations have
    a unique reply. Their real response preserves the active prologue
    and the full runtime partition. -/
theorem ImageIRState.prologue_native_word_answer
    {history before state body thread kind left right word resume answer memory}
    (matched : ImageIRState output E O history before state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingRoot output E history state))
    (vacant : body[thread]? = some none)
    (running : before.ths[thread]? = some (some (.ask (.fp kind left right) resume)))
    (phase : ImageProloguePhase output E thread (.ask (.fp kind left right) resume) (before.ms.1.view thread) state)
    (model : nativeFP kind left right = .word word)
    (answered : imageTSO.ans before.ms thread (.fp kind left right) answer memory) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    ProcessStep imageTSO actI before [] after ∧ ImageIRState output E O history after state := by
  have unique (op : NativeFPOp) (a b first second : W)
      (same : Op.fp kind left right = .fp op a b)
      (hfirst : NativeFPEval op a b first) (hsecond : NativeFPEval op a b second) : first = second := by
    cases same
    simp only [NativeFPEval, model, NativeFPValue.Matches] at hfirst hsecond
    exact hfirst.trans hsecond.symm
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
    · exact .inl (stub.advance_source (.inl other) rfl)
    · exact .inr prologue
  obtain ⟨slots, trace, effect, runtime⟩ := image_refused_worker
    (phaseAt := fun events m thread r => ImagePendingRoot output E events state m thread r)
    partition matched.slots matched.foreignTrace
    pending site waiting parentPhase (fun h => .inl h) transport refused observed
  have exactAfter : after = ⟨before.ms, before.ths.set 0 (some (ret1 parent id))⟩ := by
    simpa only [ite_eq_right (not_lt_of_ge refused.le), List.append_nil] using (image_clone_response waiting observed).2
  have memory : after.ms.1.m = before.ms.1.m := congrArg (fun machine => machine.ms.1.m) exactAfter
  exact ⟨⟨slots, trace, ⟨body, runtime⟩, memory.symm ▸ matched.locks⟩, effect⟩

/-- A successful startup clone adds the declared GX root and keeps the
    pending prologues, body snapshots and lock state of existing threads. -/
theorem ImageIRState.activate_worker {initial : imageTSO.St} (loaded : LoadedIRImage output initial)
    (unit : ImageModelUnit output E) {history count index before after state id extra body}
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
      ImageReach output E O state next ∧ ImageObservation output E O state next after (0, cloneReq, some (id, extra)) := by
  have parent (resume : Ans → Res T)
      (phase : ImagePendingRoot output E history state (before.ms.1.view 0) 0 (.ask (.sys cloneReq) resume)) :
      ImageRootPhase output E history (before.ms.1.view 0) 0 (.ask (.sys cloneReq) resume) state := by
    rcases phase with stub | entering
    · exact stub
    · obtain ⟨prologue⟩ := entering
      exact (IRContinuation.noHost prologue.running).elim
  have transport {events next m thread r} (other : thread ≠ 0) (same : next.m = state.m)
      (alive : next.lebt thread = true) (prior : ImagePendingRoot output E history state m thread r) :
      ImagePendingRoot output E (history ++ events) next m thread r := by
    have head := congrArg (fun machine => machine.faeden thread) same
    rcases prior with stub | entering
    · exact .inl (stub.advance_source (.inl other) head)
    · obtain ⟨prologue⟩ := entering
      exact .inr ⟨prologue.transport (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) alive head⟩
  obtain ⟨next, machine, memory, reach, slots, trace, effect, runtime⟩ := loaded.activate_worker
    (phaseAt := fun events source m thread r => ImagePendingRoot output E events source m thread r)
    unit declared order path reached buffers (by
      intro first earlier steps run bound thread request resume reply memory waiting answered
      cases request <;> exact effects run bound waiting answered) code partition matched.slots matched.foreignTrace
    entrySlot parent (fun h => .inl h) transport parentReady observed positive startup
  refine ⟨next, ⟨slots, trace, ?_, ?_⟩, reach, effect⟩
  · refine ⟨body ++ [none], ?_⟩
    rw [show Faeden.imageRuntimeFootprint output E next.m = Faeden.imageRuntimeFootprint output E state.m
      from congrArg (Faeden.imageRuntimeFootprint output E) machine]
    exact runtime
  · rw [memory, machine]
    exact matched.locks

/-- The actual Linux thread exit removes its slot from the runtime
    partition. The other bodies and prologues keep their current phases,
    and the source head remains available for the retirement proof. -/
theorem ImageIRState.retire_thread {history before state thread request resume}
    (matched : ImageIRState output E O history before state)
    (reached : ImageReach output E O (imageSourceStart E) state)
    (ready : before.ths[thread]? = some (some (.ask (.sys request) resume)))
    (number : request.nr.toNat = NR_EXIT)
    (termination : FertigG state.m thread ∨ ImageNeverRequest output O state thread request)
    (pastLoader : before.ths[0]? ≠ some (some Runner.Beweis.t4))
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
  refine ⟨step, ⟨slots, matched.foreignTrace.retire number, ?_, matched.locks⟩, .inr ⟨?_, rfl⟩⟩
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
          · have later : j ≠ 0 ∨ control ≠ Runner.Beweis.t4 := by
              by_cases loader : j = 0
              · subst j
                exact .inr fun atLoader => pastLoader (atLoader ▸ running)
              · exact .inl loader
            exact .inl (stub.advance_source later rfl)
          · exact .inr prologue
  · simp only [event, imageCanBeInternal, number, true_or, or_true, decide_true]

private theorem ImageIRState.body_read_owner {history ir state thread additional}
    (matched : ImageIRState output E O history ir state)
    (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) {byte : W} {j : Nat}
    (readable : additional byte → Faeden.imageRuntimeFootprint output E state.m j byte → j = thread)
    (read : imageBodyEntryReads output E state thread additional byte)
    (owned : Faeden.imageRuntimeFootprint output E state.m j byte) : j = thread := by
  obtain ⟨_, locks⟩ := matched.locks
  rcases read with own | installed | extra
  · exact Faeden.imageRuntimeFootprint_exclusive locks output.layout_checked.1.withIdle
      output.layout_checked.2.1.withIdle hardware accepted duties owned own
  · exact ((Nat.not_le_of_lt installed) (imageFootprint_after_code
      (fun _ _ owns => Faeden.imageRuntimeFootprint_placed output.layout_checked.1.withIdle owns) owned)).elim
  · exact readable extra owned

/-- A completed root prologue establishes the code and frame in the
    same reference memory that represents the committed GX world. -/
theorem ImageIRState.prologue_body_frame
    {history ir state thread pointer body} (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingRoot output E history state))
    (vacant : body[thread]? = some none)
    (unit : ImageModelUnit output E) (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E)
    (phase : ImageProloguePhase output E thread (.next pointer) (ir.ms.1.view thread) state)
    (reached : MaskedAgreement phase.reads phase.writes phase.finish (ir.ms.1.view thread))
    (atBody : pointer = phase.lowered.bodyEntry (imagePrologueFrame output thread))
    {initialMemory : imageTSO.St} (loaded : LoadedIRImage output initialMemory)
    {rp caller : W} (returnPointer : phase.header ⟨0, by decide⟩ = some rp)
    (callerFrame : phase.header ⟨1, by decide⟩ = some caller) :
    let fn := some phase.root.1
    let args := envR phase.root.2
    let K := output.image.Ks - FB
    ∃ reference, WeltAt reference output.image.Y.withIdle (state.m.speicher.welt []) ∧
      TicketSync reference output.image.Y.withIdle pointer.fp K [] ∧
      GleichAuf (imageBodyEntryReads output E state thread phase.reads)
        (projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1 reference ∧
      PreS output.image.Y.withIdle reference pointer.pc pointer.fp K
        (frei ((declOf output.compiled.unit).mitRuhe.params fn) (functionFrame E.P.mitRuhe fn).bodyReserved)
        phase.lowered.body.1 args
        (functionFrame E.P.mitRuhe fn).bodyReserved ∧ 16 * phase.lowered.body.1.length < 2 ^ 31 ∧
      reference.rd64 (slot pointer.fp (BitVec.ofNat 64 2)) = some (BitVec.ofNat 64 output.image.depth) ∧
      Kopf output.image.Y.withIdle fn reference pointer.fp K rp caller args E.P.mitRuhe ((speicherR E.sp0).welt []) := by
  have accessible (byte : W) (read : imageBodyEntryReads output E state thread phase.reads byte) (j : Nat)
      (owned : Faeden.imageRuntimeFootprint output E state.m j byte) : j = thread :=
    matched.body_read_owner hardware accepted duties
      (fun inside => output.prologue_read_owner unit hardware accepted duties phase.declared inside) read owned
  have inside : thread ≤ output.starts.length := by
    have present := (List.getElem?_eq_some_iff.mp phase.declared).1
    rw [unit.starts, List.length_cons] at present
    omega
  obtain ⟨layout, small, _, _, stack, _⟩ := output.prologue_geometry inside
  obtain ⟨committed, world, agrees⟩ := partition.pending_world vacant accessible
  have headerFits : FB < output.image.Ks := by
    have fits := phase.entryFits
    unfold frei at fits
    unfold FB at fits ⊢
    omega
  have solo := output.loaded_root_tickets loaded.payload inside headerFits
  obtain ⟨reference, below, world, sync⟩ := WeltAt.withTicketReference output.layout_checked.1.withIdle world solo
  have same byte (read : imageBodyEntryReads output E state thread phase.reads byte) :=
    (agrees byte read).trans (below byte (output.body_entry_reads_below_locks layout.ord read)).symm
  have projected := partition.prologue_projection unit hardware accepted duties phase.declared
  have atReference := phase.boundary_agrees reached
    (fun byte read => (same byte (.inr (.inr read))).symm.trans (projected byte read))
  obtain ⟨bodyCode, extent⟩ := phase.body_code atReference
  have header := phase.gx_frame unit atReference returnPointer callerFrame
  intro fn args K
  have codeBound : output.image.fp0 < 2 ^ 31 :=
    stack.trans_lt ((Nat.le_add_right _ _).trans_lt (layout.top.trans_lt (layout.ord.trans_lt layout.lay.2.2)))
  have separate : CodeFar (phase.lowered.bodyEntry (imagePrologueFrame output thread)).pc
      phase.lowered.body.1.length (imagePrologueFrame output thread) K :=
    ⟨extent.trans_lt (codeBound.trans (by decide)), header.1.room, extent.trans stack⟩
  have fp : pointer.fp = imagePrologueFrame output thread := congrArg T.fp atBody
  refine ⟨reference, world, fp.symm ▸ sync, same, ?_, (Nat.le_add_left _ _).trans_lt (extent.trans_lt codeBound), ?_, ?_⟩
  · rw [congrArg T.pc atBody, fp]
    exact ⟨Nat.le_refl _, small, header.1, bodyCode, separate, header.2.2, trivial, wstab_true _ _⟩
  · rw [fp]
    exact (phase.entry_header atReference ⟨2, by decide⟩).trans phase.depthWord
  · rw [fp]
    exact header.2.1

/-- At a projected entry satisfying the body contract, register the
    pending slot and take the actual first decode step of the body. -/
theorem ImageIRState.admit_body {history ir state body thread}
    {entry : MLage (declOf output.compiled.unit).mitRuhe}
    (matched : ImageIRState output E O history ir state)
    (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingRoot output E history state))
    (vacant : body[thread]? = some none) (position : entry.Ok)
    (program : entry.B.P = E.P.mitRuhe ∧ entry.B.O = O.mitRuhe ∧
      entry.B.passes = output.image.passes ∧ entry.B.L = output.image.Y.withIdle)
    (owner : entry.thr = thread) (waiting : state.wartet thread = [])
    (sourceHead : state.m.faeden thread = entry.M.faeden thread)
    (atBody : ir.ths[thread]? = some (some (.next entry.start)))
    (additionalReads : W → Prop)
    (readable : ∀ byte, additionalReads byte → ∀ j, Faeden.imageRuntimeFootprint output E state.m j byte → j = thread) :
    let reads := imageBodyEntryReads output E state thread additionalReads
    GleichAuf reads (projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1 entry.mb →
    let after : Cfg imageTSO (Res T) := ⟨ir.ms, ir.ths.set thread (some (IR.step entry.start))⟩
    ProcessStep imageTSO actI ir [] after ∧ ImageIRState output E O history after state := by
  intro reads memory after
  have alive := (matched.slots.1 thread).2 (List.getElem?_eq_some_iff.mp atBody).1
  have accessible (byte : W) (read : reads byte) (j : Nat) :=
    matched.body_read_owner hardware accepted duties (readable byte · j) read
  have ready := partition.register_at_boundary vacant position program owner alive waiting sourceHead atBody
    reads (fun _ owns => .inl owns) accessible memory
  have registered : (body.set thread (some (.next entry.start)))[thread]? = some (some (.next entry.start)) :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp vacant).1
  obtain ⟨step, retained⟩ := ready.body_decode registered
  exact ⟨step, matched.stutter (.ofStep step) rfl ⟨_, retained⟩⟩

end Gabbro.Stage0
