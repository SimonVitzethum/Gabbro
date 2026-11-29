module


public import Stage0.Senke.Bild.Ruf.Entry.Code
public import Stage0.Senke.Bild.Ruf.Entry.Stop
import Stage0.Senke.Bild.StartG

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg Gabbro.Stage0.Senke
  Gabbro.Stage0.Senke.BildMehr Gabbro.Stage0.Senke.BildLauf
  Runner Runner.IR Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options}

/-- A root is already in its lowered function and its first body
    instruction is still the destination of the active IR reference.
    The same phase covers pending memory and native comparison requests. -/
structure ImageProloguePhase [Kern] (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (thread : Nat) (control : Res T) (memory : Mem)
    (state : FadenMaschine (declOf output.compiled.unit).mitRuhe) where
  root : Σ f : (declOf output.compiled.unit).Fn, Env _ ((declOf output.compiled.unit).params f)
  declared : E.starts[thread]? = some root
  alive : state.lebt thread = true
  unentered : state.m.faeden thread = (imageSourceStart E).m.faeden thread
  writes : W → Prop
  frameWritable : ∀ byte, inSlots (imagePrologueFrame output thread) 0 (output.image.Ks - FB) byte → writes byte
  privateWrites : ∀ byte, writes byte → imageStackFootprint output thread byte
  finish : Mem
  lowered : FunctionIRPrologue output finish root.1
  functions : output.IRFunctionSemantics finish
  entryWorld : World (declOf output.compiled.unit)
  entryValues : EntryFrameValues output.image.Y output.compiled.program root.1 finish
    (imagePrologueFrame output thread) entryWorld root.2
  initialSnapshots : ∀ cell ∈ oldCells (E.P.mitRuhe.ensures (some root.1)),
    cell.val (worldR entryWorld) = cell.val ((speicherR E.sp0).welt [])
  entryFrame : FrameOK finish (imagePrologueFrame output thread) (output.image.Ks - FB)
  entryFits : frei ((declOf output.compiled.unit).params root.1)
    (functionFrame output.compiled.program root.1).bodyReserved ≤ output.image.Ks - FB
  header : Fin FB → Option W
  headerStored : ∀ index : Fin FB, finish.rd64
    (slot (imagePrologueFrame output thread) (BitVec.ofNat 64 index.val)) = header index
  depthWord : header ⟨2, by decide⟩ = some (BitVec.ofNat 64 output.image.depth)
  scope : ScopedIRContinuation (imagePrologueReads output thread root.1) writes
    (lowered.bodyEntry (imagePrologueFrame output thread)) finish control memory

abbrev ImageProloguePhase.reads [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {thread : Nat} {control : Res T} {memory : Mem}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (phase : ImageProloguePhase output E thread control memory state) : W → Prop :=
  imagePrologueReads output thread phase.root.1

/-- The prologue boundary is also valid in the projected memory used
    to register all threads, as it agrees on this root's scoped bytes. -/
theorem ImageProloguePhase.boundary_agrees [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {thread : Nat} {control : Res T}
    {memory projected : Mem} {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (phase : ImageProloguePhase output E thread control memory state)
    (reached : MaskedAgreement phase.reads phase.writes phase.finish memory)
    (agrees : GleichAuf phase.reads projected memory) :
    MaskedAgreement phase.reads phase.writes phase.finish projected := by
  refine ⟨fun byte read => ?_, fun byte writable => ?_⟩
  · exact ⟨(reached.1 byte read).1.trans (agrees byte read).1.symm,
      (reached.1 byte read).2.trans (agrees byte read).2.1.symm⟩
  · exact (reached.2 byte writable).trans
      (agrees byte (.inl (phase.privateWrites byte writable))).2.2.symm

/-- The actual issuing view has the restored arguments and snapshots
    at the decoded prologue boundary. -/
theorem ImageProloguePhase.entry_values [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {thread : Nat} {control : Res T}
    {memory view : Mem} {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (phase : ImageProloguePhase output E thread control memory state)
    (reached : MaskedAgreement phase.reads phase.writes phase.finish view) :
    EntryFrameValues output.image.Y output.compiled.program phase.root.1 view
      (imagePrologueFrame output thread) phase.entryWorld phase.root.2 :=
  phase.entryValues.congr_read_frame phase.entryFrame phase.entryFits fun byte inside =>
    let same := reached.1 byte (.inl (phase.privateWrites byte (phase.frameWritable byte inside)))
    ⟨same.1.symm, same.2.symm⟩

/-- Frame permissions in the actual view agree with those used by the
    whole prologue proof, for every slot in the thread's reservation. -/
theorem ImageProloguePhase.entry_frame [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {thread : Nat} {control : Res T}
    {memory view : Mem} {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (phase : ImageProloguePhase output E thread control memory state)
    (reached : MaskedAgreement phase.reads phase.writes phase.finish view) :
    FrameOK view (imagePrologueFrame output thread) (output.image.Ks - FB) := by
  have same index fits offset inside :=
    let frame := frame_slot_byte phase.entryFrame (index := index) fits (offset := offset) inside
    let write := phase.frameWritable _ frame
    And.intro (reached.1 _ (.inl (phase.privateWrites _ write))).2.symm (reached.2 _ write).symm
  refine ⟨phase.entryFrame.lt, ?_, ?_⟩
  · intro index fits
    rw [Mem.all_congr (fun offset inside => (same index fits offset inside).1)]
    exact phase.entryFrame.rd index fits
  · intro index fits
    rw [Mem.all_congr (fun offset inside => (same index fits offset inside).2)]
    exact phase.entryFrame.wr index fits

/-- The actual body sees the return, caller-frame and depth words
    that the startup stub installed before the prologue. -/
theorem ImageProloguePhase.entry_header [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {thread : Nat} {control : Res T}
    {memory view : Mem} {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (phase : ImageProloguePhase output E thread control memory state)
    (reached : MaskedAgreement phase.reads phase.writes phase.finish view) (index : Fin FB) :
    view.rd64 (slot (imagePrologueFrame output thread) (BitVec.ofNat 64 index.val)) =
      phase.header index := by
  have fits : index.val < output.image.Ks - FB := by
    have withinHeader := index.isLt
    have room := phase.entryFits
    unfold frei at room
    omega
  rw [frame_word_agrees phase.entryFrame fits (fun byte inside =>
    let same := reached.1 byte (.inl (phase.privateWrites byte (phase.frameWritable byte inside)))
    ⟨same.1.symm, same.2.symm⟩)]
  exact phase.headerStored index

theorem ImageProloguePhase.header_present [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {thread : Nat} {control : Res T} {memory : Mem}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (phase : ImageProloguePhase output E thread control memory state) (index : Fin FB) :
    ∃ word, phase.header index = some word := by
  have fits : index.val < output.image.Ks - FB := by
    have header := index.isLt
    have room := phase.entryFits
    unfold frei at room
    omega
  rw [← phase.headerStored index, Mem.rd64, phase.entryFrame.rd _ fits]
  exact ⟨_, rfl⟩

/-- A scheduler change outside the retained reference's read scope
    preserves the active function prologue and its exact destination. -/
def ImageProloguePhase.transport [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {thread : Nat} {control : Res T}
    {memory nextMemory : Mem} {state nextState : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (phase : ImageProloguePhase output E thread control memory state)
    (sameReads : ∀ byte, phase.reads byte →
      nextMemory.b byte = memory.b byte ∧ nextMemory.rd byte = memory.rd byte)
    (sameWrites : ∀ byte, phase.writes byte → nextMemory.wr byte = memory.wr byte)
    (alive : nextState.lebt thread = true) (sameHead : nextState.m.faeden thread = state.m.faeden thread) :
    ImageProloguePhase output E thread control nextMemory nextState :=
  { phase with
    alive := alive
    unentered := sameHead.trans phase.unentered
    scope := phase.scope.transport sameReads sameWrites }

/-- Decoding either advances a prologue or identifies the precise memory
    and pointer at which the source body can be admitted. -/
theorem ImageProloguePhase.decode [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {thread : Nat} {pointer : T}
    {memory : Mem} {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (phase : ImageProloguePhase output E thread (.next pointer) memory state) :
    let frame := imagePrologueFrame output thread
    (pointer = phase.lowered.bodyEntry frame ∧ MaskedAgreement phase.reads phase.writes phase.finish memory) ∨
      Nonempty (ImageProloguePhase output E thread (IR.step pointer) memory state) := by
  intro frame
  rcases phase.scope.decode with boundary | more
  · exact .inl boundary
  · obtain ⟨continued⟩ := more
    exact .inr ⟨{ phase with scope := continued }⟩

theorem ImageProloguePhase.request_scope [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {thread : Nat} {request : Op} {resume : Ans → Res T}
    {memory : Mem} {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (phase : ImageProloguePhase output E thread (.ask request resume) memory state) :
    HostFreeControl phase.reads (imageStackFootprint output thread) (.ask request resume) := by
  obtain ⟨noHost, reads, writes⟩ :=
    phase.scope.running.request_scope phase.scope.blind phase.scope.readable phase.scope.writable
  exact ⟨noHost, reads, fun stores byte touched => phase.privateWrites byte (writes stores byte touched)⟩

/-- An actual memory or native response leaves the root headed to the
    same lowered entry and retains agreement on the active read scope. -/
theorem ImageProloguePhase.answer [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {thread : Nat} {before after : imageTSO.St}
    {request : Op} {resume : Ans → Res T} {answer : Ans}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (phase : ImageProloguePhase output E thread (.ask request resume) (before.1.view thread) state)
    (nativeUnique : ∀ kind a b first second, request = .fp kind a b →
      NativeFPEval kind a b first → NativeFPEval kind a b second → first = second)
    (response : imageTSO.ans before thread request answer after) :
    Nonempty (ImageProloguePhase output E thread (resume answer) (after.1.view thread) state) := by
  obtain ⟨continued⟩ := phase.scope.answer nativeUnique response
  exact ⟨{ phase with scope := continued }⟩

/-- A running control outside an admitted body is in a root stub, its
    lowered prologue, or the private exit path of an observed rejection. -/
inductive ImagePendingControl [Kern] (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (history : List Ev) (state : FadenMaschine (declOf output.compiled.unit).mitRuhe)
    (memory : Mem) (thread : Nat) (control : Res T) : Prop
  | root : ImageRootPhase output E history memory thread control state →
      ImagePendingControl output E O history state memory thread control
  | prologue : ImageProloguePhase output E thread control memory state →
      ImagePendingControl output E O history state memory thread control
  | rejected : ImageRejectedContinuation output E O history state thread control memory →
      ImagePendingControl output E O history state memory thread control

/-- The startup invariant retains the original source inputs for every
    live stub until its function prologue takes over. -/
def ImagePendingEntry [Kern] (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (history : List Ev)
    (state : FadenMaschine (declOf output.compiled.unit).mitRuhe) (memory : Mem) (thread : Nat)
    (control : Res T) : Prop :=
  (ImageRootPhase output E history memory thread control state ∧ RootEntrySource E thread state.m) ∨
    Nonempty (ImageProloguePhase output E thread control memory state)

theorem ImagePendingEntry.forget [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)} {history : List Ev}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {memory : Mem} {thread : Nat} {control : Res T}
    (phase : ImagePendingEntry output E history state memory thread control) :
    ImagePendingControl output E O history state memory thread control :=
  phase.elim (fun stub => .root stub.1) (fun ⟨prologue⟩ => .prologue prologue)

/-- The running image retains source inputs for pending entries and the
    exact observed reply for controls on the rejected decoder path. -/
def ImagePendingRuntime [Kern] (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (history : List Ev) (state : FadenMaschine (declOf output.compiled.unit).mitRuhe)
    (memory : Mem) (thread : Nat) (control : Res T) : Prop :=
  ImagePendingEntry output E history state memory thread control ∨
    ImageRejectedContinuation output E O history state thread control memory

theorem ImagePendingRuntime.forget [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)} {history : List Ev}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {memory : Mem} {thread : Nat} {control : Res T}
    (phase : ImagePendingRuntime output E O history state memory thread control) :
    ImagePendingControl output E O history state memory thread control :=
  phase.elim ImagePendingEntry.forget ImagePendingControl.rejected

theorem ImageRuntimePartition.map_pending [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {history : List Ev} {machine : Cfg imageTSO (Res T)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {footprint : Nat → W → Prop} {body : List (Option (Res T))}
    {pending retained : Mem → Nat → Res T → Prop}
    (partition : ImageRuntimePartition footprint output E O history machine state body pending)
    (map : ∀ {memory thread control}, pending memory thread control → retained memory thread control) :
    ImageRuntimePartition footprint output E O history machine state body retained := by
  obtain ⟨buffers, length, bodies, roots⟩ := partition
  refine ⟨buffers, length, bodies, ?_⟩
  intro thread
  rcases roots thread with exactSlot | ⟨control, pending, live, root⟩
  · exact .inl exactSlot
  · exact .inr ⟨control, pending, live, map root⟩

/-- A thread can decode its next prologue instruction while other body
    and root slots retain their existing relations to the source machine. -/
theorem ImageRuntimePartition.prologue_decode [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {history : List Ev} {before : Cfg imageTSO (Res T)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {footprint : Nat → W → Prop} {body : List (Option (Res T))} {thread : Nat} {pointer : T}
    (partition : ImageRuntimePartition footprint output E O history before state body
      (ImagePendingEntry output E history state))
    (pending : body[thread]? = some none) (running : before.ths[thread]? = some (some (.next pointer)))
    (phase : ImageProloguePhase output E thread (.next pointer) (before.ms.1.view thread) state) :
    let boundary := phase.lowered.bodyEntry (imagePrologueFrame output thread)
    let after : Cfg imageTSO (Res T) := ⟨before.ms, before.ths.set thread (some (IR.step pointer))⟩
    (pointer = boundary ∧ MaskedAgreement phase.reads phase.writes phase.finish (before.ms.1.view thread)) ∨
      (ProcessStep imageTSO Runner.Beweis.actI before [] after ∧
        ImageRuntimePartition footprint output E O history after state body
          (ImagePendingEntry output E history state)) := by
  intro boundary after
  rcases phase.decode with atBody | progress
  · exact .inl atBody
  · refine .inr ⟨.priv running rfl, ?_⟩
    exact partition.advance_pending pending rfl (.inr progress) (fun _ _ => rfl)
      partition.1 id (fun related _ => ⟨_, related⟩)

/-- A read or native comparison advances the real prologue without
    moving any other thread or changing its memory view. -/
theorem ImageRuntimePartition.prologue_read_answer [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {history : List Ev} {before : Cfg imageTSO (Res T)} {memory : imageTSO.St}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {footprint : Nat → W → Prop} {body : List (Option (Res T))} {thread : Nat}
    {request : Op} {resume : Ans → Res T} {answer : Ans}
    (partition : ImageRuntimePartition footprint output E O history before state body
      (ImagePendingEntry output E history state))
    (pending : body[thread]? = some none)
    (running : before.ths[thread]? = some (some (.ask request resume)))
    (phase : ImageProloguePhase output E thread (.ask request resume) (before.ms.1.view thread) state)
    (nativeUnique : ∀ kind a b first second, request = .fp kind a b →
      NativeFPEval kind a b first → NativeFPEval kind a b second → first = second)
    (readOnly : schreibtOp request = false) (response : imageTSO.ans before.ms thread request answer memory) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    ProcessStep imageTSO Runner.Beweis.actI before [] after ∧
      ImageRuntimePartition footprint output E O history after state body (ImagePendingEntry output E history state) := by
  have unchanged : memory = before.ms ∧ request.special = false ∧ lbl thread request answer = [] := by
    cases request with
    | rd | fp => exact ⟨response.1.1, rfl, rfl⟩
    | wr | cas => cases readOnly
    | sys => exact (IRContinuation.noHost phase.scope.running).elim
  obtain ⟨rfl, ordinary, silent⟩ := unchanged
  intro after
  have progress := phase.answer nativeUnique response
  refine ⟨?_, partition.advance_pending pending rfl (.inr progress) (fun _ _ => rfl)
    partition.1 id (fun related _ => ⟨_, related⟩)⟩
  exact silent ▸ ProcessStep.ask running rfl ordinary response rfl

/-- The actual prologue's frame store advances its reference without
    changing the source state or any other live stack. -/
theorem ImageRuntimePartition.prologue_store [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {history : List Ev} {before : Cfg imageTSO (Res T)} {memory : imageTSO.St}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {footprint : Nat → W → Prop} {body : List (Option (Res T))} {thread : Nat}
    {address word : W} {resume : Ans → Res T} {answer : Ans}
    (partition : ImageRuntimePartition footprint output E O history before state body
      (ImagePendingEntry output E history state))
    (placed : ∀ owner byte, footprint owner byte → imageStackFootprint output owner byte ∨
      output.image.Y.lo ≤ byte.toNat ∧ byte.toNat < output.image.Y.hi)
    (owns : ∀ byte, imageStackFootprint output thread byte → footprint thread byte)
    (pending : body[thread]? = some none)
    (running : before.ths[thread]? = some (some (.ask (.wr address word) resume)))
    (phase : ImageProloguePhase output E thread (.ask (.wr address word) resume) (before.ms.1.view thread) state)
    (answered : imageTSO.ans before.ms thread (.wr address word) answer memory) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    ProcessStep imageTSO Runner.Beweis.actI before [] after ∧
      ImageRuntimePartition footprint output E O history after state body (ImagePendingEntry output E history state) := by
  obtain ⟨continued⟩ := phase.answer (fun _ _ _ _ _ incompatible => by cases incompatible) answered
  have success : answer = some (0, 0) := by
    rcases answered.1 with ⟨_, denied, _⟩ | ⟨_, accepted, _⟩
    · exact (continued.scope.running.not_fault ((congrArg resume denied).trans phase.scope.blind.missing)).elim
    · exact accepted
  subst answer
  exact partition.pending_store placed owns pending (phase.request_scope.2.2 rfl) running answered (.inr ⟨continued⟩)

/-- A pending root remains at the initial source body with its declared
    environment while the other registered threads advance. -/
theorem ImageProloguePhase.source_boundary [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {thread : Nat} {control : Res T} {memory : Mem}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (phase : ImageProloguePhase output E thread control memory state)
    (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    {available : (declOf output.compiled.unit).mitRuhe.Lock → Prop}
    (free : FreiA available state.m thread) :
    let program := E.P.mitRuhe
    let f := some phase.root.1
    let args := envR phase.root.2
    let original := (speicherR E.sp0).welt []
    RandG thread [] f args original available (program.rumpf f) state.m (state.m.speicher.welt []) args := by
  dsimp only
  have listed : phase.root.1 ∈ E.ws := by
    unfold Einheit.ws
    exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _
      (List.mem_of_getElem? phase.declared)))
  have valid := (akzeptiertX_pruefer.korrekt E output.fsA output.lsA output.csA hardware accepted).1
  have lockless := (valid.wurzeln _ listed).1
  have emptyLocks : (declOf output.compiled.unit).mitRuhe.haelt (some phase.root.1) = [] := lockless
  have selected : initRuhe E.starts thread = ⟨some phase.root.1, envR phase.root.2⟩ := by
    rw [initRuhe, phase.declared]
  have exactHead := BildLauf.rufStartG_faeden_von E.P.mitRuhe (speicherR E.sp0) selected
  refine ⟨⟨[RufEreignisF.eintritt (some phase.root.1) (envR phase.root.2) ((speicherR E.sp0).welt [])],
    ⟨?_, rfl⟩⟩, ⟨?_, ?_⟩, free⟩
  · rw [phase.unentered]
    change (RufStartG E.P.mitRuhe (speicherR E.sp0) (initRuhe E.starts)).faeden thread = _
    rw [exactHead, BildLauf.startSpur_leer emptyLocks] <;> rfl
  · intro lock held
    have signed := (held_anfang ((declOf output.compiled.unit).mitRuhe.signatur (some phase.root.1)) lock).mp held
    change lock ∈ (declOf output.compiled.unit).mitRuhe.haelt (some phase.root.1) at signed
    rw [emptyLocks] at signed
    exact (List.not_mem_nil signed).elim
  · intro lock held
    change lock ∈ ([] : List (declOf output.compiled.unit).Lock) at held
    exact (List.not_mem_nil held).elim
end Gabbro.Stage0
