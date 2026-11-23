module

public import Stage0.Senke.Bild.Ruf.RuntimeMemory
public import Stage0.Senke.Bild.Ruf.Entry.Stop
import Stage0.Senke.Bild.Ruf.Entry.Call
import Stage0.Senke.Bild.Mehr.StoreBuffer

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

/-- A host observation identifies the actual issuing request and leaves
    every other allocated control in the same thread slot. -/
theorem image_step_host_origin {before after : Cfg imageTSO (Res T)} {event : Ev}
    (observed : ProcessStep imageTSO actI before [event] after) :
    (∃ resume, before.ths[event.1]? = some (some (.ask (.sys event.2.1) resume)) ∧
      ((Op.sys event.2.1).special = false →
        after.ths = before.ths.set event.1 (some (resume event.2.2))) ∧
      ((event.2.2 = none ∧ event.2.1.nr.toNat = NR_EXIT ∧
          after = ⟨before.ms, before.ths.set event.1 none⟩) ∨
        imageTSO.ans before.ms event.1 (.sys event.2.1) event.2.2 after.ms)) ∧
    ∀ thread, thread ≠ event.1 → thread < before.ths.length → after.ths[thread]? = before.ths[thread]? := by
  generalize visible : [event] = events at observed
  cases observed with
  | tau | priv => cases visible
  | @ask thread control next request resume answer memory running action ordinary answered continued =>
    cases control <;> cases action
    cases request with
    | rd | wr | cas | fp => cases visible
    | sys =>
      cases visible
      exact ⟨⟨_, running, fun _ => by cases continued; rfl, .inr answered⟩,
        fun _ other _ => List.getElem?_set_ne (Ne.symm other)⟩
  | @exit thread control request resume running action number =>
    cases control <;> cases action
    cases visible
    have special : (Op.sys request).special = true := by simp only [Op.special, number, beq_self_eq_true, Bool.true_or]
    exact ⟨⟨_, running, fun ordinary => Bool.noConfusion (special.symm.trans ordinary),
      .inl ⟨rfl, number, rfl⟩⟩, fun _ other _ => List.getElem?_set_ne (Ne.symm other)⟩
  | @cloneNo thread control next resume answer memory running action answered refused continued =>
    cases control <;> cases action
    cases visible
    have special : (Op.sys cloneReq).special = true := by decide
    exact ⟨⟨_, running, fun ordinary => Bool.noConfusion (special.symm.trans ordinary),
      .inr answered⟩, fun _ other _ => List.getElem?_set_ne (Ne.symm other)⟩
  | @clone thread control next child resume id extra memory running action answered created continued started =>
    cases control <;> cases action
    cases visible
    have special : (Op.sys cloneReq).special = true := by decide
    refine ⟨⟨_, running, fun ordinary => Bool.noConfusion (special.symm.trans ordinary),
      .inr answered⟩, ?_⟩
    intro index other present
    rw [List.getElem?_append_left (by simpa only [List.length_set] using present)]
    exact List.getElem?_set_ne (Ne.symm other)

/-- An ordinary response from another thread keeps a root's startup
    view. For a CAS the checked target must be outside the root's code
    and stack. A queued write is still private to its issuer. -/
theorem image_root_view_after_other_answer
    {before after : imageTSO.St} {thread issuer : Nat} {request : Op} {answer : Ans}
    (different : thread ≠ issuer) (answered : imageTSO.ans before issuer request answer after)
    (scope : match request with
      | .cas address .. => ∀ byte, imageRootReads output thread byte → ¬ fenster address byte
      | .sys _ => False
      | _ => True) :
    GleichAuf (imageRootReads output thread) (after.1.view thread) (before.1.view thread) := by
  cases request with
  | rd | fp =>
    rw [answered.1.1]
    exact fun byte _ => GleichAt.refl _ byte
  | wr =>
    rcases tso_store_updates_view (layout := L0) answered.1 with ⟨_, same⟩ | ⟨_, _, others⟩
    · rw [same]
      exact fun byte _ => GleichAt.refl _ byte
    · rw [others thread different]
      exact fun byte _ => GleichAt.refl _ byte
  | cas =>
    obtain ⟨effect, buffers⟩ := tso_cas_changes_only_word (layout := L0) answered.1
    simp only [TSt.view, buffers]
    exact buffers_agree _ (fun byte inside => effect.gleichAt (scope byte inside))
  | sys => exact scope.elim

private theorem host_memory_agrees {before after : imageTSO.St} {scope : W → Prop}
    {issuer : Nat} {request : Req} {answer : Ans}
    (answered : imageTSO.ans before issuer (.sys request) answer after)
    (clear : ∀ store ∈ before.1.buf issuer, ∀ byte, scope byte → ¬ fenster store.1 byte)
    (keeps : request ≠ cloneReq → Kern.ans request (before.1.view issuer) answer (after.1.view issuer) →
      GleichAuf scope (after.1.view issuer) (before.1.view issuer)) :
    after.1.buf = before.1.buf ∧ GleichAuf scope after.1.m before.1.m := by
  have response := answered.2
  change (if request = cloneReq then _ else _) at response
  split at response
  · rw [response.1]
    exact ⟨rfl, fun byte _ => GleichAt.refl _ byte⟩
  · rename_i ordinary
    refine ⟨response.2, ?_⟩
    intro byte inside
    have beforeView := TSt.view_agrees_at (state := before.1) (issuer := issuer) (byte := byte)
      (fun _ pending => clear _ pending byte inside)
    have afterView := TSt.view_agrees_at (state := after.1) (issuer := issuer) (byte := byte)
      (fun store pending => clear store (show store ∈ before.1.buf issuer from response.2 ▸ pending) byte inside)
    exact afterView.symm.trans ((keeps ordinary response.1 byte inside).trans beforeView)

/-- A returning host operation keeps a dormant worker's committed
    stack whenever its contract keeps that stack in the issuing view.
    No pending store can hide a host write to those bytes. -/
theorem ImageIRState.host_keeps_dormant_stack {history ir state memory issuer request answer}
    (matched : ImageIRState output E O history ir state) {worker : Nat}
    (dormant : ir.ths.length ≤ worker)
    (answered : imageTSO.ans ir.ms issuer (.sys request) answer memory)
    (keeps : request ≠ cloneReq → Kern.ans request (ir.ms.1.view issuer) answer (memory.1.view issuer) →
      GleichAuf (imageStackFootprint output worker) (ir.ms.1.view issuer) (memory.1.view issuer)) :
    GleichAuf (imageStackFootprint output worker) ir.ms.1.m memory.1.m := by
  obtain ⟨_, retained⟩ := host_memory_agrees answered
    (fun _ pending _ stack => matched.unallocated_stack_not_buffered dormant pending stack)
    (fun ordinary response byte stack => (keeps ordinary response byte stack).symm)
  exact fun byte inside => (retained byte inside).symm

/-- A host reply to another issuer preserves the pending root view
    whenever the host contract preserves the root's code and stack
    in the issuer's view. The issuer cannot mask a write there. -/
theorem ImageIRState.other_host_keeps_root {history ir state memory issuer request answer}
    (matched : ImageIRState output E O history ir state) {thread : Nat} (different : thread ≠ issuer)
    (answered : imageTSO.ans ir.ms issuer (.sys request) answer memory)
    (keeps : request ≠ cloneReq → Kern.ans request (ir.ms.1.view issuer) answer (memory.1.view issuer) →
      GleichAuf (imageRootReads output thread) (memory.1.view issuer) (ir.ms.1.view issuer)) :
    GleichAuf (imageRootReads output thread) (memory.1.view thread) (ir.ms.1.view thread) := by
  obtain ⟨buffers, retained⟩ := host_memory_agrees answered
    (fun _ pending _ rootByte => matched.other_buffer_outside_root different pending rootByte) keeps
  simp only [TSt.view, buffers]
  exact buffers_agree _ retained

/-- Another issuer's observation preserves main's allocated control
    and the memory view protected by the host response contract. -/
theorem ImageIRState.main_view_other_observation {history before after state event}
    (matched : ImageIRState output E O history before state)
    (present : 0 < before.ths.length)
    (observed : ProcessStep imageTSO actI before [event] after) (different : 0 ≠ event.1)
    (keeps : event.2.1 ≠ cloneReq →
      Kern.ans event.2.1 (before.ms.1.view event.1) event.2.2 (after.ms.1.view event.1) →
      GleichAuf (imageRootReads output 0) (after.ms.1.view event.1) (before.ms.1.view event.1)) :
    after.ths[0]? = before.ths[0]? ∧
      GleichAuf (imageRootReads output 0) (after.ms.1.view 0) (before.ms.1.view 0) := by
  obtain ⟨⟨_, _, _, effect⟩, other⟩ := image_step_host_origin observed
  refine ⟨other 0 different present, ?_⟩
  rcases effect with ⟨_, _, rfl⟩ | answered
  · exact fun byte _ => GleichAt.refl _ byte
  · exact matched.other_host_keeps_root different answered keeps

/-- A worker observation can interleave with the parent's guard. -/
theorem ImageIRState.clone_guard_other_observation {history before after state event index control}
    (matched : ImageIRState output E O history before state)
    (phase : output.AcceptedCloneContinuation index control (before.ms.1.view 0))
    (running : before.ths[0]? = some (some control))
    (observed : ProcessStep imageTSO actI before [event] after) (different : 0 ≠ event.1)
    (keeps : event.2.1 ≠ cloneReq →
      Kern.ans event.2.1 (before.ms.1.view event.1) event.2.2 (after.ms.1.view event.1) →
      GleichAuf (imageRootReads output 0) (after.ms.1.view event.1) (before.ms.1.view event.1)) :
    after.ths[0]? = some (some control) ∧ output.AcceptedCloneContinuation index control (after.ms.1.view 0) := by
  obtain ⟨same, retained⟩ := matched.main_view_other_observation
    (List.getElem?_eq_some_iff.mp running).1 observed different keeps
  obtain ⟨finish, ⟨scope⟩⟩ := phase
  refine ⟨same.trans running, finish, ⟨scope.transport ?_ ?_⟩⟩
  · exact fun byte inside => ⟨(retained byte inside).1, (retained byte inside).2.1⟩
  · exact fun byte inside => (retained byte (.inl inside)).2.2

theorem imageRootReads_before_world {thread : Nat} {byte : W}
    (accessible : imageRootReads output thread byte) : byte.toNat < output.image.Y.lo := by
  rcases accessible with stack | code
  · exact imageStackFootprint_before_world stack
  · exact code.trans_le ((Nat.le_add_right _ _).trans output.stackReservation_bounds.1)

/-- The bytes of a bounded world or ticket word are outside every
    pending root's startup read region. -/
theorem imageRootReads_outside_world_word {thread : Nat} {byte address : W}
    (accessible : imageRootReads output thread byte)
    (base : output.image.Y.lo ≤ address.toNat) (bounded : address.toNat + 8 ≤ 2 ^ 64) :
    ¬ fenster address byte := by
  have before := (imageRootReads_before_world accessible).trans_le base
  have limit := byte.isLt
  intro written
  simp only [fenster, BitVec.toNat_sub] at written
  omega

/-- The checked layout places a global word beyond all root stacks
    and gives its actual machine address without wraparound. -/
theorem Emitted.global_word_bounds (output : Emitted src reserve options)
    (global : (declOf output.compiled.unit).mitRuhe.Glob) :
    let address := BitVec.ofNat 64 (output.image.Y.withIdle.ga global)
    output.image.Y.lo ≤ address.toNat ∧ address.toNat + 8 ≤ 2 ^ 64 := by
  have ⟨base, extent⟩ := output.layout_checked.1.withIdle.2.1 global
  have positive := valueWords_pos ((declOf output.compiled.unit).mitRuhe.gtyp global)
  have limit := output.layout_checked.1.withIdle.2.2
  have addressFits : output.image.Y.withIdle.ga global < 2 ^ 64 := by omega
  intro address
  change output.image.Y.withIdle.lo ≤ (BitVec.ofNat 64 (output.image.Y.withIdle.ga global)).toNat ∧
    (BitVec.ofNat 64 (output.image.Y.withIdle.ga global)).toNat + 8 ≤ 2 ^ 64
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt addressFits]
  exact ⟨base, by omega⟩

/-- Each word of a checked ticket lock is above the source world and
    lies entirely within the actual address space. -/
theorem Emitted.ticket_word_bounds (output : Emitted src reserve options)
    (lock : (declOf output.compiled.unit).mitRuhe.Lock) {word : Nat} (inside : word < 3) :
    let address := BitVec.ofNat 64 (output.image.Y.withIdle.lk lock + 8 * word)
    output.image.Y.lo ≤ address.toNat ∧ address.toNat + 8 ≤ 2 ^ 64 := by
  have ⟨above, extent⟩ := output.layout_checked.2.2.withIdle.1 lock
  have ⟨order, limit⟩ := output.worldBounds
  change output.image.Y.withIdle.lo ≤ output.image.Y.withIdle.hi at order
  change output.image.Y.withIdle.sye < 2 ^ 31 at limit
  have addressFits : output.image.Y.withIdle.lk lock + 8 * word < 2 ^ 64 := by omega
  intro address
  change output.image.Y.withIdle.lo ≤ (BitVec.ofNat 64 (output.image.Y.withIdle.lk lock + 8 * word)).toNat ∧
    (BitVec.ofNat 64 (output.image.Y.withIdle.lk lock + 8 * word)).toNat + 8 ≤ 2 ^ 64
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt addressFits]
  exact ⟨by omega, by omega⟩

/-- A quiet answer by another issuer preserves main's startup view.
    A CAS is checked against the emitted world and stack layout. -/
theorem image_startup_other_answer
    {before : Cfg imageTSO (Res T)} {memory : imageTSO.St}
    {issuer : Nat} {control : Res T} {request : Op} {resume : Ans → Res (Res T)} {reply : Ans}
    (different : issuer ≠ 0) (active : before.ths[issuer]? = some (some control))
    (selected : actI control = .ask request resume)
    (answered : imageTSO.ans before.ms issuer request reply memory) (quiet : lbl issuer request reply = [])
    (targets : ∀ {thread address expected replacement resume answer memory}, thread ≠ 0 →
      before.ths[thread]? = some (some (.ask (.cas address expected replacement) resume)) →
      imageTSO.ans before.ms thread (.cas address expected replacement) answer memory →
      output.image.Y.lo ≤ address.toNat ∧ address.toNat + 8 ≤ 2 ^ 64) :
    GleichAuf (imageRootReads output 0) (memory.1.view 0) (before.ms.1.view 0) := by
  apply image_root_view_after_other_answer (Ne.symm different) answered
  cases request with
  | rd | wr | fp => trivial
  | sys => cases quiet
  | cas address expected replacement =>
    cases control with
    | next | fault | unk => cases selected
    | ask operation continued =>
      cases selected
      obtain ⟨base, bounded⟩ := targets different active answered
      exact fun _ readable => imageRootReads_outside_world_word readable base bounded

/-- The startup reference follows the actual silent process step.
    Interleaved CAS operations may change a bounded world or ticket
    word. The stack and installed code of main remain readable. -/
theorem ImageIRState.spawn_silent {history before after state index control}
    (matched : ImageIRState output E O history before state)
    (declared : index < output.starts.length)
    (phase : output.SpawnPrefix index control (before.ms.1.view 0))
    (running : before.ths[0]? = some (some control))
    (step : ProcessStep imageTSO actI before [] after)
    (targets : ∀ {issuer address expected replacement resume answer memory}, issuer ≠ 0 →
      before.ths[issuer]? = some (some (.ask (.cas address expected replacement) resume)) →
      imageTSO.ans before.ms issuer (.cas address expected replacement) answer memory →
      output.image.Y.lo ≤ address.toNat ∧ address.toNat + 8 ≤ 2 ^ 64) :
    ∃ residual, after.ths[0]? = some (some residual) ∧
      output.SpawnPrefix index residual (after.ms.1.view 0) := by
  apply phase.silent_step declared running step rfl
  · intro _ flushed
    exact matched.flush_root_reads flushed 0
  · intro _ _ _ _ _ _ different active selected answered quiet
    exact image_startup_other_answer different active selected answered quiet targets

/-- Decode the parent's actual instruction after a successful clone.
    At the verified end of the guard, install the next worker's proof
    or enter the installed call stub of main. -/
theorem ImageIRState.clone_guard_decode {history before state body index pointer}
    (matched : ImageIRState output E O history before state)
    (unit : ImageModelUnit output E) (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) (declared : index < output.starts.length)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingEntry output E history state))
    (vacant : body[0]? = some none) (running : before.ths[0]? = some (some (.next pointer)))
    (stub : ImageRootPhase output E history (before.ms.1.view 0) 0 (.next pointer) state)
    (mainSource : RootEntrySource E 0 state.m)
    (phase : output.AcceptedCloneContinuation index (.next pointer) (before.ms.1.view 0)) :
    let after : Cfg imageTSO (Res T) := ⟨before.ms, before.ths.set 0 (some (IR.step pointer))⟩
    ProcessStep imageTSO actI before [] after ∧
      (output.AcceptedCloneContinuation index (IR.step pointer) (after.ms.1.view 0) ∨
        (index + 1 < output.starts.length ∧
          output.SpawnPrefix (index + 1) (IR.step pointer) (after.ms.1.view 0)) ∨
        ImageIRState output E O history after state) := by
  intro after
  obtain ⟨finish, ⟨scope⟩⟩ := phase
  have decoded : ProcessStep imageTSO actI before [] after := .priv running rfl
  refine ⟨decoded, ?_⟩
  rcases scope.decode with ⟨boundary, _⟩ | continued
  · have main : E.starts[0]? = some ⟨output.compiled.main, output.args⟩ := by rw [unit.starts]; rfl
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt declared) with next | last
    · have pastLoader : (Res.next pointer : Res T) ≠ t4 := by intro same; cases same
      obtain ⟨code, frame, _⟩ := stub.payload main (.inr pastLoader)
      have table : TabInv L0 (before.ms.1.view 0) := fun _ within => view_table before.ms.2 0 within
      have start := (Emitted.SpawnPrefix.start (output := output) (index := index + 1) table code frame)
      exact .inr (.inl ⟨next, (boundary.symm ▸ start).begin⟩)
    · have atMain : pointer = output.mainStartSite.entry := by
        change index + 1 = output.starts.length at last
        rw [boundary]
        simp only [last, Emitted.mainStartSite, ImageStartSite.entry, Nat.mul_zero, Nat.add_zero]
      rw [atMain] at running stub
      right
      right
      change ImageIRState output E O history ⟨before.ms, before.ths.set 0 (some (IR.step pointer))⟩ state
      rw [atMain]
      exact (matched.decode_start_stub unit hardware accepted duties output.mainStartSite main
        partition vacant mainSource.head (mainSource.contracts main) running stub).2
  · exact .inl ⟨finish, continued⟩

/-- A quiet scheduler step either continues main's guard, installs the
    next startup site, or enters main. Other issuers may change only
    bytes outside the active guard's read and write scope. -/
theorem ImageIRState.clone_guard_silent {history before after state body index control events}
    (matched : ImageIRState output E O history before state)
    (unit : ImageModelUnit output E) (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) (declared : index < output.starts.length)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingEntry output E history state))
    (vacant : body[0]? = some none) (running : before.ths[0]? = some (some control))
    (stub : ImageRootPhase output E history (before.ms.1.view 0) 0 control state)
    (mainSource : RootEntrySource E 0 state.m)
    (phase : output.AcceptedCloneContinuation index control (before.ms.1.view 0))
    (step : ProcessStep imageTSO actI before events after) (quiet : events = [])
    (targets : ∀ {issuer address expected replacement resume answer memory}, issuer ≠ 0 →
      before.ths[issuer]? = some (some (.ask (.cas address expected replacement) resume)) →
      imageTSO.ans before.ms issuer (.cas address expected replacement) answer memory →
      output.image.Y.lo ≤ address.toNat ∧ address.toNat + 8 ≤ 2 ^ 64) :
    ∃ residual, after.ths[0]? = some (some residual) ∧
      (output.AcceptedCloneContinuation index residual (after.ms.1.view 0) ∨
        (index + 1 < output.starts.length ∧ output.SpawnPrefix (index + 1) residual (after.ms.1.view 0)) ∨
        ImageIRState output E O history after state) := by
  obtain ⟨finish, ⟨scope⟩⟩ := phase
  have preserve (same : after.ths[0]? = before.ths[0]?)
      (memory : GleichAuf (imageRootReads output 0) (after.ms.1.view 0) (before.ms.1.view 0)) :
      ∃ residual, after.ths[0]? = some (some residual) ∧
        output.AcceptedCloneContinuation index residual (after.ms.1.view 0) := by
    refine ⟨control, same.trans running, finish, ⟨scope.transport ?_ ?_⟩⟩
    · exact fun byte inside => ⟨(memory byte inside).1, (memory byte inside).2.1⟩
    · exact fun byte inside => (memory byte (.inl inside)).2.2
  have live := (List.getElem?_eq_some_iff.mp running).1
  cases step with
  | tau flushed =>
    obtain ⟨residual, active, kept⟩ := preserve rfl (matched.flush_root_reads flushed 0)
    exact ⟨residual, active, .inl kept⟩
  | @priv issuer current _ selected moved =>
    by_cases own : issuer = 0
    · subst issuer
      have same := Option.some.inj (Option.some.inj (selected.symm.trans running))
      subst current
      cases control with
      | next pointer =>
        cases moved
        have advanced := matched.clone_guard_decode unit hardware accepted duties declared partition vacant
          running stub mainSource ⟨finish, ⟨scope⟩⟩
        exact ⟨_, List.getElem?_set_self live, advanced.2⟩
      | ask | fault | unk => cases moved
    · obtain ⟨residual, active, kept⟩ := preserve (List.getElem?_set_ne own) (fun byte _ => GleichAt.refl _ byte)
      exact ⟨residual, active, .inl kept⟩
  | @ask issuer current next request resume answer memory selected asked ordinary replied continued =>
    by_cases own : issuer = 0
    · subst issuer
      have same := Option.some.inj (Option.some.inj (selected.symm.trans running))
      subst current
      cases control with
      | next | fault | unk => cases asked
      | ask operation continuation =>
        cases asked
        cases continued
        exact ⟨_, List.getElem?_set_self live, .inl ⟨finish, scope.answer replied⟩⟩
    · have stable := image_startup_other_answer own selected asked replied quiet targets
      obtain ⟨residual, active, kept⟩ := preserve (List.getElem?_set_ne own) stable
      exact ⟨residual, active, .inl kept⟩
  | exit | cloneNo | clone => cases quiet

/-- A gate with the compiled world and result-area access can run
    concurrently with the startup of any other root. -/
theorem ImageIRState.other_gate_keeps_root {history ir state memory issuer request answer}
    (matched : ImageIRState output E O history ir state) {thread : Nat} {writes : W → Prop}
    (different : thread ≠ issuer)
    (answered : imageTSO.ans ir.ms issuer (.sys request) answer memory)
    (regions : ∀ byte, writes byte → imageStackFootprint output issuer byte ∨ InWelt output.image.Y byte)
    (keeps : request ≠ cloneReq → Kern.ans request (ir.ms.1.view issuer) answer (memory.1.view issuer) →
      NurIn writes (ir.ms.1.view issuer) (memory.1.view issuer)) :
    GleichAuf (imageRootReads output thread) (memory.1.view thread) (ir.ms.1.view thread) := by
  apply matched.other_host_keeps_root different answered
  intro ordinary reply byte accessible
  apply (keeps ordinary reply).gleichAt
  intro written
  rcases regions byte written with issuerStack | world
  · rcases accessible with ownStack | code
    · exact different (imageStackFootprint_disjoint ownStack issuerStack)
    · exact (Nat.not_le_of_lt code) ((Nat.le_add_right _ _).trans issuerStack.2.1)
  · exact (Nat.not_le_of_lt (imageRootReads_before_world accessible)) world.1

/-- The declared gate can change the world or its issuing stack. Both
    regions are disjoint from the stack of an unallocated worker. -/
theorem ImageIRState.gate_keeps_dormant_stack {history ir state memory issuer request answer resume}
    (matched : ImageIRState output E O history ir state) {worker : Nat} {writes : W → Prop}
    (dormant : ir.ths.length ≤ worker)
    (running : ir.ths[issuer]? = some (some (.ask (.sys request) resume)))
    (answered : imageTSO.ans ir.ms issuer (.sys request) answer memory)
    (regions : ∀ byte, writes byte → imageStackFootprint output issuer byte ∨ InWelt output.image.Y byte)
    (keeps : request ≠ cloneReq → Kern.ans request (ir.ms.1.view issuer) answer (memory.1.view issuer) →
      NurIn writes (ir.ms.1.view issuer) (memory.1.view issuer)) :
    GleichAuf (imageStackFootprint output worker) ir.ms.1.m memory.1.m := by
  have issuerBound := (List.getElem?_eq_some_iff.mp running).1
  have separate : issuer ≠ worker := Nat.ne_of_lt (issuerBound.trans_le dormant)
  apply matched.host_keeps_dormant_stack dormant answered
  intro ordinary reply byte stack
  refine ((keeps ordinary reply).gleichAt ?_).symm
  intro written
  rcases regions byte written with issuerStack | world
  · exact separate (imageStackFootprint_disjoint issuerStack stack)
  · exact (Nat.not_le_of_lt (imageStackFootprint_before_world stack)) world.1

/-- The exact futex host contract leaves a dormant worker frame intact. -/
theorem ImageIRState.futex_keeps_dormant_stack {history ir state memory issuer address mode value answer}
    (matched : ImageIRState output E O history ir state) {worker : Nat}
    (dormant : ir.ths.length ≤ worker) (host : ImageFutexAnswers) (known : mode = 128 ∨ mode = 129)
    (answered : imageTSO.ans ir.ms issuer (.sys (futexReq address mode value)) answer memory) :
    GleichAuf (imageStackFootprint output worker) ir.ms.1.m memory.1.m := by
  apply matched.host_keeps_dormant_stack dormant answered
  intro _ response byte _
  rw [(host.unchanged address mode value answer _ _ known response).1]
  exact GleichAt.refl _ _

/-- The actual first host observation starts the first declared worker.
    The certificate retains its complete memory-only spawn prefix for
    the same view and the same continuation. -/
theorem LoadedIRImage.first_spawn_prefix {memory : imageTSO.St} (loaded : LoadedIRImage output memory)
    (declared : 0 < output.starts.length) {before after : Cfg imageTSO (Res T)}
    {steps : Nat} {events : List Ev}
    (path : ProcessPrefix imageTSO actI (output.irEntry memory) [] steps before)
    (observed : ProcessStep imageTSO actI before events after) (visible : events ≠ []) :
    let parent : T := ⟨BitVec.ofNat 64 codeBase + BitVec.ofNat 64 (16 * 2), BitVec.ofNat 64 output.image.fp0⟩
    let child : T := ⟨BitVec.ofNat 64 (codeBase + 16 * (10 * output.starts.length + startLen)),
      BitVec.ofNat 64 (output.image.fp0 + 8 * output.image.Ks)⟩
    let control : Res T := .ask (.sys cloneReq) (fun answer =>
      opt answer fun pair => if pair.1 = 0 then .next child else ret1 parent pair.1)
    before.ths[0]? = some (some control) ∧ output.SpawnPrefix 0 control (before.ms.1.view 0) := by
  intro parent child control
  obtain ⟨count, expected, reference, waiting⟩ := loaded.firstWorkerReference declared
  obtain ⟨_, _, _, _, initialMemory, finalMemory, covers⟩ := loaded.silentEntry path
  obtain ⟨_, _, hit⟩ := covers expected count cloneReq _ reference waiting
  obtain ⟨_, reached⟩ := hit observed visible
  let entry : T := ⟨BitVec.ofNat 64 codeBase, BitVec.ofNat 64 output.image.fp0⟩
  obtain ⟨residual, ready, executed⟩ := reference.solo (start := entry) rfl
  have atRequest : expected.ths[0]? = some (some control) := by rw [waiting]; rfl
  have same : residual = control := Option.some.inj (List.cons.inj (ready.symm.trans waiting)).1
  subst residual
  have currentView := finalMemory.symm.trans (congrArg (fun cfg => cfg.ms.1) reached)
  have initialFrame := bild_initialized_frames_u output.initialValid output.emission output.funktionen_voll
    loaded.payload 0 (Nat.zero_le _)
  refine ⟨(congrArg (fun cfg => cfg.ths[0]?) reached).trans atRequest,
    ⟨memory.1.m, expected.ms.1, memory.2.1, output.loaded_code loaded.payload, ?_, ?_, ?_⟩⟩
  · simpa only [Nat.mul_zero, Nat.add_zero] using initialFrame
  · simpa only [initialMemory, entry, Nat.mul_zero, Nat.add_zero] using executed
  · rw [currentView]
    exact fun byte _ => GleichAt.refl _ byte

/-- The negative answer to an actual emitted clone keeps GX unchanged.
    The IR receives the real error word at its generated parent
    continuation and records the matching internal observation. -/
theorem ImageIRState.observe_refused_spawn {history before after state body index request resume id extra}
    (matched : ImageIRState output E O history before state)
    (unit : ImageModelUnit output E)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingEntry output E history state))
    (vacant : body[0]? = some none) (declared : index < output.starts.length)
    (running : before.ths[0]? = some (some (.ask (.sys request) resume)))
    (spawn : output.SpawnPrefix index (.ask (.sys request) resume) (before.ms.1.view 0))
    (refused : id.toInt < 0)
    (observed : ProcessStep imageTSO actI before [(0, cloneReq, some (id, extra))] after) :
    ImageIRState output E O (history ++ [(0, cloneReq, some (id, extra))]) after state ∧
      ImageObservation output E O state state after (0, cloneReq, some (id, extra)) ∧
      ∃ control, after.ths[0]? = some (some control) ∧ output.CloneRefusal control (after.ms.1.view 0) := by
  rw [spawn.host_request declared] at running
  have pending := partition.pending_control vacant running
  rcases pending with root | entering
  · obtain ⟨related, event⟩ := matched.refused_clone partition vacant
      (output.spawn_parent_site declared) running root.1 root.2 refused observed
    obtain ⟨resumed, stops⟩ := output.clone_refusal_of_observation unit declared refused observed running root.1
    exact ⟨related, event, _, resumed, stops⟩
  · obtain ⟨phase⟩ := entering
    exact (IRContinuation.noHost phase.scope.running).elim

end Gabbro.Stage0
