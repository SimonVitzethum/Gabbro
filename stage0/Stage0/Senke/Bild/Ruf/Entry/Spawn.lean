module

public import Stage0.Senke.Images.Correctness
public import Stage0.Senke.Bild.Emitted
public import Stage0.Senke.Bild.Mehr.Ort.SpawnReference
public import Stage0.Senke.Bild.Ruf.StartSite
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz
  Gabbro.Grammatik.Parser.UebersetzeAllg Senke Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)} {memory : imageTSO.St}


/-- At any installed spawn site, the exact code and the startup stack
    determine the next host request and both relocated child operands. -/
theorem Emitted.workerReference (output : Emitted src reserve options)
    {view : Mem} (table : TabInv L0 view)
    (code : BytesAt view codeBase (output.image.code.flatMap encII))
    (frame : FrameOK view (BitVec.ofNat 64 output.image.fp0) output.image.Ks)
    {j : Nat} (declared : j < output.starts.length) :
    let pc := BitVec.ofNat 64 (codeBase + 16 * (10 * j))
    let parent : T := ⟨pc + BitVec.ofNat 64 (16 * 2), BitVec.ofNat 64 output.image.fp0⟩
    let child : T := ⟨BitVec.ofNat 64 (codeBase + 16 * (10 * output.starts.length + startLen + startLen * j)),
      BitVec.ofNat 64 (output.image.fp0 + 8 * (output.image.Ks * (j + 1)))⟩
    ∃ (count : Nat) (expected : Cfg (SC L0) (Res T)),
      BildMehr.SCMemoryPrefix L0 ⟨⟨view, table⟩, [some (.next ⟨pc, parent.fp⟩)]⟩ count expected ∧
      expected.ths = [some (.ask (.sys cloneReq) fun answer =>
        opt answer fun pair => if pair.1 = 0 then .next child else ret1 parent pair.1)] ∧
      ∀ {control : Res T} {actual : Mem}, BildMehr.SoloLauf ⟨pc, parent.fp⟩ view control actual →
        BildMehr.MemoryScopedControl (imageRootReads output 0) (imageStackFootprint output 0) control ∨
          control = .ask (.sys cloneReq) (fun answer =>
            opt answer fun pair => if pair.1 = 0 then .next child else ret1 parent pair.1) := by
  intro pc parent child
  obtain ⟨placed, far, scratchFits, slotsFit, entryFits, stackFits⟩ := output.loaded_spawn_site code declared
  obtain ⟨count, prepared, preserved, ran, confined⟩ :=
    BildMehr.spawnSite_reference table placed frame far (by omega) slotsFit entryFits stackFits
  have fpValue : (BitVec.ofNat 64 output.image.fp0).toNat = output.image.fp0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ownFrame : inSlots parent.fp 0 output.image.Ks = imageStackFootprint output 0 := by
    funext byte
    apply propext
    simp only [parent, inSlots, fpValue, imageStackFootprint, Nat.zero_le, true_and,
      Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.mul_one]
  have readFrame : ∀ byte, inSlots parent.fp 0 output.image.Ks byte → imageRootReads output 0 byte :=
    fun byte inside => .inl (ownFrame ▸ inside)
  have readCode : ∀ byte : W, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * 10 →
      imageRootReads output 0 byte := by
    intro byte _ last
    exact .inr (last.trans_le (fpValue ▸ far.2.2))
  refine ⟨count, ⟨⟨prepared, preserved⟩, _⟩, ran, rfl, ?_⟩
  intro control actual solo
  rcases confined (imageRootReads output 0) readFrame readCode solo with inside | pending
  · exact .inl (Eq.mp (congrArg (fun writes => BildMehr.MemoryScopedControl (imageRootReads output 0) writes control)
      ownFrame) inside)
  · exact .inr pending

/-- The active spawn site retains one ordinary IR prefix and a proof
    memory agreeing with the issuer on the code and private frame. -/
def Emitted.SpawnPrefix (output : Emitted src reserve options) (index : Nat)
    (control : Res T) (view : Mem) : Prop :=
  ∃ initial localMemory, TabInv L0 initial ∧
    BytesAt initial codeBase (output.image.code.flatMap encII) ∧
    FrameOK initial (BitVec.ofNat 64 output.image.fp0) output.image.Ks ∧
    BildMehr.SoloLauf ⟨BitVec.ofNat 64 (codeBase + 16 * (10 * index)), BitVec.ofNat 64 output.image.fp0⟩
      initial control localMemory ∧
    BildMehr.GleichAuf (imageRootReads output 0) view localMemory

/-- A host control within the verified spawn prefix is the clone of
    that exact declared site, with its two generated continuations. -/
theorem Emitted.SpawnPrefix.host_request {index : Nat} (declared : index < output.starts.length)
    {request : Req} {resume : Ans → Res T} {view : Mem}
    (phase : output.SpawnPrefix index (.ask (.sys request) resume) view) :
    let parent : T := ⟨BitVec.ofNat 64 (codeBase + 16 * (10 * index + 2)), BitVec.ofNat 64 output.image.fp0⟩
    let child : T := ⟨BitVec.ofNat 64 (codeBase + 16 * (10 * output.starts.length + startLen + startLen * index)),
      BitVec.ofNat 64 (output.image.fp0 + 8 * (output.image.Ks * (index + 1)))⟩
    Res.ask (.sys request) resume = .ask (.sys cloneReq)
      (fun answer => opt answer fun pair => if pair.1 = 0 then .next child else ret1 parent pair.1) := by
  intro parent child
  obtain ⟨_, _, table, code, frame, solo, _⟩ := phase
  obtain ⟨_, _, _, _, confined⟩ := output.workerReference table code frame declared
  have control := (confined solo).resolve_left fun memoryOnly => Bool.false_ne_true memoryOnly.1
  have parentAddress : (⟨BitVec.ofNat 64 (codeBase + 16 * (10 * index)) + BitVec.ofNat 64 (16 * 2),
      BitVec.ofNat 64 output.image.fp0⟩ : T) = parent := by
    dsimp only [parent]
    rw [← BitVec.ofNat_add, Nat.mul_add, Nat.add_assoc]
  rw [parentAddress] at control
  exact control

/-- The parent continuation of a declared clone belongs to main's
    serialized startup program. -/
theorem Emitted.spawn_parent_site (output : Emitted src reserve options) {index : Nat}
    (declared : index < output.starts.length) :
    ImageRootInstruction output 0
      ⟨BitVec.ofNat 64 (codeBase + 16 * (10 * index + 2)), BitVec.ofNat 64 output.image.fp0⟩ := by
  refine ⟨by simp only [Nat.mul_zero, Nat.add_zero], 10 * index + 2, ?_, ?_, rfl⟩
  all_goals simp only [ite_true, startLen, Nat.zero_add]; omega

/-- A live physical control with a vacant body slot has its exact
    pending-phase certificate. -/
theorem ImageRuntimePartition.pending_control
    {history machine state footprint body pending thread control}
    (partition : ImageRuntimePartition footprint output E O history machine state body pending)
    (vacant : body[thread]? = some none) (running : machine.ths[thread]? = some (some control)) :
    pending (machine.ms.1.view thread) thread control := by
  rcases partition.2.2.2 thread with same | ⟨_, _, active, phase⟩
  · rw [vacant, running] at same
    cases same
  · rw [running] at active
    cases active
    exact phase

theorem Emitted.SpawnPrefix.start {view : Mem} {index : Nat} (table : TabInv L0 view)
    (code : BytesAt view codeBase (output.image.code.flatMap encII))
    (frame : FrameOK view (BitVec.ofNat 64 output.image.fp0) output.image.Ks) :
    output.SpawnPrefix index
      (.next ⟨BitVec.ofNat 64 (codeBase + 16 * (10 * index)), BitVec.ofNat 64 output.image.fp0⟩) view :=
  ⟨view, view, table, code, frame, BildMehr.soloLauf_start _ _, fun byte _ => BildMehr.GleichAt.refl _ byte⟩

theorem Emitted.SpawnPrefix.transport {index : Nat} {control : Res T} {view next : Mem}
    (phase : output.SpawnPrefix index control view)
    (unchanged : BildMehr.GleichAuf (imageRootReads output 0) next view) :
    output.SpawnPrefix index control next := by
  obtain ⟨initial, localMemory, table, code, frame, run, agrees⟩ := phase
  exact ⟨initial, localMemory, table, code, frame, run,
    fun byte used => (unchanged byte used).trans (agrees byte used)⟩

theorem Emitted.SpawnPrefix.begin {index : Nat} {view : Mem} {pointer : T}
    (phase : output.SpawnPrefix index (.next pointer) view) :
    output.SpawnPrefix index (step pointer) view := by
  obtain ⟨initial, localMemory, table, code, frame, run, agrees⟩ := phase
  exact ⟨initial, localMemory, table, code, frame, run.priv, agrees⟩

theorem Emitted.SpawnPrefix.answer_memory {index : Nat} (declared : index < output.starts.length)
    {before after : imageTSO.St} {request : Op} {resume : Ans → Res T} {reply : Ans}
    (phase : output.SpawnPrefix index (.ask request resume) (before.1.view 0))
    (ordinary : BildMehr.istSpeicherOp request = true)
    (answered : imageTSO.ans before 0 request reply after) :
    output.SpawnPrefix index (resume reply) (after.1.view 0) := by
  obtain ⟨initial, localMemory, table, code, frame, run, agrees⟩ := phase
  obtain ⟨_, _, _, _, classify⟩ := output.workerReference table code frame declared
  rcases classify run with access | clone
  · obtain ⟨updated, continued, preserved⟩ := run.answer_tso agrees access.2.1 ordinary answered.1
    exact ⟨initial, updated, table, code, frame, continued, preserved⟩
  · cases clone
    cases ordinary

/-- Advance a scoped certificate at the exact issuing control.
    Other threads and buffer drains need only keep its stack and code view. -/
theorem image_scoped_silent_step {certificate : Res T → Mem → Prop} {thread : Nat}
    {before after : Cfg imageTSO (Res T)} {previous : Res T} {events : List Ev}
    (phase : certificate previous (before.ms.1.view thread))
    (active : before.ths[thread]? = some (some previous))
    (step : ProcessStep imageTSO actI before events after) (quiet : events = [])
    (transport : ∀ {control current next}, certificate control current →
      BildMehr.GleichAuf (imageRootReads output thread) next current → certificate control next)
    (beginStep : ∀ {pointer memory}, certificate (.next pointer) memory →
      certificate (IR.step pointer) memory)
    (answerStep : ∀ {first next : imageTSO.St} {operation continuation reply},
      certificate (.ask operation continuation) (first.1.view thread) → operation.special = false →
      imageTSO.ans first thread operation reply next → certificate (continuation reply) (next.1.view thread))
    (flushed : after.ths[thread]? = before.ths[thread]? → imageTSO.tau before.ms after.ms →
      BildMehr.GleichAuf (imageRootReads output thread) (after.ms.1.view thread) (before.ms.1.view thread))
    (otherAnswer : ∀ {issuer control request resume answer}, after.ths[thread]? = before.ths[thread]? →
      issuer ≠ thread → before.ths[issuer]? = some (some control) → actI control = .ask request resume →
      imageTSO.ans before.ms issuer request answer after.ms → lbl issuer request answer = [] →
      BildMehr.GleichAuf (imageRootReads output thread) (after.ms.1.view thread) (before.ms.1.view thread)) :
    ∃ control, after.ths[thread]? = some (some control) ∧ certificate control (after.ms.1.view thread) := by
  have untouched (same : after.ths[thread]? = before.ths[thread]?)
      (stable : BildMehr.GleichAuf (imageRootReads output thread) (after.ms.1.view thread) (before.ms.1.view thread)) :
      ∃ control, after.ths[thread]? = some (some control) ∧ certificate control (after.ms.1.view thread) :=
    ⟨previous, same.trans active, transport phase stable⟩
  have indexPresent := (List.getElem?_eq_some_iff.mp active).1
  cases step with
  | tau flush => exact untouched rfl (flushed rfl flush)
  | @priv issuer control _ found moved =>
    by_cases own : issuer = thread
    · subst issuer
      have exactControl := Option.some.inj (Option.some.inj (found.symm.trans active))
      subst control
      cases previous with
      | next pointer =>
        cases moved
        exact ⟨_, List.getElem?_set_self indexPresent, beginStep phase⟩
      | ask | fault | unk => cases moved
    · exact untouched (List.getElem?_set_ne own) (fun byte _ => BildMehr.GleichAt.refl _ byte)
  | @ask issuer control next operation continuation reply memory found asked ordinary answered advanced =>
    by_cases own : issuer = thread
    · subst issuer
      have exactControl := Option.some.inj (Option.some.inj (found.symm.trans active))
      subst control
      cases previous with
      | next | fault | unk => cases asked
      | ask request resume =>
        cases asked
        cases advanced
        exact ⟨_, List.getElem?_set_self indexPresent, answerStep phase ordinary answered⟩
    · have same : (before.ths.set issuer (some next))[thread]? = before.ths[thread]? := List.getElem?_set_ne own
      exact untouched same (otherAnswer same own found asked answered quiet)
  | exit | cloneNo | clone => cases quiet

/-- Preserve the verified path to the next clone during silent steps. -/
theorem Emitted.SpawnPrefix.silent_step {index : Nat} (declared : index < output.starts.length)
    {before after : Cfg imageTSO (Res T)} {previous : Res T} {events : List Ev}
    (phase : output.SpawnPrefix index previous (before.ms.1.view 0))
    (active : before.ths[0]? = some (some previous))
    (step : ProcessStep imageTSO actI before events after) (quiet : events = [])
    (flushed : after.ths[0]? = before.ths[0]? → imageTSO.tau before.ms after.ms →
      BildMehr.GleichAuf (imageRootReads output 0) (after.ms.1.view 0) (before.ms.1.view 0))
    (otherAnswer : ∀ {issuer control request resume answer}, after.ths[0]? = before.ths[0]? →
      issuer ≠ 0 → before.ths[issuer]? = some (some control) → actI control = .ask request resume →
      imageTSO.ans before.ms issuer request answer after.ms → lbl issuer request answer = [] →
      BildMehr.GleichAuf (imageRootReads output 0) (after.ms.1.view 0) (before.ms.1.view 0)) :
    ∃ control, after.ths[0]? = some (some control) ∧ output.SpawnPrefix index control (after.ms.1.view 0) := by
  refine image_scoped_silent_step phase active step quiet Emitted.SpawnPrefix.transport Emitted.SpawnPrefix.begin ?_ flushed otherAnswer
  intro first next operation continuation reply current ordinary answered
  apply current.answer_memory declared _ answered
  obtain ⟨_, _, table, code, frame, path, _⟩ := current
  obtain ⟨_, _, _, _, classify⟩ := output.workerReference table code frame declared
  rcases classify path with access | clone
  · exact access.1
  · cases clone
    exact ((by decide : ¬ (Op.sys cloneReq).special = false) ordinary).elim

/-- Select the main thread's actual local controls from an arbitrarily
    interleaved silent path through a single installed spawn site. -/
theorem Emitted.SpawnPrefix.follow_silent {index : Nat} (declared : index < output.starts.length)
    {start finish : Cfg imageTSO (Res T)} {control : Res T} {count : Nat}
    (path : ProcessPrefix imageTSO actI start [] count finish)
    (running : start.ths[0]? = some (some control))
    (phase : output.SpawnPrefix index control (start.ms.1.view 0))
    (stable : ∀ {before after : Cfg imageTSO (Res T)} {steps : Nat},
      ProcessPrefix imageTSO actI start [] steps before →
      ProcessStep imageTSO actI before [] after → after.ths[0]? = before.ths[0]? →
      BildMehr.GleichAuf (imageRootReads output 0) (after.ms.1.view 0) (before.ms.1.view 0)) :
    ∃ residual, finish.ths[0]? = some (some residual) ∧ output.SpawnPrefix index residual (finish.ms.1.view 0) := by
  suffices follow : ∀ {before after : Cfg imageTSO (Res T)} {events : List Ev} {steps : Nat},
      ProcessPrefix imageTSO actI before events steps after → events = [] →
      ∀ {prior current}, ProcessPrefix imageTSO actI start [] prior before →
        before.ths[0]? = some (some current) → output.SpawnPrefix index current (before.ms.1.view 0) →
        ∃ residual, after.ths[0]? = some (some residual) ∧ output.SpawnPrefix index residual (after.ms.1.view 0)
    from follow path rfl (.nil start) running phase
  intro before after events steps execution
  induction execution with
  | nil =>
    intro _ _ _ _ active activePhase
    exact ⟨_, active, activePhase⟩
  | cons step _ ih =>
    intro quiet prior current earlier active activePhase
    obtain ⟨first, rest⟩ := List.append_eq_nil_iff.mp quiet
    have silent := first ▸ step
    obtain ⟨residual, ready, remaining⟩ := activePhase.silent_step declared active step first
      (fun same _ => stable earlier silent same) (fun same _ _ _ _ _ => stable earlier silent same)
    exact ih rest (earlier.trans (.ofStep silent)) ready remaining

/-- A successful reply preserves the startup scope through the guard,
    and identifies the exact instruction where the following site begins. -/
theorem Emitted.after_spawn_reply {index : Nat} {view savedView : Mem} {savedPointer : T} {id : W}
    (declared : index < output.starts.length) (positive : 0 < id.toInt)
    (table : TabInv L0 view) (loaded : BytesAt view codeBase (output.image.code.flatMap encII))
    (frame : FrameOK view (BitVec.ofNat 64 output.image.fp0) output.image.Ks) :
    let fp := BitVec.ofNat 64 output.image.fp0
    let pc := BitVec.ofNat 64 (codeBase + 16 * (10 * index))
    let parent : T := ⟨pc + BitVec.ofNat 64 (16 * 2), fp⟩
    BildMehr.RunP (ret1 parent id) view (.next savedPointer) savedView →
    ∀ {control : Res T} {current : Mem}, BildMehr.SoloLauf savedPointer savedView control current →
      BildMehr.HostFreeControl (imageRootReads output 0) (imageStackFootprint output 0) control ∨
      ∃ boundary, TabInv L0 boundary ∧ BytesAt boundary codeBase (output.image.code.flatMap encII) ∧
        FrameOK boundary fp output.image.Ks ∧
        BildMehr.SoloLauf ⟨BitVec.ofNat 64 (codeBase + 16 * (10 * (index + 1))), fp⟩
          boundary control current := by
  intro fp pc parent stored control current path
  obtain ⟨pointer, bytes, _⟩ := (output.clone_reply_boundary (id := id) declared loaded frame).2 stored
  rw [pointer, bytes] at path
  rcases output.clone_guard_progress declared positive table loaded frame path with
    inside | ⟨boundary, continued, invariant, code, wholeFrame⟩
  · exact .inl inside
  · exact .inr ⟨boundary, invariant, code, wholeFrame, continued⟩

/-- After a successful guard, the next worker reuses the first worker's
    certificate with the exact new site and memory. -/
theorem Emitted.next_spawn_prefix {index : Nat} {view savedView : Mem} {savedPointer : T} {id : W}
    (nextDeclared : index + 1 < output.starts.length) (positive : 0 < id.toInt)
    (table : TabInv L0 view) (loaded : BytesAt view codeBase (output.image.code.flatMap encII))
    (frame : FrameOK view (BitVec.ofNat 64 output.image.fp0) output.image.Ks) :
    let fp := BitVec.ofNat 64 output.image.fp0
    let pc := BitVec.ofNat 64 (codeBase + 16 * (10 * index))
    let parent : T := ⟨pc + BitVec.ofNat 64 (16 * 2), fp⟩
    BildMehr.RunP (ret1 parent id) view (.next savedPointer) savedView →
    ∀ {control : Res T} {current : Mem}, BildMehr.SoloLauf savedPointer savedView control current →
      BildMehr.HostFreeControl (imageRootReads output 0) (imageStackFootprint output 0) control ∨
      output.SpawnPrefix (index + 1) control current := by
  intro fp pc parent stored control current path
  rcases output.after_spawn_reply (Nat.lt_of_succ_lt nextDeclared) positive table loaded frame stored path with
    inside | ⟨boundary, invariant, code, wholeFrame, continued⟩
  · exact .inl inside
  · exact .inr ⟨boundary, current, invariant, code, wholeFrame, continued,
      fun byte _ => BildMehr.GleichAt.refl _ byte⟩

/-- The successful final clone branches to main's actual call stub. -/
theorem Emitted.main_after_spawn_reply {index : Nat} {view savedView : Mem} {savedPointer : T} {id : W}
    (last : index + 1 = output.starts.length) (positive : 0 < id.toInt)
    (table : TabInv L0 view) (loaded : BytesAt view codeBase (output.image.code.flatMap encII))
    (frame : FrameOK view (BitVec.ofNat 64 output.image.fp0) output.image.Ks) :
    let fp := BitVec.ofNat 64 output.image.fp0
    let pc := BitVec.ofNat 64 (codeBase + 16 * (10 * index))
    let parent : T := ⟨pc + BitVec.ofNat 64 (16 * 2), fp⟩
    BildMehr.RunP (ret1 parent id) view (.next savedPointer) savedView →
    ∀ {control : Res T} {current : Mem}, BildMehr.SoloLauf savedPointer savedView control current →
      BildMehr.HostFreeControl (imageRootReads output 0) (imageStackFootprint output 0) control ∨
      ∃ boundary, TabInv L0 boundary ∧ BytesAt boundary codeBase (output.image.code.flatMap encII) ∧
        FrameOK boundary output.mainStartSite.entry.fp output.image.Ks ∧
        BildMehr.SoloLauf output.mainStartSite.entry boundary control current := by
  intro fp pc parent stored control current path
  have declared : index < output.starts.length := last ▸ Nat.lt_succ_self index
  rcases output.after_spawn_reply declared positive table loaded frame stored path with
    inside | ⟨boundary, invariant, code, wholeFrame, continued⟩
  · exact .inl inside
  · rw [last] at continued
    exact .inr ⟨boundary, invariant, code, wholeFrame, continued⟩

end Gabbro.Stage0
