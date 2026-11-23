module

public import Stage0.Senke.Bild.Ruf.RuntimeMemory
import Stage0.Senke.Bild.Mehr.StoreBuffer

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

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
  have response := answered.2
  change (if request = cloneReq then _ else _) at response
  split at response
  · rw [response.1]
    exact fun byte _ => GleichAt.refl _ byte
  · rename_i ordinary
    intro byte stack
    have before := TSt.view_agrees_at (state := ir.ms.1) (issuer := issuer) (byte := byte)
      (fun _ pending => matched.unallocated_stack_not_buffered dormant pending stack)
    have after := TSt.view_agrees_at (state := memory.1) (issuer := issuer) (byte := byte)
      (fun store pending => matched.unallocated_stack_not_buffered dormant
        (show store ∈ ir.ms.1.buf issuer from response.2 ▸ pending) stack)
    exact before.symm.trans ((keeps ordinary response.1 byte stack).trans after)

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
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingRoot output E history state))
    (vacant : body[0]? = some none) (declared : index < output.starts.length)
    (running : before.ths[0]? = some (some (.ask (.sys request) resume)))
    (spawn : output.SpawnPrefix index (.ask (.sys request) resume) (before.ms.1.view 0))
    (refused : id.toInt < 0)
    (observed : ProcessStep imageTSO actI before [(0, cloneReq, some (id, extra))] after) :
    ImageIRState output E O (history ++ [(0, cloneReq, some (id, extra))]) after state ∧
      ImageObservation output E O state state after (0, cloneReq, some (id, extra)) := by
  rw [spawn.host_request declared] at running
  have pending := partition.pending_control vacant running
  rcases pending with root | entering
  · exact matched.refused_clone partition vacant (output.spawn_parent_site declared) running root refused observed
  · obtain ⟨phase⟩ := entering
    exact (IRContinuation.noHost phase.running).elim

end Gabbro.Stage0
