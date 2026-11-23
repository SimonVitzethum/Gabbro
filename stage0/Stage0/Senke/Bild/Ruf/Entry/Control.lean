module

public import Stage0.Senke.Bild.Ruf.Entry.Body

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Runner Runner.IR Runner.Beweis Runner.Mach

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
    output E O history ir state body (ImagePendingRoot output E history state)
  related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
    ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
    state snapshots positions committed
  indices : ∀ i s, snapshots i = some s →
    (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s
  present : snapshots thread = some snapshot
  controlAt : snapshot.r = control

/-- Every live physical slot selects its actual root, prologue or
    registered body certificate in the runtime partition. -/
theorem ImageIRState.active_control {history ir state thread control}
    (matched : ImageIRState output E O history ir state)
    (running : ir.ths[thread]? = some (some control)) :
    Nonempty (ImageRegisteredBody output E O history ir state thread control) ∨
      ImagePendingRoot output E history state (ir.ms.1.view thread) thread control := by
  obtain ⟨body, partition⟩ := matched.runtime
  rcases partition.2.2.2 thread with same | ⟨pending, _, active, root⟩
  · have ready := same.trans running
    rcases partition.2.2.1 with ⟨empty, _⟩ | ⟨snapshots, positions, committed, related, indices⟩
    · exact (empty thread control ready).elim
    · obtain ⟨snapshot, present⟩ := related.lebend thread control ready
      exact .inl ⟨⟨body, snapshots, positions, committed, snapshot, partition, related,
        indices, present, related.zustand_eq present ready⟩⟩
  · have exactControl := Option.some.inj (Option.some.inj (active.symm.trans running))
    exact .inr (exactControl ▸ root)

/-- The control that exposes the actual final IR event. -/
def IRTerminalControl (events : List Ev) (ending : Ende) (thread : Nat) (control : Res T) : Prop :=
  (events = [] ∧ Runner.Mach.Res.ende control = some ending) ∨
    ∃ request resume, control = .ask (.sys request) resume ∧ request.nr.toNat = NR_EXIT_GROUP ∧
      events = [(thread, request, none)] ∧ ending = .exit request.a1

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
  rcases matched.active_control active with registered | pending
  · exact .inl registered
  · rcases pending with stub | prologue
    · exact .inr stub
    · obtain ⟨phase⟩ := prologue
      exact (IRContinuation.no_terminal phase.running ready).elim

/-- The remaining quiet steps have the exact real IR arguments needed
    by the source-backed rules for startup and shared operations. -/
inductive ImageQuietBoundary (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (history : List Ev) (before : Cfg imageTSO (Res T)) (state : FadenMaschine (declOf output.compiled.unit).mitRuhe) :
    Cfg imageTSO (Res T) → Prop where
  | stubDecode {thread pointer body}
      (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
        output E O history before state body (ImagePendingRoot output E history state))
      (vacant : body[thread]? = some none) (running : before.ths[thread]? = some (some (.next pointer)))
      (phase : ImageRootPhase output E history (before.ms.1.view thread) thread (.next pointer) state)
      (outside : ¬ ImageRootInstruction output thread pointer) :
      ImageQuietBoundary output E O history before state
        ⟨before.ms, before.ths.set thread (some (IR.step pointer))⟩
  | stubMemory {thread request resume answer memory body}
      (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
        output E O history before state body (ImagePendingRoot output E history state))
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

private theorem ImageIRState.dispatch_memory {history before state thread request resume answer memory}
    (matched : ImageIRState output E O history before state)
    (running : before.ths[thread]? = some (some (.ask request resume)))
    (ordinary : ReadOrStore request)
    (answered : imageTSO.ans before.ms thread request answer memory) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    ImageIRState output E O history after state ∨ ImageQuietBoundary output E O history before state after := by
  rcases matched.private_answer running ordinary answered with advanced |
    ⟨body, partition, vacant, stub⟩ | ⟨body, snapshots, positions, committed, snapshot, partition,
      related, indices, present, control, outside⟩
  · exact .inl advanced.2
  · exact .inr (.stubMemory partition vacant running stub ordinary answered)
  · exact .inr (.bodyMemory ⟨body, snapshots, positions, committed, snapshot, partition,
      related, indices, present, control⟩ outside ordinary answered)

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
      · by_cases site : ImageRootInstruction output thread pointer
        · exact .inl (matched.decode_stub partition vacant running stub site).2
        · exact .inr (.stubDecode partition vacant running stub site)
    | ask | fault | unk => cases action
  | ask running action ordinary answered continued =>
    rename_i thread control next request resume answer finalMemory
    cases control with
    | next | fault | unk => cases action
    | ask operation continuation =>
      cases action
      cases continued
      cases request with
      | rd | wr => exact matched.dispatch_memory running trivial answered
      | cas => exact .inr (.compareAndSwap running answered)
      | fp => exact .inr (.floating running answered)
      | sys => cases silent
  | exit | cloneNo | clone => cases silent

end Gabbro.Stage0
