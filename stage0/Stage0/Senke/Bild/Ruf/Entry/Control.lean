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

end Gabbro.Stage0
