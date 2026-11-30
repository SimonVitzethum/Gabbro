module

public import Core.Ast.LowLevel.Mem.Proofs.GuestMemory

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher

/-- A running guest either commits one byte action or proceeds without a memory effect. -/
inductive GuestRunAction (h : Katalog.Umgebung) (u : VirtUnit) (grants : List Strecke)
    (c : Kontext) (core slot : Nat) (config : VirtConfig) (time : Nat) :
    MemState → Option (SchrittSpur Nat UInt8) → MemState → Prop where
  | memory {s address access trace next}
      (step : GuestMemoryStep h u grants time s c core slot config address access trace next) :
      GuestRunAction h u grants c core slot config time s (some trace) next
  | proceed {s request} (step : BoundVirtStep h u s c core slot config request .proceed) :
      GuestRunAction h u grants c core slot config time s none s

/-- A prefix of non-exit guest actions on one stage-two binding. Requests that proceed
    without a memory effect leave no memory trace. The next outside action is taken only
    after the preceding action commits. -/
inductive GuestRunPrefix (h : Katalog.Umgebung) (u : VirtUnit) (grants : List Strecke)
    (c : Kontext) (core slot : Nat) (config : VirtConfig) :
    Nat → MemState → List (SchrittSpur Nat UInt8) → MemState → Prop
  | nil (time : Nat) (s : MemState) : GuestRunPrefix h u grants c core slot config time s [] s
  | cons {time s mid next trace traces}
      (step : GuestRunAction h u grants c core slot config time s trace mid)
      (tail : GuestRunPrefix h u grants c core slot config (time + 1) mid traces next) :
      GuestRunPrefix h u grants c core slot config time s (trace.toList ++ traces) next

/-- A recorded graph byte has both a stage-two translation and a live loader grant. -/
def GuestRunByteAllowed (h : Katalog.Umgebung) (u : VirtUnit) (grants : List Strecke)
    (s : MemState) (c : Kontext) (core slot : Nat) (config : VirtConfig) (byte : Nat) : Prop :=
  ∃ address right physical generation,
    BoundVirtStep h u s c core slot config (.memory address right)
      (.translated physical generation) ∧ GuestByteBinding grants s c physical byte

/-- All host carriers outside the graph are preserved throughout a finite guest prefix.
    Only the prefix's authorized byte events extend the graph. If its next request exits,
    the resume point is the continuation of the original host frame. -/
def GuestRunFrameAussage : Prop :=
  ∀ {k h u grants c core slot config time s traces next},
    VirtUnitAussage k h u → GuestRunPrefix h u grants c core slot config time s traces next →
    next = { s with graph := next.graph } ∧
    next.graph.ev = s.graph.ev ++
      (traces.flatMap SchrittSpur.speicher).map (fun event => ⟨event.1, event.2⟩) ∧
    (∀ trace ∈ traces, trace.aussen = [] ∧
      ∀ event ∈ trace.speicher, GuestRunByteAllowed h u grants s c core slot config event.2.ort) ∧
    (∀ request resume reason,
      BoundVirtStep h u next c core slot config request (.exit resume reason) →
      resume = (s.lokal c).pc + 1)

theorem guestRunFrame : GuestRunFrameAussage := by
  intro k h u grants c core slot config time s traces next row run
  have invariant :
      next = { s with graph := next.graph } ∧
      next.graph.ev = s.graph.ev ++
        (traces.flatMap SchrittSpur.speicher).map (fun event => ⟨event.1, event.2⟩) ∧
      (∀ trace ∈ traces, trace.aussen = [] ∧
        ∀ event ∈ trace.speicher, GuestRunByteAllowed h u grants s c core slot config event.2.ort) := by
    induction run with
    | nil time state =>
      exact ⟨rfl, (List.append_nil _).symm, fun _ mem => (List.not_mem_nil mem).elim⟩
    | @cons time s mid next trace traces action _ ih =>
      cases action with
      | @memory address access trace _ step =>
        obtain ⟨_, _, physical, generation, byte, _, _, _, _, _, _, _, _, _, _, translated, binding, _,
          noOutside, frame, memory, locations⟩ := guestMemoryIsolation row step
        obtain ⟨tailFrame, tailGraph, tailAuthority⟩ := ih
        refine ⟨tailFrame.trans (congrArg (fun state : MemState => { state with graph := next.graph })
          frame), ?_, ?_⟩
        · simp only [Option.toList, List.cons_append, List.nil_append]
          rw [tailGraph, memory.viele.ev, List.flatMap_cons, List.map_append, List.append_assoc]
        · intro item member
          rcases List.mem_cons.mp member with rfl | mem
          · refine ⟨noOutside, ?_⟩
            intro event eventMem
            rw [locations event eventMem]
            exact ⟨address, access.right, physical, generation, translated, binding⟩
          · obtain ⟨outside, authority⟩ := tailAuthority item mem
            refine ⟨outside, ?_⟩
            intro event eventMem
            have held := authority event eventMem
            rw [frame] at held
            exact held
      | proceed _ => exact ih
  obtain ⟨frame, graph, authority⟩ := invariant
  refine ⟨frame, graph, authority, ?_⟩
  intro request resume reason exits
  have resumePc := (stageTwoIsolation k h u next c core slot config row).2.1 _ _ _ exits
  rw [frame] at resumePc
  exact resumePc

/-- The prefix and exit premises hold jointly, with a committed load followed by a rights exit. -/
def GuestRunFrameErfuellbarAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (u : VirtUnit) (code : List MemInstruction)
    (start : AussenStart) (s : MemState) (config : VirtConfig)
    (trace : SchrittSpur Nat UInt8) (next : MemState),
    Hardware k h ∧ VirtUnitAussage k h u ∧ (memProgram k code).ZulStart h start ∧
    Annahme.Akzeptiert (memProgram k code) ∧
    (memProgram k code).system.ImplErreichbar (I.startzustand (memProgram k code) start).2 s ∧
    GuestRunPrefix h u start.regions entryContext 0 0 config 2 s [trace] next ∧
    BoundVirtStep h u next entryContext 0 0 config (.memory 0 .write) (.exit 3 (.memoryFault 0 .write .rights))

theorem guestRunFrame_erfuellbar : GuestRunFrameErfuellbarAussage := by
  obtain ⟨k, h, u, code, start, s, config, _, trace, next, hardware, row, admitted, accepted,
    _, reach, read, exit⟩ := guestMemory_erfuellbar
  have run := GuestRunPrefix.cons (.memory read) (.nil _ _)
  have frame := (guestRunFrame row run).1
  refine ⟨k, h, u, code, start, s, config, trace, next, hardware, row, admitted, accepted, reach, run, ?_⟩
  rw [frame]
  exact exit.1

end Gabbro.Core.Ast.LowLevel
