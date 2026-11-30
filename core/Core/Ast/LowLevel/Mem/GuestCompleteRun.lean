module

public import Core.Ast.LowLevel.Mem.Proofs.GuestRun

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- A returning guest run consists of non-exit actions followed by a hardware exit. -/
def GuestRunExit (h : Katalog.Umgebung) (u : VirtUnit) (grants : List Strecke)
    (c : Kontext) (core slot : Nat) (config : VirtConfig) (time : Nat)
    (s : MemState) (traces : List (SchrittSpur Nat UInt8)) (last : MemState)
    (resume : Nat) (reason : VirtExit) : Prop :=
  GuestRunPrefix h u grants c core slot config time s traces last ∧
    ∃ request, BoundVirtStep h u last c core slot config request (.exit resume reason)

/-- A guest that does not return still has a non-exit action at every cut. -/
def GuestRunInfinite (h : Katalog.Umgebung) (u : VirtUnit) (grants : List Strecke)
    (c : Kontext) (core slot : Nat) (config : VirtConfig) (time : Nat)
    (states : Nat → MemState) (trace : Nat → Option (SchrittSpur Nat UInt8)) : Prop :=
  ∀ n, GuestRunAction h u grants c core slot config (time + n) (states n) (trace n) (states (n + 1))

def guestTracePrefix (trace : Nat → Option (SchrittSpur Nat UInt8)) :
    Nat → Nat → List (SchrittSpur Nat UInt8)
  | _, 0 => []
  | offset, count + 1 => (trace offset).toList ++ guestTracePrefix trace (offset + 1) count

theorem GuestRunInfinite.prefix {h u grants c core slot config time states trace}
    (run : GuestRunInfinite h u grants c core slot config time states trace) (offset count : Nat) :
    GuestRunPrefix h u grants c core slot config (time + offset) (states offset)
      (guestTracePrefix trace offset count) (states (offset + count)) := by
  induction count generalizing offset with
  | zero => exact .nil _ _
  | succ count ih =>
    have rest := ih (offset + 1)
    have ticks : offset + 1 + count = offset + (count + 1) := by omega
    rw [ticks, ← Nat.add_assoc] at rest
    rw [guestTracePrefix]
    exact .cons (run offset) rest

/-- A full finite guest run preserves the host frame, returns to its continuation and records
    only real accesses to booked bytes. -/
def GuestRunExitFrameAussage : Prop :=
  ∀ {k h u grants c core slot config time s traces last resume reason},
    VirtUnitAussage k h u →
    GuestRunExit h u grants c core slot config time s traces last resume reason →
    resume = (s.lokal c).pc + 1 ∧ last = { s with graph := last.graph } ∧
    last.graph.ev = s.graph.ev ++
      (traces.flatMap SchrittSpur.speicher).map (fun event => ⟨event.1, event.2⟩) ∧
    (∀ trace ∈ traces, trace.aussen = [] ∧ ∀ event ∈ trace.speicher,
      GuestRunByteAllowed h u grants s c core slot config event.2.ort ∧
      let byte := event.2.ort
      (s.buchung.umfang (Nat.unpair byte).1)[(Nat.unpair byte).2]? = some byte)

theorem guestRunExitFrame : GuestRunExitFrameAussage := by
  intro k h u grants c core slot config time s traces last resume reason row run
  obtain ⟨steps, request, leaves⟩ := run
  obtain ⟨frame, graph, authority, saved⟩ := guestRunFrame row steps
  refine ⟨saved request resume reason leaves, frame, graph, ?_⟩
  intro trace member
  obtain ⟨outside, allowed⟩ := authority trace member
  refine ⟨outside, fun event mem => ?_⟩
  have access := allowed event mem
  refine ⟨access, ?_⟩
  obtain ⟨_, _, _, _, _, binding⟩ := access
  exact binding.booked

/-- The whole infinite run has the guest frame property at every finite cut. -/
def GuestRunInfiniteFrameAussage : Prop :=
  ∀ {k h u grants c core slot config time states trace},
    VirtUnitAussage k h u → GuestRunInfinite h u grants c core slot config time states trace →
    ∀ count,
      states count = { states 0 with graph := (states count).graph } ∧
      (states count).graph.ev = (states 0).graph.ev ++
        ((guestTracePrefix trace 0 count).flatMap SchrittSpur.speicher).map
          (fun event => ⟨event.1, event.2⟩) ∧
      ∀ item ∈ guestTracePrefix trace 0 count, item.aussen = [] ∧
        ∀ event ∈ item.speicher, GuestRunByteAllowed h u grants (states 0) c core slot config event.2.ort

theorem guestRunInfiniteFrame : GuestRunInfiniteFrameAussage := by
  intro k h u grants c core slot config time states trace row run count
  have steps := run.prefix 0 count
  rw [Nat.zero_add, Nat.add_zero] at steps
  obtain ⟨frame, graph, authority, _⟩ := guestRunFrame row steps
  exact ⟨frame, graph, authority⟩

def GuestRunExitFrameErfuellbarAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (u : VirtUnit) (code : List MemInstruction)
    (start : AussenStart) (s : MemState) (config : VirtConfig)
    (trace : SchrittSpur Nat UInt8) (last : MemState),
    Hardware k h ∧ VirtUnitAussage k h u ∧ (memProgram k code).ZulStart h start ∧
    Annahme.Akzeptiert (memProgram k code) ∧
    (memProgram k code).system.ImplErreichbar (I.startzustand (memProgram k code) start).2 s ∧
    GuestRunExit h u start.regions entryContext 0 0 config 2 s [trace] last 3
      (.memoryFault 0 .write .rights)

theorem guestRunExitFrame_erfuellbar : GuestRunExitFrameErfuellbarAussage := by
  obtain ⟨k, h, u, code, start, s, config, trace, last, hardware, row, admitted, accepted, reach,
    steps, leaves⟩ := guestRunFrame_erfuellbar
  exact ⟨k, h, u, code, start, s, config, trace, last, hardware, row, admitted, accepted, reach,
    steps, .memory 0 .write, leaves⟩

/-- The infinite run starts at the reached state, executes a real committed byte step at its
    first cut and continues with non-exit actions. A constant state with an all-none trace is
    not a witness: it leaves the event clauses of `GuestRunInfiniteFrameAussage` vacuous. -/
def GuestRunInfiniteFrameErfuellbarAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (u : VirtUnit) (code : List MemInstruction)
    (start : AussenStart) (s : MemState) (config : VirtConfig)
    (states : Nat → MemState) (trace : Nat → Option (SchrittSpur Nat UInt8)),
    Hardware k h ∧ VirtUnitAussage k h u ∧ (memProgram k code).ZulStart h start ∧
    (memProgram k code).system.IErreichbar (I.startzustand (memProgram k code) start).2 s ∧
    states 0 = s ∧ GuestRunInfinite h u start.regions entryContext 0 0 config 2 states trace ∧
    (trace 0).isSome = true

private theorem boundVirtStep_graph {h u s c core slot config request result}
    (step : BoundVirtStep h u s c core slot config request result)
    (graph : SpeicherGraph Nat UInt8) :
    BoundVirtStep h u { s with graph := graph } c core slot config request result := by
  obtain ⟨entry, bind, estep⟩ := step
  refine ⟨entry, ?_, estep⟩
  unfold bindVirtEntry stageTwoReady stageTwoTableReady MemFrame.covered
    MemFrame.stageTwoPageReady MemRegion.live at bind ⊢
  exact bind

theorem guestRunInfiniteFrame_erfuellbar : GuestRunInfiniteFrameErfuellbarAussage := by
  obtain ⟨k, h, u, code, start, s, config, value, trace, next, hardware, row, admitted,
    accepted, reach, implReach, readStep, writeFault, proceed⟩ := guestMemory_erfuellbar
  obtain ⟨physical, generation, byte, translated, binding, execute⟩ := readStep
  have nextFrame : next = { s with graph := next.graph } :=
    (GuestByteAccess.execute_iff.mp execute).2.1
  refine ⟨k, h, u, code, start, s, config,
    (fun n => match n with | 0 => s | _ + 1 => next),
    (fun n => match n with | 0 => some trace | _ + 1 => none),
    hardware, row, admitted, reach, rfl, ?_, rfl⟩
  intro n
  cases n with
  | zero => exact .memory ⟨physical, generation, byte, translated, binding, execute⟩
  | succ n =>
      rw [nextFrame]
      exact .proceed (boundVirtStep_graph proceed next.graph)

end Gabbro.Core.Ast.LowLevel
