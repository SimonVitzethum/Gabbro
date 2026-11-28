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

/-- One non-exit action, with a trace exactly when it accesses a byte. -/
inductive GuestRunAction (h : Katalog.Umgebung) (u : VirtUnit) (grants : List Strecke)
    (c : Kontext) (core slot : Nat) (config : VirtConfig) (time : Nat) :
    MemState → Option (SchrittSpur Nat UInt8) → MemState → Prop where
  | memory {s address access trace next}
      (step : GuestMemoryStep h u grants time s c core slot config address access trace next) :
      GuestRunAction h u grants c core slot config time s (some trace) next
  | proceed {s request} (step : BoundVirtStep h u s c core slot config request .proceed) :
      GuestRunAction h u grants c core slot config time s none s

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
    have step := run offset
    rw [guestTracePrefix]
    generalize trace offset = currentTrace at step ⊢
    generalize states offset = current at step ⊢
    generalize states (offset + 1) = mid at step rest
    cases step with
    | memory action => exact .memory action rest
    | proceed action => exact .proceed action rest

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

def GuestRunInfiniteFrameErfuellbarAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (u : VirtUnit) (code : List MemInstruction)
    (start : AussenStart) (s : MemState) (config : VirtConfig),
    Hardware k h ∧ VirtUnitAussage k h u ∧ (memProgram k code).ZulStart h start ∧
    (memProgram k code).system.IErreichbar (I.startzustand (memProgram k code) start).2 s ∧
    GuestRunInfinite h u start.regions entryContext 0 0 config 2 (fun _ => s) (fun _ => none)

theorem guestRunInfiniteFrame_erfuellbar : GuestRunInfiniteFrameErfuellbarAussage := by
  obtain ⟨k, h, u, code, start, s, config, hardware, row, admitted, reach,
    _, _, _, _, step⟩ := stageTwoEntry_erfuellbar
  exact ⟨k, h, u, code, start, s, config, hardware, row, admitted, reach, fun _ => .proceed step⟩

end Gabbro.Core.Ast.LowLevel
