module

public import Core.Maschine.Zustand

@[expose] public section

namespace Gabbro.Core.Maschine.Niedrig

open Gabbro.Core.Katalog

/-- One saved thread slot of the real machine: slot number, saved program point and saved cycles. -/
structure SavedContext where
  slot : Nat
  pc : Nat
  cycles : Nat

/-- The low-level local frame of machine G. It carries exactly the data the three focused
    specifications read: published code authorities with their writable aliases, the CPU and
    device byte views with the coherence flag and issued maintenance, and the per-core thread
    table with its live context. This is a state of the real machine, not of a source form. -/
structure Frame where
  codeItems : List Nat := []
  states : List Nat := []
  authorities : List (Nat × Bool) := []
  writable : List Nat := []
  cpuView : Nat → Nat := fun _ => 0
  deviceView : Nat → Nat := fun _ => 0
  coherent : Bool := true
  operations : List Nat := []
  threadCurrent : Nat := 0
  threadContexts : List SavedContext := []
  threadDomains : List (Nat × Nat) := []
  threadTransitions : List (Nat × Nat) := []
  threadLive : Nat × Nat := (0, 0)

/-- Replace the local frame of one context, leaving every other component of the machine alone. -/
def withFrame {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund)
    (c : Kontext) (f : Frame) : Zustand L Ort Wert Raum Frame Grund :=
  { s with lokal := Function.update s.lokal c f }

/-- A placement is admitted exactly when its code item and state are held and no authority for the
    item is published yet. -/
def placeAdmissible (f : Frame) (code state : Nat) : Bool :=
  f.codeItems.contains code && f.states.contains state &&
    !(f.authorities.any (fun p => p.1 == code))

/-- The real machine's placement step: revoke writable aliases of the item and publish a read-only
    executable authority. An inadmissible placement leaves the whole machine state unchanged. -/
def place {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund)
    (c : Kontext) (code state : Nat) : Zustand L Ort Wert Raum Frame Grund :=
  let f := s.lokal c
  if placeAdmissible f code state = false then s
  else
    withFrame s c { f with
      writable := f.writable.filter (fun item => item != code)
      authorities := (code, true) :: f.authorities }

/-- The real machine's maintenance step: coherent hardware presents one view and issues nothing;
    otherwise the ordered clean, invalidate and fence operations make the device view the CPU view. -/
def maintain {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund)
    (c : Kontext) (_addr : Nat) : Zustand L Ort Wert Raum Frame Grund :=
  let f := s.lokal c
  match f.coherent with
  | true => s
  | false =>
      withFrame s c { f with
        deviceView := f.cpuView
        operations := [0, 1, 2] ++ f.operations }

/-- The real machine installs the generated first-entry frame as the newest thread slot. -/
def install {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund)
    (c : Kontext) (entry target : Nat) : Zustand L Ort Wert Raum Frame Grund :=
  let f := s.lokal c
  withFrame s c { f with
    threadContexts := { slot := entry, pc := target, cycles := 0 } :: f.threadContexts }

/-- A slot is held by the core when it occurs in the thread table. -/
def hasThread (f : Frame) (thread : Nat) : Bool :=
  f.threadContexts.any (fun p => p.slot == thread)

/-- The declared domain of a thread, as held by the machine. -/
def domainOf (f : Frame) (thread : Nat) : Option Nat :=
  (f.threadDomains.find? (fun p => p.1 == thread)).map Prod.snd

/-- A switch stays in one domain or follows a declared transition. -/
def sameDomainOrDeclared (f : Frame) (source target : Nat) : Bool :=
  match domainOf f source, domainOf f target with
  | some fromDomain, some toDomain =>
      fromDomain == toDomain ||
        f.threadTransitions.any (fun p => p.1 == source && p.2 == target)
  | _, _ => false

/-- The checker decision the real machine uses before a context switch. -/
def switchAdmissible (f : Frame) (source target : Nat) : Bool :=
  hasThread f source && hasThread f target && sameDomainOrDeclared f source target

/-- The saved context restored from a slot; an unheld slot restores the neutral context. -/
def savedAt (f : Frame) (thread : Nat) : Nat × Nat :=
  match f.threadContexts.find? (fun p => p.slot == thread) with
  | some p => (p.pc, p.cycles)
  | none => (0, 0)

/-- The real machine's context switch: save the live context into the source slot and restore the
    target slot. An inadmissible switch leaves the whole machine state unchanged. -/
def switch {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund)
    (c : Kontext) (target : Nat) : Zustand L Ort Wert Raum Frame Grund :=
  let f := s.lokal c
  if switchAdmissible f f.threadCurrent target = false then s
  else
    let saved := f.threadContexts.map (fun p =>
      if p.slot == f.threadCurrent then { p with pc := f.threadLive.1, cycles := f.threadLive.2 } else p)
    withFrame s c { f with
      threadCurrent := target
      threadContexts := saved
      threadLive := savedAt f target }

/-- A machine state whose one context carries the given low-level frame. Used to state that every
    premise bundle below is jointly satisfiable, without running any program. -/
def startFrame (f : Frame) : Zustand PUnit Nat UInt8 PUnit Frame PUnit :=
  Zustand.start (fun _ => f) (fun _ => .ruht)
    (fun _ => ⟨none, .system, (), fun _ => false, 0, false, []⟩)
    ⟨fun _ => false, fun _ => 0⟩ (fun _ => 0) (PersistZustand.leer (fun _ => 0))

end Gabbro.Core.Maschine.Niedrig
