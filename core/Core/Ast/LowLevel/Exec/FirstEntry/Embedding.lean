module

public import Core.Ast.LowLevel.Exec.FirstEntry.Effect
public import Core.Maschine.Schritte.Niedrig

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.FirstEntry

open Gabbro.Core.Maschine
open Gabbro.Core.Maschine.Niedrig
open Gabbro.Core.Ast.LowLevel.ThreadSwitch

/-- A pair of machine words as the live `ThreadContext`. -/
def liveContext (p : Nat × Nat) : ThreadContext :=
  { pc := p.1, cycles := p.2 }

/-- The saved contexts of the real machine in the vocabulary of the thread table. -/
def absContexts (cs : List SavedContext) : List (Nat × ThreadContext) :=
  cs.map (fun p => (p.slot, { pc := p.pc, cycles := p.cycles }))

/-- The thread fragment read from one context of the real machine. -/
def absFrame (f : Frame) : ThreadState :=
  { current := f.threadCurrent
    contexts := absContexts f.threadContexts
    authority := []
    domains := f.threadDomains
    transitions := f.threadTransitions
    live := liveContext f.threadLive }

/-- The thread fragment of a whole machine state. -/
def absFirstEntry {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund)
    (c : Kontext) : ThreadState := absFrame (s.lokal c)

/-- Saving the live context commutes with the abstraction of the thread table. -/
theorem absContexts_save (cs : List SavedContext) (cur : Nat) (live : Nat × Nat) :
    absContexts (cs.map (fun p =>
      if p.slot == cur then { p with pc := live.1, cycles := live.2 } else p)) =
      (absContexts cs).map (fun p =>
        if p.1 == cur then (p.1, liveContext live) else p) := by
  induction cs with
  | nil => rfl
  | cons p ps ih =>
      by_cases h : p.slot == cur
      · simp only [absContexts, List.map_cons, h, ih, liveContext, ↓reduceIte]
      · simp only [absContexts, List.map_cons, h, ih, liveContext, ↓reduceIte]

/-- Restoring a slot commutes with the abstraction of the thread table. -/
theorem contextAt_absFrame (f : Frame) (target : Nat) :
    contextAt (absFrame f) target = liveContext (savedAt f target) := by
  unfold absFrame contextAt savedAt
  generalize hcs : f.threadContexts = cs
  rw [hcs]
  induction cs with
  | nil => rfl
  | cons p ps ih =>
      by_cases h : p.slot == target
      · simp only [absContexts, List.map_cons, List.find?_cons, h, ih, liveContext, ↓reduceIte]
      · simp only [absContexts, List.map_cons, List.find?_cons, h, ih, liveContext, ↓reduceIte]

/-- The real installation step agrees with the focused installation operation. -/
def FirstEntryAbsInstallSimAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (entry target : Nat),
    absFirstEntry (install s c entry target) c =
      FirstEntryMachine.install (absFirstEntry s c) entry target

theorem firstEntryAbsInstallSim : FirstEntryAbsInstallSimAussage := by
  intro L Ort Wert Raum Grund s c entry target
  simp only [Niedrig.install, withFrame, absFirstEntry, absFrame, Function.update_self,
    FirstEntryMachine.install, absContexts, List.map_cons, FirstEntryMachine.frame, liveContext]

/-- The real context switch agrees with the focused switch on admitted inputs. -/
def FirstEntryAbsSwitchSimAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (target : Nat),
    switchAdmissible (s.lokal c) (s.lokal c).threadCurrent target = true →
    absFirstEntry (switch s c target) c =
      FirstEntryMachine.switchTo (absFirstEntry s c) target

theorem firstEntryAbsSwitchSim : FirstEntryAbsSwitchSimAussage := by
  intro L Ort Wert Raum Grund s c target h
  simp only [Niedrig.switch, h, Bool.true_eq_false, if_false, withFrame, absFirstEntry, absFrame,
    Function.update_self, FirstEntryMachine.switchTo]
  rw [absContexts_save, contextAt_absFrame]

/-- An inadmissible switch leaves the abstracted thread table unchanged. -/
def FirstEntryAbsSwitchElseAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (target : Nat),
    switchAdmissible (s.lokal c) (s.lokal c).threadCurrent target = false →
    absFirstEntry (switch s c target) c = absFirstEntry s c

theorem firstEntryAbsSwitchElse : FirstEntryAbsSwitchElseAussage := by
  intro L Ort Wert Raum Grund s c target h
  simp only [Niedrig.switch, h, if_true]

/-- The generated frame still starts at the declared entry point on the real machine. -/
def FirstEntryGFrameEntryAussage : Prop :=
  ∀ (entry target : Nat), (FirstEntryMachine.frame entry target).pc = target

theorem firstEntryGFrameEntry : FirstEntryGFrameEntryAussage :=
  firstEntryFrameEntry

/-- Round trip on the real machine: installing the generated slot and switching into it restores
    exactly that frame at the declared entry point. -/
def FirstEntryGRoundtripAussage : Prop :=
  ∀ {L Ort Wert Raum Grund} (s : Zustand L Ort Wert Raum Frame Grund) (c : Kontext)
    (entry target : Nat), (s.lokal c).threadCurrent ≠ entry →
    switchAdmissible (Niedrig.install s c entry target |>.lokal c) (s.lokal c).threadCurrent entry = true →
    let s1 := Niedrig.install s c entry target
    let s2 := Niedrig.switch s1 c entry
    (absFirstEntry s2 c).current = entry ∧
    (absFirstEntry s2 c).live = FirstEntryMachine.frame entry target ∧
    (absFirstEntry s2 c).live.pc = target

theorem firstEntryGRoundtrip : FirstEntryGRoundtripAussage := by
  intro L Ort Wert Raum Grund s c entry target hne hadm
  let s1 := Niedrig.install s c entry target
  have hsim : absFirstEntry (Niedrig.switch s1 c entry) c =
      FirstEntryMachine.switchTo (absFirstEntry s1 c) entry :=
    firstEntryAbsSwitchSim s1 c entry hadm
  rw [hsim, firstEntryAbsInstallSim s c entry target]
  exact firstEntryFrameRoundtrip (absFirstEntry s c) entry target hne

/-- The first-entry premise bundle is jointly satisfiable on a real machine state. -/
theorem firstEntryEmbedding_erfuellbar :
    ∃ (s : Zustand PUnit Nat UInt8 PUnit Frame PUnit) (c : Kontext) (entry target : Nat),
      (s.lokal c).threadCurrent ≠ entry ∧
      switchAdmissible (Niedrig.install s c entry target |>.lokal c)
        (s.lokal c).threadCurrent entry = true := by
  let f : Frame :=
    { threadCurrent := 0
      threadContexts := [{ slot := 0, pc := 0, cycles := 0 }]
      threadDomains := [(0, 0), (1, 0)] }
  refine ⟨Niedrig.startFrame f, .faden 0, 1, 7, ?_, ?_⟩
  · decide
  · simp only [Niedrig.install, withFrame, Niedrig.startFrame, Zustand.start, Function.update_self,
      switchAdmissible, hasThread, sameDomainOrDeclared, domainOf, f,
      List.any_cons, beq_self_eq_true, Bool.true_or, List.find?_cons, ↓reduceIte,
      Bool.and_true]

/-- The machine-level first-entry effect of the real machine: both simulations, both channels of
    the switch, and the two independent specifications of the focused machine. -/
def FirstEntryEmbeddingEffectAussage : Prop :=
  FirstEntryAbsInstallSimAussage ∧ FirstEntryAbsSwitchSimAussage ∧
  FirstEntryAbsSwitchElseAussage ∧ FirstEntryGFrameEntryAussage ∧
  FirstEntryGRoundtripAussage

theorem firstEntryEmbeddingEffect : FirstEntryEmbeddingEffectAussage :=
  ⟨firstEntryAbsInstallSim, firstEntryAbsSwitchSim, firstEntryAbsSwitchElse,
    firstEntryGFrameEntry, firstEntryGRoundtrip⟩

end Gabbro.Core.Ast.LowLevel.FirstEntry
