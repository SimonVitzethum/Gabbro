module

public import Core.Ast.LowLevel.Exec.FirstEntry.Proofs
public import Core.Ast.LowLevel.Exec.ThreadSwitch.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.FirstEntry

open Gabbro.Core.Ast.LowLevel.ThreadSwitch

/-- The frame the first-entry declaration generates for its target: the saved program point is the
    declared entry point and no cycles have been spent. It is exactly the `ThreadContext` the context
    switch rule restores. -/
def FirstEntryMachine.frame (entry target : Nat) : ThreadContext := { pc := target, cycles := 0 }

/-- Install the generated frame into the core's thread table under the entry's slot. -/
def FirstEntryMachine.install (ts : ThreadState) (entry target : Nat) : ThreadState :=
  { ts with contexts := (entry, FirstEntryMachine.frame entry target) :: ts.contexts }

/-- The machine part of a context switch: save the live context into the source slot and restore the
    target slot into the live registers. Defined on machine states without an outcome channel. -/
def FirstEntryMachine.switchTo (ts : ThreadState) (target : Nat) : ThreadState :=
  let saved := ts.contexts.map fun p => if p.1 == ts.current then (p.1, ts.live) else p
  { ts with current := target, contexts := saved, live := contextAt ts target }

/-- Connection of the old rfl installation statement: an admitted first entry records its entry in
    the installed list, matching the frame installed into the thread table. -/
theorem firstEntryMachine_installed_of_evaluate (s : FirstEntryState) (entry target handler : Nat)
    (hadm : firstEntryAdmissible s entry target = true) :
    evaluateFirstEntry s entry target handler =
      some ({ s with pc := s.pc + 1, installed := entry :: s.installed }, .frameInstalled) := by
  unfold evaluateFirstEntry
  simp only [hadm, Bool.true_eq_false, if_false]

/-- The machine switch agrees with the admitted branch of the context switch rule. -/
theorem firstEntryMachine_switch_of_evaluate (ts : ThreadState) (target handler : Nat)
    (hadm : switchAdmissible ts ts.current target = true) :
    evaluateSwitch ts target handler =
      some (FirstEntryMachine.switchTo ts target, .switched ts.current target) := by
  unfold evaluateSwitch
  simp only [hadm, Bool.true_eq_false, if_false, FirstEntryMachine.switchTo]

/-- The generated frame starts at the declared target entry point. -/
def FirstEntryFrameEntryAussage : Prop :=
  ∀ (entry target : Nat), (FirstEntryMachine.frame entry target).pc = target

theorem firstEntryFrameEntry : FirstEntryFrameEntryAussage := by
  intro entry target
  rfl

/-- Round trip: switching into a freshly installed context restores exactly the generated frame and
    starts at the declared entry point. This is a proposition over machine states. -/
def FirstEntryFrameRoundtripAussage : Prop :=
  ∀ (ts : ThreadState) (entry target : Nat), ts.current ≠ entry →
    let installed := FirstEntryMachine.install ts entry target
    let next := FirstEntryMachine.switchTo installed entry
    next.current = entry ∧ next.live = FirstEntryMachine.frame entry target ∧
      next.live.pc = target

theorem firstEntryFrameRoundtrip : FirstEntryFrameRoundtripAussage := by
  intro ts entry target hne
  simp only [FirstEntryMachine.switchTo, FirstEntryMachine.install, FirstEntryMachine.frame,
    contextAt, List.find?_cons, beq_self_eq_true, reduceIte, Option.map_some]
  exact ⟨trivial, trivial, trivial⟩

/-- A freshly installed slot is held by the core, so the context switch rule admits the switch into
    it once the domain condition holds. -/
theorem firstEntryMachine_install_hasThread (ts : ThreadState) (entry target : Nat) :
    hasThread (FirstEntryMachine.install ts entry target) entry = true := by
  simp only [FirstEntryMachine.install, hasThread, List.any_cons, beq_self_eq_true, Bool.true_or]

/-- A non-degenerate instance of the round-trip premise: an entry different from the current slot. -/
theorem firstEntryMachine_erfuellbar :
    ∃ (ts : ThreadState) (entry target : Nat), ts.current ≠ entry := by
  refine ⟨{}, 1, 7, ?_⟩
  decide

/-- The machine-level first-entry effect: the generated frame starts at the target entry point and a
    switch into the installed context restores that frame. -/
def FirstEntryFrameEffectAussage : Prop :=
  FirstEntryFrameEntryAussage ∧ FirstEntryFrameRoundtripAussage

theorem firstEntryFrameEffect : FirstEntryFrameEffectAussage :=
  ⟨firstEntryFrameEntry, firstEntryFrameRoundtrip⟩

end Gabbro.Core.Ast.LowLevel.FirstEntry
