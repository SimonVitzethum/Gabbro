module

public import Core.Ast.LowLevel.Exec.Guest.Parse
public import Core.Ast.LowLevel.Exec.Guest.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine

/-- A granted right is appended to the held ledger and the site advances. -/
def GuestRightFrameAussage : Prop :=
  ∀ policy guest s outcome,
    evaluateGuestRight policy (.grantCycles guest) s = some outcome →
      outcome.frame.pc = s.pc + 1 ∧ outcome.frame.rights = s.rights ++ [.cycles]

theorem guestRightFrame : GuestRightFrameAussage := by
  intro policy guest s outcome h
  simp only [evaluateGuestRight] at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h

/-- A bad buffer leaves through the else channel with the fault site as the new
    program counter. No copy step halts the machine. -/
def GuestRightCopyElseAussage : Prop :=
  ∀ policy address count buffer fault s,
    s.faultTargets.contains fault = true → s.buffers.contains buffer = false →
      ∃ frame, evaluateGuestRight policy (.copy .fromGuest address count buffer fault) s =
        some (.faulted frame 0) ∧ frame.pc = fault

theorem guestRightCopyElse : GuestRightCopyElseAussage := by
  intro policy address count buffer fault s hfault hbuffer
  refine ⟨{ s with pc := fault }, ?_, rfl⟩
  simp only [evaluateGuestRight, hfault, if_true, Bool.not_true]
  simp only [hbuffer, Bool.not_false, if_true, if_false, Bool.false_eq_true]

def GuestRightNeverHaltAussage : Prop :=
  ∀ policy op s outcome, evaluateGuestRight policy op s = some outcome →
    ∃ frame count, outcome = .did frame ∨ outcome = .copied frame count ∨
      outcome = .faulted frame count

theorem guestRightNeverHalt : GuestRightNeverHaltAussage := by
  intro policy op s outcome h
  cases outcome with
  | did frame => exact ⟨frame, 0, Or.inl rfl⟩
  | copied frame count => exact ⟨frame, count, Or.inr (Or.inl rfl)⟩
  | faulted frame count => exact ⟨frame, count, Or.inr (Or.inr rfl)⟩

def guestName : Identifier :=
  keywordName 'g' [] (by decide) (by intro c h; cases h)

def GuestRightElaboriertAussage : Prop :=
  ∃ scope : GuestRightScope,
    elaborateGuestRight scope (GuestRightTree.grantCycles guestName) = some (.grantCycles 0)

theorem guestRightElaboriert : GuestRightElaboriertAussage := by
  refine ⟨⟨[guestName], [], [], []⟩, ?_⟩
  rfl

/-- One nonempty, closed instance per form; none runs a compiler. -/
def GuestRightSatisfiableAussage : Prop :=
  (∃ policy s, (evaluateGuestRight policy (.enterGuest 0) s).isSome) ∧
  (∃ policy s, (evaluateGuestRight policy (.entrySyscall 0 1 2) s).isSome) ∧
  (∃ policy s, (evaluateGuestRight policy (.copy .fromGuest 0 4 0 7) s).isSome) ∧
  (∃ policy s, (evaluateGuestRight policy (.copy .toGuest 0 4 0 7) s).isSome) ∧
  (∃ policy s, (evaluateGuestRight policy (.grantPorts 1 3 0) s).isSome) ∧
  (∃ policy s, (evaluateGuestRight policy (.grantDevice 0 0) s).isSome) ∧
  (∃ policy s, (evaluateGuestRight policy (.grantCycles 0) s).isSome) ∧
  (∃ policy s, (evaluateGuestRight policy (.grantRegister 1 0 true) s).isSome)

private def satPolicy : GuestRightPolicy :=
  ⟨65535, [1], []⟩

private def satFrame : GuestRightFrame :=
  { guests := [0], devices := [0], buffers := [0, 1, 2], faultTargets := [7],
    iommuAttached := [], guestMemoryBytes := 4096, rights := [], syscallEntries := [] }

theorem enterGuest_satisfiable :
    ∃ policy s, (evaluateGuestRight policy (.enterGuest 0) s).isSome := by
  refine ⟨satPolicy, satFrame, ?_⟩
  rfl

theorem entrySyscall_satisfiable :
    ∃ policy s, (evaluateGuestRight policy (.entrySyscall 0 1 2) s).isSome := by
  refine ⟨satPolicy, satFrame, ?_⟩
  rfl

theorem copyFromGuest_satisfiable :
    ∃ policy s, (evaluateGuestRight policy (.copy .fromGuest 0 4 0 7) s).isSome := by
  refine ⟨satPolicy, satFrame, ?_⟩
  rfl

theorem copyToGuest_satisfiable :
    ∃ policy s, (evaluateGuestRight policy (.copy .toGuest 0 4 0 7) s).isSome := by
  refine ⟨satPolicy, satFrame, ?_⟩
  rfl

theorem grantPorts_satisfiable :
    ∃ policy s, (evaluateGuestRight policy (.grantPorts 1 3 0) s).isSome := by
  refine ⟨satPolicy, satFrame, ?_⟩
  rfl

theorem grantDevice_satisfiable :
    ∃ policy s, (evaluateGuestRight policy (.grantDevice 0 0) s).isSome := by
  refine ⟨satPolicy, satFrame, ?_⟩
  rfl

theorem grantCycles_satisfiable :
    ∃ policy s, (evaluateGuestRight policy (.grantCycles 0) s).isSome := by
  refine ⟨satPolicy, satFrame, ?_⟩
  rfl

theorem grantRegister_satisfiable :
    ∃ policy s, (evaluateGuestRight policy (.grantRegister 1 0 true) s).isSome := by
  refine ⟨satPolicy, satFrame, ?_⟩
  rfl

theorem guestRightSatisfiable : GuestRightSatisfiableAussage := by
  refine ⟨enterGuest_satisfiable, entrySyscall_satisfiable, copyFromGuest_satisfiable,
    copyToGuest_satisfiable, grantPorts_satisfiable, grantDevice_satisfiable,
    grantCycles_satisfiable, grantRegister_satisfiable⟩

def GuestRightAussage : Prop :=
  GuestRightParseAussage ∧ GuestRightPrintAussage ∧ GuestRightDecisionAussage ∧
  GuestRightFrameAussage ∧ GuestRightCopyElseAussage ∧ GuestRightNeverHaltAussage ∧
  GuestRightElaboriertAussage ∧ GuestRightSatisfiableAussage

theorem guestRight_aussage : GuestRightAussage := by
  exact ⟨guestRightParse, guestRightPrint, guestRightDecision, guestRightFrame,
    guestRightCopyElse, guestRightNeverHalt, guestRightElaboriert, guestRightSatisfiable⟩

end Gabbro.Core.Ast.LowLevel
