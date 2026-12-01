module

public import Core.Ast.LowLevel.Exec.Guest.Parse
public import Core.Ast.LowLevel.Exec.Guest.Meaning
public import Core.Ast.LowLevel.Exec.Guest.PortRegion

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine

/-- Every admitted grant form advances the site and appends exactly its right to the held ledger;
    an admitted guest entry sets the guest mode, and an admitted syscall entry records its name.
    The frame leg is not restricted to one grant form. -/
def GuestRightFrameAussage : Prop :=
  (∀ policy guest s outcome,
      evaluateGuestRight policy (.grantCycles guest) s = some outcome →
        outcome.frame.pc = s.pc + 1 ∧ outcome.frame.rights = s.rights ++ [.cycles]) ∧
  (∀ policy portStart portEnd guest s outcome,
      evaluateGuestRight policy (.grantPorts portStart portEnd guest) s = some outcome →
        outcome.frame.pc = s.pc + 1 ∧
        outcome.frame.rights = s.rights ++ [.ports portStart portEnd]) ∧
  (∀ policy device guest s outcome,
      evaluateGuestRight policy (.grantDevice device guest) s = some outcome →
        outcome.frame.pc = s.pc + 1 ∧ outcome.frame.rights = s.rights ++ [.device device]) ∧
  (∀ policy register guest read s outcome,
      evaluateGuestRight policy (.grantRegister register guest read) s = some outcome →
        outcome.frame.pc = s.pc + 1 ∧
        outcome.frame.rights = s.rights ++ [.register register read]) ∧
  (∀ policy guest s outcome,
      evaluateGuestRight policy (.enterGuest guest) s = some outcome →
        outcome.frame.pc = s.pc + 1 ∧ outcome.frame.mode = .guest) ∧
  (∀ policy name arguments body s outcome,
      evaluateGuestRight policy (.entrySyscall name arguments body) s = some outcome →
        outcome.frame.pc = s.pc + 1 ∧ outcome.frame.mode = .syscall ∧
        outcome.frame.syscallEntries = s.syscallEntries ++ [name])

theorem guestRightFrame : GuestRightFrameAussage := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro policy guest s outcome h
    simp only [evaluateGuestRight] at h
    split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h
  · intro policy portStart portEnd guest s outcome h
    simp only [evaluateGuestRight] at h
    split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h
  · intro policy device guest s outcome h
    simp only [evaluateGuestRight] at h
    split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h
  · intro policy register guest read s outcome h
    simp only [evaluateGuestRight] at h
    split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h
  · intro policy guest s outcome h
    simp only [evaluateGuestRight] at h
    split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h
  · intro policy name arguments body s outcome h
    simp only [evaluateGuestRight] at h
    split at h
    · cases h
    · split at h
      · cases h
        exact ⟨rfl, rfl, rfl⟩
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
  ⟨65535, [1], [0], [(0, 7)]⟩

private def satFrame : GuestRightFrame :=
  { guests := [0], devices := [0], buffers := [0, 1, 2], faultTargets := [7],
    iommuAttachments := [(7, 0)], guestMemoryBytes := 4096, rights := [], syscallEntries := [] }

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
  GuestRightEntrySyscallDecisionAussage ∧ GuestRightCopyToGuestDecisionAussage ∧
  GuestRightGrantPortsDecisionAussage ∧ GuestRightGrantDeviceDecisionAussage ∧
  GuestRightGrantRegisterDecisionAussage ∧
  GuestRightFrameAussage ∧ GuestRightCopyElseAussage ∧
  GuestRightElaboriertAussage ∧ GuestRightSatisfiableAussage

theorem guestRight_aussage : GuestRightAussage := by
  exact ⟨guestRightParse, guestRightPrint, guestRightDecision,
    guestRightEntrySyscallDecision, guestRightCopyToGuestDecision,
    guestRightGrantPortsDecision, guestRightGrantDeviceDecision,
    guestRightGrantRegisterDecision, guestRightFrame, guestRightCopyElse,
    guestRightElaboriert, guestRightSatisfiable⟩

end Gabbro.Core.Ast.LowLevel
