module

public import Core.Ast.LowLevel.Exec.Guest.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

inductive GuestMode where
  | host
  | guest
  | syscall
  deriving DecidableEq

/-- The neutral authority ledger of a guest-carrying core. Rights are held here;
    they are granted by a form and never recovered from a number. -/
structure GuestRightFrame where
  pc : Nat := 0
  mode : GuestMode := .host
  guests : List Nat := []
  devices : List Nat := []
  buffers : List Nat := []
  faultTargets : List Nat := []
  /-- `(group, guest)` pairs: the isolation group is attached to that guest's DMA space (§4.12). -/
  iommuAttachments : List (Nat × Nat) := []
  guestMemoryBytes : Nat := 0
  rights : List GuestRight := []
  syscallEntries : List Nat := []
  consumed : List (Nat × Nat) := []

/-- The outcome always carries a frame and a named channel. There is no halt
    outcome: a rejected guest pointer leaves through the else channel. -/
inductive GuestRightOutcome where
  | did (frame : GuestRightFrame)
  | copied (frame : GuestRightFrame) (count : Nat)
  | faulted (frame : GuestRightFrame) (count : Nat)

def GuestRightOutcome.frame : GuestRightOutcome → GuestRightFrame
  | .did frame | .copied frame _ | .faulted frame _ => frame

def GuestRightOutcome.channel : GuestRightOutcome → Nat
  | .did _ => 0
  | .copied _ count => count
  | .faulted _ count => count

theorem guestRightOutcome_channel (outcome : GuestRightOutcome) :
    ∃ frame count, outcome = .did frame ∨ outcome = .copied frame count ∨
      outcome = .faulted frame count := by
  cases outcome with
  | did frame => exact ⟨frame, 0, Or.inl rfl⟩
  | copied frame count => exact ⟨frame, count, Or.inr (Or.inl rfl)⟩
  | faulted frame count => exact ⟨frame, count, Or.inr (Or.inr rfl)⟩

/-- Two guest read capabilities overlap exactly when their byte ranges meet. -/
def guestRangesOverlap (first second : Nat × Nat) : Bool :=
  decide (second.1 < first.1 + first.2 ∧ first.1 < second.1 + second.2)

/-- A DMA-capable device reaches a guest only when that device's isolation group is attached to the
    guest's DMA space (§4.12, §4.16). The device-to-group map comes from discovery, the attachment
    from the frame; neither is recovered from a number at grant time. -/
def deviceAttachedToGuestSpace (policy : GuestRightPolicy) (s : GuestRightFrame)
    (device guest : Nat) : Bool :=
  policy.deviceGroups.any (fun dg => dg.1 == device &&
    s.iommuAttachments.any (fun ag => ag.1 == dg.2 && ag.2 == guest))

/-- The checker's decision. `none` is a refusal with the negated deciding
    condition as its counterexample; a copy with an invalid guest pointer takes
    the else channel and never halts. -/
def evaluateGuestRight (policy : GuestRightPolicy) (op : GuestRightInstruction)
    (s : GuestRightFrame) : Option GuestRightOutcome :=
  match op with
  | .enterGuest guest =>
    if s.guests.contains guest then
      some (.did { s with pc := s.pc + 1, mode := GuestMode.guest })
    else none
  | .entrySyscall name arguments body =>
    if s.syscallEntries.contains name then none
    else if s.buffers.contains arguments && s.buffers.contains body then
      let entered := { s with pc := s.pc + 1, mode := GuestMode.syscall }
      some (.did { entered with syscallEntries := entered.syscallEntries ++ [name] })
    else none
  | .copy direction address count buffer fault =>
    if !s.faultTargets.contains fault then none
    else if !s.buffers.contains buffer then some (.faulted { s with pc := fault } 0)
    else if !(address + count ≤ s.guestMemoryBytes) then some (.faulted { s with pc := fault } 0)
    else if s.consumed.any (fun range => guestRangesOverlap range (address, count)) then none
    else
      let advanced := { s with pc := s.pc + 1 }
      let next := { advanced with consumed := advanced.consumed ++ [(address, count)] }
      some (.copied next count)
  | .grantPorts portStart portEnd guest =>
    if s.guests.contains guest && portStart ≤ portEnd && portEnd ≤ policy.portLimit then
      some (.did { s with pc := s.pc + 1, rights := s.rights ++ [.ports portStart portEnd] })
    else none
  | .grantDevice device guest =>
    let needsIommu := policy.dmaDevices.contains device
    if s.guests.contains guest && s.devices.contains device &&
        (!needsIommu || deviceAttachedToGuestSpace policy s device guest) then
      some (.did { s with pc := s.pc + 1, rights := s.rights ++ [.device device] })
    else none
  | .grantCycles guest =>
    if s.guests.contains guest then
      some (.did { s with pc := s.pc + 1, rights := s.rights ++ [.cycles] })
    else none
  | .grantRegister register guest read =>
    if s.guests.contains guest && policy.userRegisters.contains register then
      some (.did { s with pc := s.pc + 1, rights := s.rights ++ [.register register read] })
    else none

/-- The checker decides: the named gate condition is exactly what admits a form.
    A valid copy always yields an outcome; the else channel is not a refusal. -/
def GuestRightDecisionAussage : Prop :=
  (∀ policy guest s, s.guests.contains guest = true →
    (evaluateGuestRight policy (.enterGuest guest) s).isSome) ∧
  (∀ policy guest s, s.guests.contains guest = false →
    evaluateGuestRight policy (.enterGuest guest) s = none) ∧
  (∀ policy address count buffer fault s, s.faultTargets.contains fault = false →
    evaluateGuestRight policy (.copy .fromGuest address count buffer fault) s = none) ∧
  (∀ policy address count buffer fault s, s.faultTargets.contains fault = true →
    s.buffers.contains buffer = true → address + count ≤ s.guestMemoryBytes →
    s.consumed.any (fun range => guestRangesOverlap range (address, count)) = false →
    (evaluateGuestRight policy (.copy .fromGuest address count buffer fault) s).isSome) ∧
  (∀ policy guest s, s.guests.contains guest = true →
    (evaluateGuestRight policy (.grantCycles guest) s).isSome) ∧
  (∀ policy guest s, s.guests.contains guest = false →
    evaluateGuestRight policy (.grantCycles guest) s = none)

theorem guestRightDecision : GuestRightDecisionAussage := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro policy guest s h
    simp only [evaluateGuestRight, h, if_true, if_false,
      Bool.false_eq_true, Bool.true_eq_false, decide_eq_true_eq, Bool.not_eq_true,
      Bool.not_false, Bool.not_true, Option.isSome_some] <;> rfl
  · intro policy guest s h
    simp only [evaluateGuestRight, h, if_true, if_false,
      Bool.false_eq_true, Bool.true_eq_false, decide_eq_true_eq, Bool.not_eq_true,
      Bool.not_false, Bool.not_true, Option.isSome_some] <;> rfl
  · intro policy address count buffer fault s hfault
    simp only [evaluateGuestRight, hfault, if_true, if_false, Bool.not_false]
  · intro policy address count buffer fault s hfault hbuffer hrange hconsumed
    simp only [evaluateGuestRight, hfault, if_true, Bool.not_true]
    simp only [hbuffer, Bool.not_false, if_false]
    simp only [hrange, decide_eq_true_eq, Bool.not_false, if_false]
    simp only [hconsumed, if_false]
    simp only [Bool.false_eq_true, Bool.not_true, decide_true, if_false,
      Option.isSome_some]
  · intro policy guest s h
    simp only [evaluateGuestRight, h, if_true, if_false,
      Bool.false_eq_true, Bool.true_eq_false, decide_eq_true_eq, Bool.not_eq_true,
      Bool.not_false, Bool.not_true, Option.isSome_some] <;> rfl
  · intro policy guest s h
    simp only [evaluateGuestRight, h, if_true, if_false,
      Bool.false_eq_true, Bool.true_eq_false, decide_eq_true_eq, Bool.not_eq_true,
      Bool.not_false, Bool.not_true, Option.isSome_some] <;> rfl

/-- The syscall entry is admitted exactly when its name is not already entered
    and both of its buffer names are held. -/
def GuestRightEntrySyscallDecisionAussage : Prop :=
  ∀ policy name arguments body s,
    (evaluateGuestRight policy (.entrySyscall name arguments body) s).isSome ↔
      s.syscallEntries.contains name = false ∧
      s.buffers.contains arguments = true ∧ s.buffers.contains body = true

theorem guestRightEntrySyscallDecision : GuestRightEntrySyscallDecisionAussage := by
  intro policy name arguments body s
  cases hentry : s.syscallEntries.contains name with
  | true =>
      simp only [evaluateGuestRight, hentry, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
  | false =>
      cases harg : s.buffers.contains arguments with
      | false =>
          simp only [evaluateGuestRight, hentry, harg, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
      | true =>
          cases hbody : s.buffers.contains body with
          | false =>
              simp only [evaluateGuestRight, hentry, harg, hbody, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
          | true =>
              simp only [evaluateGuestRight, hentry, harg, hbody, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]

/-- A guest copy takes a channel exactly when its fault target is held and the
    copy is not clean: a missing buffer, a failed range decision or an overlapping
    span faults, and an overlapping span is refused; a clean copy succeeds. The decision is direction-independent. -/
def GuestRightCopyToGuestDecisionAussage : Prop :=
  ∀ policy address count buffer fault s,
    (evaluateGuestRight policy (.copy .toGuest address count buffer fault) s).isSome ↔
      s.faultTargets.contains fault = true ∧
      (s.buffers.contains buffer = false ∨
        decide (address + count ≤ s.guestMemoryBytes) = false ∨
        s.consumed.any (fun range => guestRangesOverlap range (address, count)) = false)

theorem guestRightCopyToGuestDecision : GuestRightCopyToGuestDecisionAussage := by
  intro policy address count buffer fault s
  cases hfault : s.faultTargets.contains fault with
  | false =>
      simp only [evaluateGuestRight, hfault, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
  | true =>
      cases hbuffer : s.buffers.contains buffer with
      | false =>
          simp only [evaluateGuestRight, hfault, hbuffer, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
      | true =>
          cases hrange : decide (address + count ≤ s.guestMemoryBytes) with
          | false =>
              simp only [evaluateGuestRight, hfault, hbuffer, hrange, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
          | true =>
              cases hcon : s.consumed.any
                  (fun range => guestRangesOverlap range (address, count)) with
              | false =>
                  simp only [evaluateGuestRight, hfault, hbuffer, hrange, hcon, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
              | true =>
                  simp only [evaluateGuestRight, hfault, hbuffer, hrange, hcon, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]

/-- A port grant is admitted exactly for a held guest and an ordered range within
    the platform's declared limit. -/
def GuestRightGrantPortsDecisionAussage : Prop :=
  ∀ policy portStart portEnd guest s,
    (evaluateGuestRight policy (.grantPorts portStart portEnd guest) s).isSome ↔
      s.guests.contains guest = true ∧ portStart ≤ portEnd ∧ portEnd ≤ policy.portLimit

theorem guestRightGrantPortsDecision : GuestRightGrantPortsDecisionAussage := by
  intro policy portStart portEnd guest s
  cases hguest : s.guests.contains guest with
  | false =>
      simp only [evaluateGuestRight, hguest, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
  | true =>
      by_cases hord : portStart ≤ portEnd
      · by_cases hlim : portEnd ≤ policy.portLimit
        · simp only [evaluateGuestRight, hguest, hord, hlim, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
        · simp only [evaluateGuestRight, hguest, hord, hlim, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
      · simp only [evaluateGuestRight, hguest, hord, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]

/-- A device grant is admitted exactly for a held, present device and a held guest whose isolation
    group is attached to the guest's DMA space when the device is DMA-capable. A guest that merely
    has some attachment, or the device's group attached to another guest's space, is refused. -/
def GuestRightGrantDeviceDecisionAussage : Prop :=
  ∀ policy device guest s,
    (evaluateGuestRight policy (.grantDevice device guest) s).isSome ↔
      s.guests.contains guest = true ∧ s.devices.contains device = true ∧
      (policy.dmaDevices.contains device = false ∨
        deviceAttachedToGuestSpace policy s device guest = true)

theorem guestRightGrantDeviceDecision : GuestRightGrantDeviceDecisionAussage := by
  intro policy device guest s
  cases hguest : s.guests.contains guest with
  | false =>
      simp only [evaluateGuestRight, hguest, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
  | true =>
      cases hdevice : s.devices.contains device with
      | false =>
          simp only [evaluateGuestRight, hguest, hdevice, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
      | true =>
          by_cases hneed : policy.dmaDevices.contains device = true
          · by_cases hspace : deviceAttachedToGuestSpace policy s device guest = true
            · simp only [evaluateGuestRight, hguest, hdevice, hneed, hspace, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
            · have hnone : deviceAttachedToGuestSpace policy s device guest = false := by
                cases h : deviceAttachedToGuestSpace policy s device guest with
                | false => rfl
                | true => exact (hspace h).elim
              simp only [evaluateGuestRight, hguest, hdevice, hneed, hnone, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
          · have hnone : policy.dmaDevices.contains device = false := by
              cases h : policy.dmaDevices.contains device with
              | false => rfl
              | true => exact (hneed h).elim
            simp only [evaluateGuestRight, hguest, hdevice, hnone, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]

/-- A register grant is admitted exactly for a held guest and a register the
    platform declares as user-accessible. -/
def GuestRightGrantRegisterDecisionAussage : Prop :=
  ∀ policy register guest read s,
    (evaluateGuestRight policy (.grantRegister register guest read) s).isSome ↔
      s.guests.contains guest = true ∧ policy.userRegisters.contains register = true

theorem guestRightGrantRegisterDecision : GuestRightGrantRegisterDecisionAussage := by
  intro policy register guest read s
  cases hguest : s.guests.contains guest with
  | false =>
      simp only [evaluateGuestRight, hguest, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
  | true =>
      cases hreg : policy.userRegisters.contains register with
      | false =>
          simp only [evaluateGuestRight, hguest, hreg, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]
      | true =>
          simp only [evaluateGuestRight, hguest, hreg, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, iff_true, iff_false, Option.isSome_some, Option.isSome_none]

end Gabbro.Core.Ast.LowLevel
