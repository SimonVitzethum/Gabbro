module

public import Core.Katalog.Seiten

@[expose] public section

namespace Gabbro.Core.Katalog

/-- Operations for which the configuration can request an exit. -/
inductive VirtIntercept where
  | port (address : Nat)
  | systemRegister (register : Nat)
  | halt
  | hypercall
  deriving DecidableEq

/-- A vendor-neutral configuration negotiated with the unit for the selected core. -/
structure VirtConfig where
  guestPhysicalBits : Nat
  intercepts : List VirtIntercept
  portRanges : List (Nat × Nat) := []
  allSystemRegisters : Bool := false

/-- The source selects optional controls. Mandatory controls are supplied by the unit. -/
inductive VirtInterceptClause where
  | ports (first limit : Nat)
  | systemRegisters
  | halt
  | hypercall

def VirtInterceptClause.valid : VirtInterceptClause → Bool
  | .ports first limit => decide (first < limit ∧ limit ≤ 65536)
  | .systemRegisters | .halt | .hypercall => true

def VirtConfig.ofClauses (bits : Nat) (clauses : List VirtInterceptClause) : VirtConfig where
  guestPhysicalBits := bits
  intercepts := clauses.filterMap fun
    | .halt => some .halt
    | .hypercall => some .hypercall
    | .ports .. | .systemRegisters => none
  portRanges := clauses.filterMap fun
    | .ports first limit => some (first, limit)
    | .systemRegisters | .halt | .hypercall => none
  allSystemRegisters := clauses.any fun
    | .systemRegisters => true
    | .ports .. | .halt | .hypercall => false

/-- Widths and names of the neutral VM register file supplied by the target profile. -/
def ZielDaten.vcpuWidth (z : ZielDaten) (width : Nat) : Bool :=
  width == 64 || (match z.page with
    | .x86FourLevel => width == 16 || width == 32
    | .arm4KiB48 | .sv39 => false)

def ZielDaten.vcpuRegisterNames (z : ZielDaten) : List String :=
  match z.page with
  | .x86FourLevel => ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
      "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
  | .arm4KiB48 | .sv39 => (List.range z.registerCount).map fun i => "x" ++ toString i

/-- Effects on these host resources always exit before accessing the resource. -/
inductive VirtHostAccess where
  | translationControl
  | virtualizationControl
  | interruptController
  | ungrantedPort (address : Nat)
  | ungrantedRegister (register : Nat)

/-- An outside action presented to the virtualization unit. Memory actions use guest-physical
    addresses, including those produced by a guest's own first-stage page walk. -/
inductive VirtRequest where
  | memory (address : Nat) (access : Speicherdienst)
  | host (access : VirtHostAccess)
  | operation (operation : VirtIntercept)
  | externalInterrupt
  | shutdown

inductive VirtExit where
  | memoryFault (address : Nat) (access : Speicherdienst) (reason : MmuFehler)
  | mandatory (access : VirtHostAccess)
  | requested (operation : VirtIntercept)
  | externalInterrupt
  | shutdown

/-- The translated host address is internal to the unit. The guest cannot read it. -/
inductive VirtOutcome where
  | proceed
  | translated (physical generation : Nat)
  | exit (resumePc : Nat) (reason : VirtExit)

/-- The machine supplies the installed root, current table projection and host continuation. -/
structure VirtEntry where
  core : Nat
  config : VirtConfig
  root : Strecke
  table : Nat → Option Seiteneintrag
  resumePc : Nat

def VirtEntry.translated (entry : VirtEntry) (z : ZielDaten) (addr : Nat) (right : Speicherdienst) :
    Except MmuFehler (Nat × Nat) :=
  if addr ≥ 2 ^ entry.config.guestPhysicalBits then .error .address
  else
    match entry.table (addr / z.seitengranule) with
    | none => .error .absent
    | some cell =>
        let physical := cell.frame * z.seitengranule + addr % z.seitengranule
        if physical ≥ 2 ^ z.physicalBits then .error .address
        else if right ∈ cell.rights then .ok (physical, cell.generation)
        else .error .rights

def VirtEntry.perform (entry : VirtEntry) (z : ZielDaten) : VirtRequest → VirtOutcome
  | .memory addr right =>
      match entry.translated z addr right with
      | .ok (phys, gen) => .translated phys gen
      | .error reason => .exit entry.resumePc (.memoryFault addr right reason)
  | .host access => .exit entry.resumePc (.mandatory access)
  | .operation (.port addr) => .exit entry.resumePc (.mandatory (.ungrantedPort addr))
  | .operation (.systemRegister reg) => .exit entry.resumePc (.mandatory (.ungrantedRegister reg))
  | .operation op =>
      if op ∈ entry.config.intercepts then .exit entry.resumePc (.requested op) else .proceed
  | .externalInterrupt => .exit entry.resumePc .externalInterrupt
  | .shutdown => .exit entry.resumePc .shutdown

structure VirtUnit where
  supports : Nat → VirtConfig → Bool
  step : VirtEntry → VirtRequest → VirtOutcome → Prop

theorem VirtEntry.translated_source {entry : VirtEntry} {z : ZielDaten}
    {addr phys gen : Nat} {right : Speicherdienst}
    (translated : entry.translated z addr right = .ok (phys, gen)) :
    ∃ cell, entry.table (addr / z.seitengranule) = some cell ∧ right ∈ cell.rights ∧
      phys = cell.frame * z.seitengranule + addr % z.seitengranule ∧
      gen = cell.generation ∧ addr < 2 ^ entry.config.guestPhysicalBits ∧ phys < 2 ^ z.physicalBits := by
  unfold VirtEntry.translated at translated
  split at translated
  · cases translated
  next guestRange =>
    cases hit : entry.table (addr / z.seitengranule) with
    | none =>
      rw [hit] at translated
      cases translated
    | some cell =>
      rw [hit] at translated
      dsimp only at translated
      split at translated
      · cases translated
      next hostRange =>
        split at translated
        next allowed =>
          cases translated
          exact ⟨cell, rfl, allowed, rfl, rfl, Nat.lt_of_not_ge guestRange, Nat.lt_of_not_ge hostRange⟩
        · cases translated

theorem VirtEntry.memory_translated {entry : VirtEntry} {z : ZielDaten}
    {addr phys gen : Nat} {right : Speicherdienst}
    (step : entry.perform z (.memory addr right) = .translated phys gen) :
    entry.translated z addr right = .ok (phys, gen) := by
  simp only [VirtEntry.perform] at step
  cases lookup : entry.translated z addr right with
  | error reason => rw [lookup] at step; cases step
  | ok result =>
    obtain ⟨physical, generation⟩ := result
    rw [lookup] at step
    cases step
    rfl

theorem VirtEntry.exit_resume {entry : VirtEntry} {z : ZielDaten} {request : VirtRequest}
    {resume : Nat} {reason : VirtExit} (step : entry.perform z request = .exit resume reason) :
    resume = entry.resumePc := by
  cases request with
  | memory addr right =>
    simp only [VirtEntry.perform] at step
    cases lookup : entry.translated z addr right with
    | error error => rw [lookup] at step; cases step; rfl
    | ok value => rw [lookup] at step; cases value; cases step
  | host access => cases step; rfl
  | operation op =>
    cases op <;> simp only [VirtEntry.perform] at step
    all_goals first | (cases step; rfl) | (split at step <;> cases step <;> rfl)
  | externalInterrupt => cases step; rfl
  | shutdown => cases step; rfl

end Gabbro.Core.Katalog
