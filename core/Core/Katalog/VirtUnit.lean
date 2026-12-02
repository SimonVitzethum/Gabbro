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

/-- Widths and names of the neutral VM register file supplied by the target profile.
    The row's page description selects the widths, the row's register names supply
    the file. -/
def ZielDaten.vcpuWidth (z : ZielDaten) (width : Nat) : Bool :=
  width == 64 || (z.page.kleineBreiten && (width == 16 || width == 32))

def ZielDaten.vcpuRegisterNames (z : ZielDaten) : List String := z.registerNamen

/-- Meaning preservation per row: the x86 row answers the 16-, 32- and 64-bit
    widths, as the former paging row did. -/
theorem x86_vcpuWidth (width : Nat) :
    Plattform.x86_64.ziel.vcpuWidth width = (width == 64 || width == 16 || width == 32) := by
  simp only [ZielDaten.vcpuWidth, Plattform.ziel, Bool.true_and, Bool.or_assoc]

/-- Meaning preservation per row: the AArch64 and RISC-V rows answer only the
    64-bit width, as their former paging rows did. -/
theorem arm_vcpuWidth (width : Nat) :
    Plattform.aarch64.ziel.vcpuWidth width = (width == 64) := by
  simp only [ZielDaten.vcpuWidth, Plattform.ziel, Bool.false_and, Bool.or_false]

theorem riscv_vcpuWidth (width : Nat) :
    Plattform.riscv64.ziel.vcpuWidth width = (width == 64) := by
  simp only [ZielDaten.vcpuWidth, Plattform.ziel, Bool.false_and, Bool.or_false]

/-- Meaning preservation per row: the register file of each row is the former
    answer of its paging row. -/
theorem x86_vcpuRegisterNames :
    Plattform.x86_64.ziel.vcpuRegisterNames =
      ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
        "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"] := by
  simp only [ZielDaten.vcpuRegisterNames, Plattform.ziel]

theorem arm_vcpuRegisterNames :
    Plattform.aarch64.ziel.vcpuRegisterNames = standardRegisterNamen 31 := by
  simp only [ZielDaten.vcpuRegisterNames, Plattform.ziel]

theorem riscv_vcpuRegisterNames :
    Plattform.riscv64.ziel.vcpuRegisterNames = standardRegisterNamen 32 := by
  simp only [ZielDaten.vcpuRegisterNames, Plattform.ziel]

/-- Effects on these host resources always exit before accessing the resource. -/
inductive VirtHostAccess where
  | translationControl
  | virtualizationControl
  | interruptController
  | ungrantedPort (address : Nat)
  | ungrantedRegister (register : Nat)

/-- A neutral observation reports a value only when the hardware specifies one. -/
inductive VirtReported (α : Type) where
  | fixed (value : α)
  | unspecified

def VirtReported.allows : VirtReported α → α → Prop
  | .fixed expected, value => value = expected
  | .unspecified, _ => True

def VirtReported.representative (fallback : α) : VirtReported α → α
  | .fixed value => value
  | .unspecified => fallback

theorem VirtReported.allows_representative (field : VirtReported α) (fallback : α) :
    field.allows (field.representative fallback) := by
  cases field
  · rfl
  · trivial

inductive VirtDirection where
  | read
  | write

/-- The argument block is the architectural register payload. The bound covers
    the neutral register files of all supported target profiles. More data is
    passed through guest memory, through the stage-two access contract. -/
structure VirtHypercallArguments where
  count : Fin 33
  word : Fin count.val → UInt64

def VirtHypercallArguments.empty : VirtHypercallArguments := ⟨0, Fin.elim0⟩

theorem virtHypercallRegisterFile_fits (platform : Plattform) :
    platform.ziel.registerCount ≤ 32 := by
  cases platform <;> decide

/-- An outside action presented to the virtualization unit. Memory actions use guest-physical
    addresses, including those produced by a guest's own first-stage page walk. -/
inductive VirtRequest where
  | memory (address : Nat) (access : Speicherdienst)
  | host (access : VirtHostAccess)
  | operation (operation : VirtIntercept)
  | externalInterrupt
  | shutdown
  | portIo (port : UInt64) (width : VirtReported UInt8) (direction : VirtReported VirtDirection)
  | systemRegister (register : UInt64) (direction : VirtReported VirtDirection)
  | hypercall (arguments : VirtReported VirtHypercallArguments)
  | interruptWindow

inductive VirtExit where
  | memoryFault (address : Nat) (access : Speicherdienst) (reason : MmuFehler)
  | mandatory (access : VirtHostAccess)
  | requested (operation : VirtIntercept)
  | externalInterrupt
  | shutdown
  | portIo (port : UInt64) (width : UInt8) (direction : VirtDirection)
  | systemRegister (register : UInt64) (direction : VirtDirection)
  | hypercall (arguments : VirtHypercallArguments)
  | interruptWindow

/-- Some logical requests in the table carry natural numbers. An exit exposed
    to a running source program must have a lossless machine-word representation. -/
def VirtExit.logicalWord : VirtExit → Nat
  | .memoryFault address _ _ | .mandatory (.ungrantedPort address)
  | .mandatory (.ungrantedRegister address) | .requested (.port address)
  | .requested (.systemRegister address) => address
  | .mandatory .translationControl | .mandatory .virtualizationControl
  | .mandatory .interruptController | .requested .halt | .requested .hypercall
  | .externalInterrupt | .shutdown | .portIo .. | .systemRegister ..
  | .hypercall _ | .interruptWindow => 0

def VirtExit.WordSized (exit : VirtExit) : Prop := exit.logicalWord < 2 ^ 64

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

/-- One permitted result. The representative of an unspecified field is used only
    to exhibit a possible result; the hardware contract is `permits`. -/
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
  | .portIo port width direction => .exit entry.resumePc
      (.portIo port (width.representative 0) (direction.representative .read))
  | .systemRegister register direction => .exit entry.resumePc
      (.systemRegister register (direction.representative .read))
  | .hypercall arguments =>
      if .hypercall ∈ entry.config.intercepts then
        .exit entry.resumePc (.hypercall (arguments.representative .empty))
      else .proceed
  | .interruptWindow => .exit entry.resumePc .interruptWindow

/-- The unit determines the continuation and the documented fields. Every value of the
    field type is possible for an unspecified observation. Port and register requests
    still exit before accessing host resources. -/
def VirtEntry.permits (entry : VirtEntry) (z : ZielDaten) (request : VirtRequest)
    (result : VirtOutcome) : Prop :=
  match request with
  | .portIo port width direction =>
      ∃ bits kind, width.allows bits ∧ direction.allows kind ∧
        result = .exit entry.resumePc (.portIo port bits kind)
  | .systemRegister register direction =>
      ∃ kind, direction.allows kind ∧ result = .exit entry.resumePc (.systemRegister register kind)
  | .hypercall arguments =>
      if .hypercall ∈ entry.config.intercepts then
        ∃ args, arguments.allows args ∧ result = .exit entry.resumePc (.hypercall args)
      else result = .proceed
  | .memory .. | .host _ | .operation _ | .externalInterrupt | .shutdown | .interruptWindow =>
      result = entry.perform z request

theorem VirtEntry.perform_permitted (entry : VirtEntry) (z : ZielDaten) (request : VirtRequest) :
    entry.permits z request (entry.perform z request) := by
  cases request with
  | memory _ _ | host _ | operation _ | externalInterrupt | shutdown | interruptWindow => rfl
  | portIo _ width dir =>
    exact ⟨_, _, width.allows_representative 0, dir.allows_representative .read, rfl⟩
  | systemRegister _ dir =>
    exact ⟨_, dir.allows_representative .read, rfl⟩
  | hypercall args =>
    by_cases taken : VirtIntercept.hypercall ∈ entry.config.intercepts
    · simp only [permits, perform, if_pos taken]
      exact ⟨_, args.allows_representative .empty, rfl⟩
    · simp only [permits, perform, if_neg taken]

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
  | portIo _ _ _ | systemRegister _ _ | interruptWindow => cases step; rfl
  | hypercall _ =>
    by_cases taken : VirtIntercept.hypercall ∈ entry.config.intercepts
    · simp only [VirtEntry.perform, if_pos taken] at step
      exact (VirtOutcome.exit.inj step).1.symm
    · simp only [VirtEntry.perform, if_neg taken] at step
      cases step

theorem VirtEntry.permits_exit_resume {entry : VirtEntry} {z : ZielDaten} {request : VirtRequest}
    {resume : Nat} {reason : VirtExit} (step : entry.permits z request (.exit resume reason)) :
    resume = entry.resumePc := by
  cases request with
  | memory _ _ | host _ | operation _ | externalInterrupt | shutdown | interruptWindow =>
    exact VirtEntry.exit_resume (Eq.symm step)
  | portIo _ _ _ =>
    simp only [permits] at step
    obtain ⟨_, _, _, _, eq⟩ := step
    exact (VirtOutcome.exit.inj eq).1
  | systemRegister _ _ =>
    simp only [permits] at step
    obtain ⟨_, _, eq⟩ := step
    exact (VirtOutcome.exit.inj eq).1
  | hypercall _ =>
    by_cases taken : VirtIntercept.hypercall ∈ entry.config.intercepts
    · simp only [permits, if_pos taken] at step
      obtain ⟨_, _, eq⟩ := step
      exact (VirtOutcome.exit.inj eq).1
    · simp only [permits, if_neg taken] at step
      cases step

end Gabbro.Core.Katalog
