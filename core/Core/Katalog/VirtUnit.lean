module

public import Core.Katalog.Seiten

@[expose] public section

namespace Gabbro.Core.Katalog

/-- Requests that can optionally cause an exit when the operation is guest-local. -/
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
  | guestLocal (operation : VirtIntercept)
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
  | .guestLocal op =>
      if op ∈ entry.config.intercepts then .exit entry.resumePc (.requested op) else .proceed
  | .externalInterrupt => .exit entry.resumePc .externalInterrupt
  | .shutdown => .exit entry.resumePc .shutdown

structure VirtUnit where
  supports : Nat → VirtConfig → Bool
  step : VirtEntry → VirtRequest → VirtOutcome → Prop

end Gabbro.Core.Katalog
