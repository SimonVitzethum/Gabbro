module

public import Core.Trusted.Platform.Devices

/-
  libAB: what lies around the two base machines, written in their instruction set. Devices (the IOMMU,
  DMA engines, ray-tracing and other accelerator cores, interrupt controllers, timers) are not part of A
  or B: each is a program of `Instr` that runs as a context of its own. Its tables, descriptors and
  registers are cells, so every change of state it makes is a reference step of A and an event of B. The
  hardware row of a device names its program and states the one assumption about it: the real device acts
  like this program. Nothing in libAB is trusted; every property of a device is a theorem about its code.

  This module links the code of a program with the code of its devices: the device code is placed above
  the program's addresses and its jump targets are moved with it.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- Below `b` the linked code is the program. -/
theorem link_prog {prog dev : Code} {b a : Nat} {isDev : Ctx → Bool} (h : a < b) :
    (link prog dev b isDev).instr a = prog.instr a := by
  simp only [link, h, ite_true]

/-- From `b` on the linked code is the moved device code. -/
theorem link_dev {prog dev : Code} {b a : Nat} {isDev : Ctx → Bool} :
    (link prog dev b isDev).instr (a + b) = (dev.instr a).map (Instr.shift b) := by
  have h : ¬ a + b < b := Nat.not_lt.mpr (Nat.le_add_left b a)
  simp only [link, h, if_false, Nat.add_sub_cancel]

/-- A device context starts at its moved entry. -/
theorem link_entry_dev {prog dev : Code} {b : Nat} {isDev : Ctx → Bool} {c : Ctx} (h : isDev c = true) :
    (link prog dev b isDev).entry c = dev.entry c + b := by
  simp only [link, h, ite_true]

/-- A program context starts at its program entry. -/
theorem link_entry_prog {prog dev : Code} {b : Nat} {isDev : Ctx → Bool} {c : Ctx} (h : isDev c = false) :
    (link prog dev b isDev).entry c = prog.entry c := by
  simp only [link, h, Bool.false_eq_true, ite_false]

end Gabbro.Core.LibAB
