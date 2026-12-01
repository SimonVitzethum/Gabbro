/-
  File:      core/Core/Target/Root.lean
  Subject:   The architecture-specific half of the memory model: hardware memory models
             (x86-TSO, AArch64, RVWMO), the intermediate memory model (IMM) chain, and every
             RC11-to-hardware lowering with its litmus instances -- each an instance of the neutral
             duty `Rc11FaithfulAussage` (Core/Speicher/Treue.lean).

  RULE (checked by grep): no language module outside `core/Core/Target/` imports a module
  under `Core.Target`. The language (Ast, Maschine, Speicher, Sicherheit, Ziel, Beobachtung,
  Fortschritt, Linken, Trusted) speaks only about RC11 over `Core.Speicher.Graph` and never
  imports `Core.Target`; the mapping onto architectures is the compiler's business, carried by
  the instances in this folder. Only the two root aggregators (`Core.lean`, which imports this
  root, and `Core.Waechter.Table.RootImports3`, which imports the moved modules at their new
  paths) reach into `Core.Target` from the outside. Namespaces of moved modules are kept stable
  so pinned statements keep measuring.
-/
module

public import Core.Target.X86.Modell.Aussagen
public import Core.Target.X86.Lowering.Aussagen
public import Core.Target.X86.Treue
public import Core.Target.AArch64.Litmus.Katalog
public import Core.Target.AArch64.Lowering.Root
public import Core.Target.AArch64.Treue
public import Core.Target.Imm.Katalog
public import Core.Target.RiscV.Modell.Katalog
public import Core.Target.RiscV.Lowering.Katalog
public import Core.Target.RiscV.Treue
public import Core.Target.HardwareTreue
