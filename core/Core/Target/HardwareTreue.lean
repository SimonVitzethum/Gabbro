/-
  File:      core/Core/Target/HardwareTreue.lean
  Subject:   THE HARDWARE HALF of the weak-memory claim (moved from
             Core/Speicher/Litmus/SchwachJenseitsSc.lean, which keeps only the neutral RC11 half):
             every hardware execution of a lowered program is an RC11 execution -- unconditionally
             for x86-TSO (`xlower_korrekt`) and RVWMO on the over-fenced mapping class
             (`lowerRiscVKorrekt`), and conditionally for AArch64 (`lowerAArch64_korrekt`, under
             the four ordering obligations; only `porf` is discharged in `korrekt_ohne_porf`,
             the rest is the open step named in Core/Target/Imm/Komposition.lean).

  GAP (exactly named, not claimed). The UNCONDITIONAL AArch64 transfer
  (`LowerAArch64 G H Z ab -> H.a64AArch64Konsistent Z -> G.Konsistent`, without the `hb`/`eco`
  ordering premises) is open: its missing link is the hardware-side IMM transfer
  (`armv8_to_imm`: `ImmKonsistent.kohaerent` over the `a64ob` contraction, the mixed
  `ob`/internal cycle of `Core/Target/AArch64/Lowering/Fragment.lean`) together with the
  IMM-level lowering carrying `ImmZuRC11` (`lowerAArch64_korrekt_imm`). The RVWMO counterpart
  is proved, but only on the over-fenced mapping class (`LowerRiscV.poSicherung` for EVERY
  program-order edge); the cheap standard mapping (`LowerRiscVStandard`) still owes its
  correctness proof.
-/
module

public import Core.Target.X86.Treue
public import Core.Target.RiscV.Treue
public import Core.Target.AArch64.Treue
public import Core.Target.X86.Lowering.Erfuellbar

@[expose] public section

namespace Gabbro.Core.Speicher

/-! ## Every hardware execution of a lowered program is an RC11 execution -/

/-- **The hardware mapping**: every hardware-consistent target of a lowering is RC11-consistent
    at the source -- unconditionally for x86-TSO (`xlower_korrekt`: every field from the mapping
    and TSO consistency alone) and for RVWMO on the over-fenced mapping class
    (`lowerRiscVKorrekt`), and conditionally for AArch64 (`lowerAArch64_korrekt`, under the
    `hb`/`porf`/`eco`/`psc`-into-`ob` obligations; only `porf` is discharged in `korrekt_ohne_porf`,
    the rest is the open step named in the file header). -/
def HardwareIstRc11Aussage : Prop :=
  Litmus.Lowering.X86Tso.XLowerKorrektAussage ∧
    Gabbro.Core.Katalog.Rows.RiscV.Lowering.LowerRiscVKorrektAussage ∧
    Graph.LowerAArch64.lowerAArch64KorrektAussage

theorem hardwareIstRc11 : HardwareIstRc11Aussage :=
  ⟨Litmus.Lowering.X86Tso.xlower_korrekt,
    Gabbro.Core.Katalog.Rows.RiscV.Lowering.lowerRiscVKorrekt,
    Graph.LowerAArch64.lowerAArch64_korrekt⟩

/-- The mapping is non-vacuous: the x86 self-mapping of relaxed store buffering is a
    TSO-consistent hardware execution of an RC11-consistent source with two unordered writes
    (`xlower_erfuellbar`) -- the relaxed SB outcome also runs on TSO hardware. -/
theorem hardwareIstRc11_erfuellbar :
    Litmus.Lowering.X86Tso.XLowerErfuellbarAussage :=
  Litmus.Lowering.X86Tso.xlower_erfuellbar

end Gabbro.Core.Speicher
