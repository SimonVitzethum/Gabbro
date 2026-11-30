/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/Litmus.lean
  Subject:   LOWERING PROOF, PART (3): the litmus counter-example. Lowering SB, MP and IRIW with
             `seq_cst` accesses gives the RCsc annotation in the target. The row's forbidden-outcome
             theorems then rule out exactly the non-SC outcomes: the RCsc preserves-program-order
             rule supplies the `ppo` premises and the external reads-from / from-read edges are
             those of the row. No concrete graph is constructed; every statement quantifies over
             all RVWMO-consistent targets.
 -/
module

public import Core.Katalog.Rows.RiscV.Lowering.Erfuellbar
public import Core.Katalog.Rows.RiscV.Beweise

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

/-- **Store buffering after a seq_cst lowering is forbidden.** Both reads taking the initial
    value would close the `ppo ; rb ; ppo ; rb` cycle of the row's `sb_verboten`. -/
def LowerRiscVSbScAussage : Prop :=
  ¬ ∃ (F Ort Wert : Type) (H : Graph F Ort Wert) (W : Welt F) (a₁ b₁ a₂ b₂ : F),
      RvwmoKonsistent H W ∧
      H.sc a₁ ∧ H.sc b₁ ∧ H.sc a₂ ∧ H.sc b₂ ∧
      H.po a₁ b₁ ∧ H.po a₂ b₂ ∧ H.rb b₁ a₂ ∧ H.rb b₂ a₁

theorem lowerRiscVSbSc : LowerRiscVSbScAussage := by
  rintro ⟨F, Ort, Wert, H, W, a₁, b₁, a₂, b₂, hk, hs1, hs2, hs3, hs4, hp1, hp2, hr1, hr2⟩
  exact sb_verboten ⟨F, Ort, Wert, H, W, hk, a₁, b₁, a₂, b₂,
    ppoVonRcsc hs1 hp1 hs2, hr1, ppoVonRcsc hs3 hp2 hs4, hr2⟩

/-- **Message passing after a seq_cst lowering is forbidden.** A stale data read closes the
    `ppo ; rfe ; ppo ; rb` cycle of the row's `mp_verboten`. -/
def LowerRiscVMpScAussage : Prop :=
  ¬ ∃ (F Ort Wert : Type) (H : Graph F Ort Wert) (W : Welt F) (wd wf rf' rd : F),
      RvwmoKonsistent H W ∧
      H.sc wd ∧ H.sc wf ∧ H.sc rf' ∧ H.sc rd ∧
      H.po wd wf ∧ rfe H W wf rf' ∧ H.po rf' rd ∧ H.rb rd wd

theorem lowerRiscVMpSc : LowerRiscVMpScAussage := by
  rintro ⟨F, Ort, Wert, H, W, wd, wf, rf', rd, hk, hsd, hsf, hsr, hdr, hp1, hrfe, hp2, hrb⟩
  exact mp_verboten ⟨F, Ort, Wert, H, W, hk, wd, wf, rf', rd,
    ppoVonRcsc hsd hp1 hsf, hrfe, ppoVonRcsc hsr hp2 hdr, hrb⟩

/-- **IRIW after a seq_cst lowering is forbidden.** Two disagreeing readers close the six-edge
    cycle of the row's `iriw_verboten`. -/
def LowerRiscVIriwScAussage : Prop :=
  ¬ ∃ (F Ort Wert : Type) (H : Graph F Ort Wert) (W : Welt F)
      (wx wy r1x r1y r2y r2x : F),
      RvwmoKonsistent H W ∧
      H.sc wx ∧ H.sc wy ∧ H.sc r1x ∧ H.sc r1y ∧ H.sc r2y ∧ H.sc r2x ∧
      rfe H W wx r1x ∧ H.po r1x r1y ∧ H.rb r1y wy ∧
      rfe H W wy r2y ∧ H.po r2y r2x ∧ H.rb r2x wx

theorem lowerRiscVIriwSc : LowerRiscVIriwScAussage := by
  rintro ⟨F, Ort, Wert, H, W, wx, wy, r1x, r1y, r2y, r2x, hk,
    hsx, hsy, hs1x, hs1y, hs2y, hs2x,
    fe1, hp1, rb1, fe2, hp2, rb2⟩
  exact iriw_verboten ⟨F, Ort, Wert, H, W, hk, wx, wy, r1x, r1y, r2y, r2x,
    fe1, ppoVonRcsc hs1x hp1 hs1y, rb1, fe2, ppoVonRcsc hs2y hp2 hs2x, rb2⟩

/-- **Part (3) statement:** with `seq_cst` the lowered target admits only the SC outcomes of SB,
    MP and IRIW. -/
def LowerRiscVLitmusAussage : Prop :=
  LowerRiscVSbScAussage ∧ LowerRiscVMpScAussage ∧ LowerRiscVIriwScAussage

/-- All three litmus outcomes are ruled out by the row's theorems. -/
theorem lowerRiscVLitmus : LowerRiscVLitmusAussage :=
  ⟨lowerRiscVSbSc, lowerRiscVMpSc, lowerRiscVIriwSc⟩

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
