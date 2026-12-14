module

public import Core.Trusted.Proofs.K3.S.SystemS
public import Core.Trusted.Proofs.K3.S.SecureS
public import Core.Trusted.Proofs.K3.S.ProgressS
public import Core.Trusted.Proofs.K3.S.ProbSecureS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The S assembly for `M0` and `p0` (assignment K3-GS): the image machine of `p0` is lawful, the
  host contract of `p0` backs persistently exactly the durable range of its image (empty), and
  `S.SGoal` for `M0` follows from the ideal-refinement leg `RefinesIdealS` of the image: every
  other conjunct of `ImageKept` is one of the `k3_s_*` legs over the runs of the image, and the
  system conjunct is `k3_sgoal_system`.
-/

/-- The implementation machine of `p0` on S is lawful, under every host and hardware (no
    hypothesis is owed: `implS_lawful` is unconditional). -/
theorem k3_s_lawful : ∀ (os : S.Os) (hw : S.SHw), (S.implS (M0.simage p0) os hw).Lawful :=
  fun _ _ => IdealRun.implS_lawful

/-- The host contract of `p0` backs persistently exactly the durable range its image declares:
    both sides are `false` everywhere, the image declaring no durable region. -/
theorem k3_s_persistent : ∀ x, (M0.scontract p0).persistent x =
    S.Taint.inDurable (M0.simage p0) x := by
  intro x
  have hdur_none : (M0.simage p0).decl.durable = none := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable, -, -⟩ :=
      p0_sdeclOf
    rw [p0_simage_decl]
    exact hdurable
  have hpers : (M0.scontract p0).persistent x = false := p0_scontract.2.2.2 x
  rw [hpers]
  simp only [S.Taint.inDurable, hdur_none]

/-- The image of `p0` keeps every statement of `ImageKept`, assuming the ideal-refinement leg
    `RefinesIdealS` of its image under the given host and hardware. -/
theorem k3_s_imageKept_of_refines {os : S.Os} {hw : S.SHw}
    (hos : S.OsOk (M0.scontract p0) os) (hhw : M0.hwOkS p0 hw)
    (href : S.RefinesIdealS (M0.simage p0) os hw) :
    (∀ tr s, S.SRun (M0.simage p0) os hw (S.SState.start os) tr s →
        S.OutsideKeeps tr (M0.simage p0) hw hw.confined →
        S.Guarantees tr (M0.simage p0) hw s ∧ S.Guarantees2 tr (M0.simage p0) hw) ∧
    (∀ ℓ, S.Secure (M0.simage p0) os hw ℓ false ∧ S.Secure (M0.simage p0) os hw ℓ true ∧
      S.ProbSecure (M0.simage p0) os hw ℓ) ∧
    S.ProbGuaranteesS (M0.simage p0) os hw ∧ S.Deterministic (M0.simage p0) os hw ∧
    S.SeqConsistent (M0.simage p0) os hw ∧ S.Portable (M0.simage p0) os hw ∧
    S.Progresses (M0.simage p0) os hw ∧ S.SharesKept (M0.simage p0) os hw ∧
    S.Continues (M0.simage p0) os hw ∧ S.RefinesIdealS (M0.simage p0) os hw ∧
    S.EffectsFaithful (M0.simage p0) os hw ∧ S.FaultsMasked (M0.simage p0) os hw :=
  ⟨fun _ _ hrun _ => ⟨k3_s_guarantees hos hhw hrun, k3_s_guarantees2 hos hhw hrun⟩,
    fun ℓ => ⟨k3_s_secure hos hhw ℓ false, k3_s_secure hos hhw ℓ true,
      k3_s_probSecure hos hhw ℓ⟩,
    k3_s_probGuaranteesS hos hhw, k3_s_deterministic hos hhw, k3_s_seqConsistent hos hhw,
    k3_s_portable hos hhw, k3_s_progresses hos hhw, k3_s_sharesKept hos hhw,
    k3_s_continues hos hhw, href, k3_s_effectsFaithful hos hhw, k3_s_faultsMasked hos hhw⟩

/-- The S goal of `M0`, assuming the ideal-refinement leg of the image of `p0` under every host
    keeping its contract and every hardware its rows admit. -/
theorem k3_sgoal_of_refines
    (href : ∀ (os : S.Os) (hw : S.SHw), S.OsOk (M0.scontract p0) os → M0.hwOkS p0 hw →
      S.RefinesIdealS (M0.simage p0) os hw) :
    S.SGoal M0.srules M0.sdeclOf M0.scontract (fun p => M0.accepts p = true) M0.hwOkS := by
  refine ⟨?_, k3_sgoal_system⟩
  intro p hp
  have hp0 : p = p0 := (m0_accepts_iff p).mp hp
  subst hp0
  refine ⟨m0_splits p0, fun hw hhw => ?_⟩
  show S.ImageKept (M0.simage p0) (M0.scontract p0) hw
  refine ⟨k3_s_persistent, fun os hos => ?_⟩
  exact k3_s_imageKept_of_refines hos hhw (href os hw hos hhw)

/-- The lawful conjunct of `GabbroGoal` on S for `M0`: every accepted program (only `p0`) under
    rows-holding hardware has a lawful implementation machine on S under every host keeping its
    contract. -/
theorem k3_s_lawful_goal : ∀ p h, M0.accepts p → M0.rowsHold p h →
    ∀ os hw, M0.hwOkS p hw → S.OsOk (M0.scontract p) os →
      (S.implS (M0.simage p) os hw).Lawful := by
  intro p _ hp _ os hw _ _
  have hp0 : p = p0 := (m0_accepts_iff p).mp hp
  subst hp0
  exact k3_s_lawful os hw

end Gabbro.Core.Goal
