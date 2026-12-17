module

public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.ActOfExec
public import Core.Trusted.Proofs.K3.M1.PBig.Big.AllocBasis

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The page-allocation case of acting-step existence at `p_big` (assignment K3-NV):
  a page allocation whose page register holds `0` fails, and one holding `1`
  allocates a page at a basis from `allocBasis_exists`. On success the status
  register is set to `1`.
-/

/-- The acting step at a page allocation of `p_big` from an invariant state whose
    page register holds `0` or `1`: the step exists, the invariant is kept, the
    counter advances by one, and on a nonzero page count the status register
    of the new state holds `1`. -/
theorem pBig_act_allocP {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PBigInv u) (hpc146 : (u.ctl 0).pc ≤ pBigBase + 146)
    (hended0 : u.ref.ended 0 = false)
    {k st pg : Reg} {lb pu : Nat}
    (hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.allocP k st pg lb pu))
    (hallocP : ((u.ctl 0).atJoin (M.code p_big)).reg pg = 0 ∨
      ((u.ctl 0).atJoin (M.code p_big)).reg pg = 1) :
    ∃ t r l' d cell w, CStep (M.code p_big) (M.decl p_big) h u
      (some (.act 0 r (visibleTo u.ref r) d cell w
        (Instr.allocP k st pg lb pu).readsArrival)) t ∧
      PBigInv t ∧ (t.ctl 0).pc = l'.pc ∧
      Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) d u.wallTimeline
        (.allocP k st pg lb pu) r l' ∧ (t.ctl 0).pc = (u.ctl 0).pc + 1 ∧
      (((u.ctl 0).atJoin (M.code p_big)).reg pg ≠ 0 → (t.ctl 0).reg st = 1) := by
  obtain ⟨L, hnd, hszL, hlenL, hliveL⟩ := hu.support
  have hlen : L.length ≤ pBigBase + 146 := le_trans hlenL hpc146
  have hfit : (2 * L.length + 2) * 512 ≤ 2 ^ 64 := by
    have hlen2 : 2 * L.length + 2 ≤ 512 := by
      have hb2 := pBigBase_eq
      omega
    exact le_trans (Nat.mul_le_mul hlen2 (le_refl 512))
      (by rw [show (512 : Nat) * 512 = 2 ^ 18 from rfl]
          exact Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨base, hbaseAlign, hbaseDisj, hbaseFreed, hbaseBound, -⟩ :=
    allocBasis_exists (pw := h.pageWords) (L := L) hnd hliveL hszL hfit hu.durRegion
  rcases hallocP with hreg | hreg
  · have hexec := @Exec.allocPFail h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.allocP k st pg lb pu) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.allocP k st pg lb pu)))
      u.wallTimeline k st pg lb pu
    obtain ⟨v, hstep, hinv, hpcv, hctlv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec, hpcv.trans rfl,
      fun hne => (hne hreg).elim⟩
  · have hpos : 0 < ((u.ctl 0).atJoin (M.code p_big)).reg pg := by omega
    have hbase0 : base % h.pageWords = 0 := by
      apply hbaseAlign
      rw [hpw]
    have hoverlap : ∀ b cell, u.ref.cells b = some cell → cell.state ≠ .freed →
        b + cell.size ≤ base ∨
          base + ((u.ctl 0).atJoin (M.code p_big)).reg pg * h.pageWords ≤ b := by
      intro b cell hb hne
      rw [hreg, hpw, Nat.one_mul]
      exact hbaseDisj b cell hb hne
    have hbound : base + ((u.ctl 0).atJoin (M.code p_big)).reg pg * h.pageWords ≤ 2 ^ 64 := by
      rw [hreg, hpw, Nat.one_mul]
      exact hbaseBound
    have hdur2 : ∀ b n, u.ref.durRegion = some (b, n) →
        base + ((u.ctl 0).atJoin (M.code p_big)).reg pg * h.pageWords ≤ b ∨
          b + n ≤ base ∨
          (base = b ∧ ((u.ctl 0).atJoin (M.code p_big)).reg pg * h.pageWords = n) := by
      intro b n hd
      rw [hu.durRegion] at hd
      cases hd
    have hexec := @Exec.allocP h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.allocP k st pg lb pu) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.allocP k st pg lb pu)))
      u.wallTimeline k st pg lb pu base hpos hbase0 hoverlap hbaseFreed hbound hdur2
    obtain ⟨v, hstep, hinv, hpcv, hctlv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    refine ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec, hpcv.trans rfl, ?_⟩
    intro _
    cases hstep with
    | act hfin hout hstarted hended hinstr' hexec' =>
      show (((upd u.ctl 0 (((u.ctl 0).atJoin (M.code p_big)).withCap k
        ⟨base, (u.ref.cells base).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab k
        (joinLabel (((u.ctl 0).atJoin (M.code p_big)).lab pg)
          (((u.ctl 0).atJoin (M.code p_big)).ctlLab)) |>.set st 1
        (joinLabel (1 <<< 64) (((u.ctl 0).atJoin (M.code p_big)).ctlLab))) 0).reg st = 1
      rw [updAtSelf]
      rfl

end Gabbro.Core.Goal.M1
