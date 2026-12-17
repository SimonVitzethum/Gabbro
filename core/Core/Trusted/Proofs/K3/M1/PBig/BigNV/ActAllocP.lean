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
  allocates a page at a basis from `allocBasis_exists`.
-/

/-- The acting step at a page allocation of `p_big` from an invariant state whose
    page register holds `0` or `1`, away from the branch at offset `1`. -/
theorem pBig_act_allocP {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PBigInv u) (hpc95 : (u.ctl 0).pc ≤ pBigBase + 95)
    (hpc109 : (u.ctl 0).pc ≠ pBigBase + 109)
    (hpc1eq : ¬ (u.ctl 0).pc = pBigBase + 1)
    {k st pg : Reg} {lb pu : Nat}
    (hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.allocP k st pg lb pu))
    (hallocP : ((u.ctl 0).atJoin (M.code p_big)).reg pg = 0 ∨
      ((u.ctl 0).atJoin (M.code p_big)).reg pg = 1) :
    ∃ t r l' d cell w, CStep (M.code p_big) (M.decl p_big) h u
      (some (.act 0 r (visibleTo u.ref r) d cell w
        (Instr.allocP k st pg lb pu).readsArrival)) t ∧
      PBigInv t ∧ (t.ctl 0).pc = l'.pc ∧
      Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) d u.wallTimeline
        (.allocP k st pg lb pu) r l' ∧
      (((u.ctl 0).pc ≠ pBigBase + 1 → (t.ctl 0).pc = (u.ctl 0).pc + 1) ∧
        ((u.ctl 0).pc = pBigBase + 1 → (t.ctl 0).pc = 9)) := by
  have hb : pBigBase = 6 := pBigBase_eq
  obtain ⟨L, hnd, hszL, hlenL, hliveL⟩ := hu.support
  have hlen : L.length ≤ pBigBase + 95 := le_trans hlenL hpc95
  have hfit : (2 * L.length + 2) * 512 ≤ 2 ^ 64 :=
    le_trans (Nat.mul_le_mul
      ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen) 2).trans
        (by rw [pBigBase_eq]; exact Nat.le_of_ble_eq_true rfl)) (le_refl 512))
      (le_trans (Nat.mul_le_mul (Nat.le_of_ble_eq_true rfl) (le_refl 512))
        (by rw [show (256 : Nat) * 512 = 2 ^ 17 from rfl]
            exact Nat.pow_le_pow_right (Nat.le_of_ble_eq_true rfl)
              (Nat.le_of_ble_eq_true rfl)))
  obtain ⟨base, hbaseAlign, hbaseDisj, hbaseFreed, hbaseBound, -⟩ :=
    allocBasis_exists (pw := h.pageWords) (L := L) hnd hliveL hszL hfit hu.durRegion
  rcases hallocP with hreg | hreg
  · have hexec := @Exec.allocPFail h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.allocP k st pg lb pu) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.allocP k st pg lb pu)))
      u.wallTimeline k st pg lb pu (Or.inl hreg)
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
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
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩

end Gabbro.Core.Goal.M1
