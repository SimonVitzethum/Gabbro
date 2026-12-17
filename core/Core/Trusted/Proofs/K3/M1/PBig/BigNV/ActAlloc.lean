module

public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.ActOfExec
public import Core.Trusted.Proofs.K3.M1.PBig.Big.AllocBasis

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The allocation cases of acting-step existence at `p_big` (assignment K3-NV):
  a plain or checked allocation whose size register holds `0` fails, and one
  holding `512` allocates at a basis from `allocBasis_exists`; a successful
  checked allocation sets its status register to `1`.
-/

/-- The acting step at a plain allocation of `p_big` whose size register holds
    `0` or `512`: the step exists, the invariant is kept, the counter advances
    by one, and the reference state equation holds. -/
theorem pBig_act_alloc {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PBigInv u) (hpc146 : (u.ctl 0).pc ≤ pBigBase + 146)
    (hended0 : u.ref.ended 0 = false)
    {k sz lb kd pu ly ex} (hinstr : (M.code p_big).instr (u.ctl 0).pc =
      some (.alloc k sz lb kd pu ly ex))
    (hallocReg : ((u.ctl 0).atJoin (M.code p_big)).reg sz = 0 ∨
      ((u.ctl 0).atJoin (M.code p_big)).reg sz = 512) :
    ∃ t r l' d cell w, CStep (M.code p_big) (M.decl p_big) h u
      (some (.act 0 r (visibleTo u.ref r) d cell w
        (Instr.alloc k sz lb kd pu ly ex).readsArrival)) t ∧
      PBigInv t ∧ (t.ctl 0).pc = l'.pc ∧
      Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) d u.wallTimeline
        (.alloc k sz lb kd pu ly ex) r l' ∧ (t.ctl 0).pc = (u.ctl 0).pc + 1 ∧
      t.ref = Step.apply (applyOpt u.ref r)
        (.tick 0 d (Instr.alloc k sz lb kd pu ly ex).readsArrival) := by
  obtain ⟨L, hnd, hszL, hlenL, hliveL⟩ := hu.support
  have hlen : L.length ≤ pBigBase + 146 := le_trans hlenL hpc146
  have hfit : (2 * L.length + 2) * 512 ≤ 2 ^ 64 := by
    have hlen2 : 2 * L.length + 2 ≤ 512 := by
      rw [pBigBase_eq] at hlen
      exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen) 2) (Nat.le_of_ble_eq_true rfl)
    exact le_trans (Nat.mul_le_mul hlen2 (le_refl 512))
      (by rw [show (512 : Nat) * 512 = 2 ^ 18 from rfl]
          exact Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_of_ble_eq_true rfl))
  obtain ⟨base, hbaseAlign, hbaseDisj, hbaseFreed, hbaseBound, -⟩ :=
    allocBasis_exists (pw := h.pageWords) (L := L) hnd hliveL hszL hfit hu.durRegion
  rcases hallocReg with hreg | hreg
  · have hexec := @Exec.allocFail h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.alloc k sz lb kd pu ly ex) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.alloc k sz lb kd pu ly ex)))
      u.wallTimeline k sz lb kd pu ly ex
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec, hpcv.trans rfl, hrefv⟩
  · have hpos : 0 < ((u.ctl 0).atJoin (M.code p_big)).reg sz := by omega
    have halign : 0 < ((u.ctl 0).atJoin (M.code p_big)).reg sz →
        ((u.ctl 0).atJoin (M.code p_big)).reg sz % h.pageWords = 0 →
        base % h.pageWords = 0 := by
      intro _ hm
      apply hbaseAlign
      rw [← hreg]
      exact hm
    have hoverlap : ∀ b cell, u.ref.cells b = some cell → cell.state ≠ .freed →
        b + cell.size ≤ base ∨ base + ((u.ctl 0).atJoin (M.code p_big)).reg sz ≤ b := by
      intro b cell hb hne
      rw [hreg]
      exact hbaseDisj b cell hb hne
    have hbound : base + ((u.ctl 0).atJoin (M.code p_big)).reg sz ≤ 2 ^ 64 := by
      rw [hreg]
      exact hbaseBound
    have hdur2 : ∀ b n, u.ref.durRegion = some (b, n) →
        base + ((u.ctl 0).atJoin (M.code p_big)).reg sz ≤ b ∨ b + n ≤ base ∨
          (base = b ∧ ((u.ctl 0).atJoin (M.code p_big)).reg sz = n) := by
      intro b n hd
      rw [hu.durRegion] at hd
      cases hd
    have hexec := @Exec.alloc h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.alloc k sz lb kd pu ly ex) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.alloc k sz lb kd pu ly ex)))
      u.wallTimeline k sz lb kd pu ly ex base hpos halign hoverlap hbaseFreed hbound hdur2
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec, hpcv.trans rfl, hrefv⟩

/-- The acting step at a checked allocation of `p_big` whose size register
    holds `0` or `512`: the step exists, the invariant is kept, the counter
    advances by one, on a nonzero size the status register of the new state
    holds `1`, and the reference state equation holds. -/
theorem pBig_act_allocS {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PBigInv u) (hpc146 : (u.ctl 0).pc ≤ pBigBase + 146)
    (hended0 : u.ref.ended 0 = false)
    {k st sz lb kd pu ly ex} (hinstr : (M.code p_big).instr (u.ctl 0).pc =
      some (.allocS k st sz lb kd pu ly ex))
    (hallocSReg : ((u.ctl 0).atJoin (M.code p_big)).reg sz = 0 ∨
      ((u.ctl 0).atJoin (M.code p_big)).reg sz = 512) :
    ∃ t r l' d cell w, CStep (M.code p_big) (M.decl p_big) h u
      (some (.act 0 r (visibleTo u.ref r) d cell w
        (Instr.allocS k st sz lb kd pu ly ex).readsArrival)) t ∧
      PBigInv t ∧ (t.ctl 0).pc = l'.pc ∧
      Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) d u.wallTimeline
        (.allocS k st sz lb kd pu ly ex) r l' ∧ (t.ctl 0).pc = (u.ctl 0).pc + 1 ∧
      (((u.ctl 0).atJoin (M.code p_big)).reg sz ≠ 0 → (t.ctl 0).reg st = 1) ∧
      t.ref = Step.apply (applyOpt u.ref r)
        (.tick 0 d (Instr.allocS k st sz lb kd pu ly ex).readsArrival) := by
  obtain ⟨L, hnd, hszL, hlenL, hliveL⟩ := hu.support
  have hlen : L.length ≤ pBigBase + 146 := le_trans hlenL hpc146
  have hfit : (2 * L.length + 2) * 512 ≤ 2 ^ 64 := by
    have hlen2 : 2 * L.length + 2 ≤ 512 := by
      rw [pBigBase_eq] at hlen
      exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen) 2) (Nat.le_of_ble_eq_true rfl)
    exact le_trans (Nat.mul_le_mul hlen2 (le_refl 512))
      (by rw [show (512 : Nat) * 512 = 2 ^ 18 from rfl]
          exact Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_of_ble_eq_true rfl))
  obtain ⟨base, hbaseAlign, hbaseDisj, hbaseFreed, hbaseBound, -⟩ :=
    allocBasis_exists (pw := h.pageWords) (L := L) hnd hliveL hszL hfit hu.durRegion
  rcases hallocSReg with hreg | hreg
  · have hexec := @Exec.allocSFail h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.allocS k st sz lb kd pu ly ex) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.allocS k st sz lb kd pu ly ex)))
      u.wallTimeline k st sz lb kd pu ly ex
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec, hpcv.trans rfl,
        fun hne => (hne hreg).elim, hrefv⟩
  · have hpos : 0 < ((u.ctl 0).atJoin (M.code p_big)).reg sz := by omega
    have halign : 0 < ((u.ctl 0).atJoin (M.code p_big)).reg sz →
        ((u.ctl 0).atJoin (M.code p_big)).reg sz % h.pageWords = 0 →
        base % h.pageWords = 0 := by
      intro _ hm
      apply hbaseAlign
      rw [← hreg]
      exact hm
    have hoverlap : ∀ b cell, u.ref.cells b = some cell → cell.state ≠ .freed →
        b + cell.size ≤ base ∨ base + ((u.ctl 0).atJoin (M.code p_big)).reg sz ≤ b := by
      intro b cell hb hne
      rw [hreg]
      exact hbaseDisj b cell hb hne
    have hbound : base + ((u.ctl 0).atJoin (M.code p_big)).reg sz ≤ 2 ^ 64 := by
      rw [hreg]
      exact hbaseBound
    have hdur2 : ∀ b n, u.ref.durRegion = some (b, n) →
        base + ((u.ctl 0).atJoin (M.code p_big)).reg sz ≤ b ∨ b + n ≤ base ∨
          (base = b ∧ ((u.ctl 0).atJoin (M.code p_big)).reg sz = n) := by
      intro b n hd
      rw [hu.durRegion] at hd
      cases hd
    have hexec := @Exec.allocS h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.allocS k st sz lb kd pu ly ex) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.allocS k st sz lb kd pu ly ex)))
      u.wallTimeline k st sz lb kd pu ly ex base hpos halign hoverlap hbaseFreed hbound hdur2
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec, hpcv.trans rfl,
        fun _ => by rw [hctlv, updAtSelf]; simp only [Ctl.set, updAtSelf], hrefv⟩

/-- The acting step at a clock read of `p_big`: the step exists (the read
    value is the elapsed time on isolated hardware and the wall time
    otherwise), the invariant is kept, the counter advances by one, and the
    reference state equation holds. -/
theorem pBig_act_clock {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PBigInv u) (hended0 : u.ref.ended 0 = false)
    {cr : Reg} (hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.clock cr)) :
    ∃ t r l' d cell w, CStep (M.code p_big) (M.decl p_big) h u
      (some (.act 0 r (visibleTo u.ref r) d cell w
        (Instr.clock cr).readsArrival)) t ∧
      PBigInv t ∧ (t.ctl 0).pc = l'.pc ∧
      Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) d u.wallTimeline
        (.clock cr) r l' ∧ (t.ctl 0).pc = (u.ctl 0).pc + 1 ∧
      t.ref = Step.apply (applyOpt u.ref r)
        (.tick 0 d (Instr.clock cr).readsArrival) := by
  by_cases hiso : h.isolated (u.ref.dom 0) = true
  · have hprem : (h.isolated (u.ref.dom 0) = true →
        u.ref.elapsed (u.ref.dom 0) = u.ref.elapsed (u.ref.dom 0)) ∧
        (h.isolated (u.ref.dom 0) = false →
          u.ref.elapsed (u.ref.dom 0) = h.wall u.wallTimeline) := by
      refine ⟨fun _ => rfl, fun hh => ?_⟩
      rw [hiso] at hh
      cases hh
    have hexec := @Exec.clock h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.clock cr) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.clock cr))) u.wallTimeline cr
      (u.ref.elapsed (u.ref.dom 0)) hprem
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec, hpcv.trans rfl, hrefv⟩
  · have hprem : (h.isolated (u.ref.dom 0) = true →
        h.wall u.wallTimeline = u.ref.elapsed (u.ref.dom 0)) ∧
        (h.isolated (u.ref.dom 0) = false →
          h.wall u.wallTimeline = h.wall u.wallTimeline) := by
      exact ⟨fun hh => (hiso hh).elim, fun _ => rfl⟩
    have hexec := @Exec.clock h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.clock cr) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.clock cr))) u.wallTimeline cr
      (h.wall u.wallTimeline) hprem
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec, hpcv.trans rfl, hrefv⟩

end Gabbro.Core.Goal.M1
