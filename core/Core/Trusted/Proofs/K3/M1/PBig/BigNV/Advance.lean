module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.AllocBasis
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.ActOfExec
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.ActAllocP

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Acting-step existence at `p_big` (assignment K3-NV): from an invariant state whose
  instruction satisfies the register conditions of `Cond0a` to `Cond3b`, context `0`
  executes it, the invariant is kept, and the counter advances by one, except at the
  branch at offset `1`, taken to address `7`. Relative to `pBigBase` throughout.
-/

/-- The next acting step at `p_big` from an invariant state at body offset at most
    `146` whose instruction meets the register conditions: the step exists with its
    execution, the invariant is kept, and the counter lands where the instruction
    sends it (the branch target, the jump target, or the next address). On a
    successful checked allocation the status register of the new state holds `1`. -/
theorem pBig_act_next {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PBigInv u) (hpc146 : (u.ctl 0).pc ≤ pBigBase + 146)
    {i : Instr} (hinstr : (M.code p_big).instr (u.ctl 0).pc = some i)
    (halloc : ∀ k sz lb kd pu ly ex, i = .alloc k sz lb kd pu ly ex →
      ((u.ctl 0).atJoin (M.code p_big)).reg sz = 0 ∨
        ((u.ctl 0).atJoin (M.code p_big)).reg sz = 512)
    (hallocS : ∀ k st sz lb kd pu ly ex, i = .allocS k st sz lb kd pu ly ex →
      ((u.ctl 0).atJoin (M.code p_big)).reg sz = 0 ∨
        ((u.ctl 0).atJoin (M.code p_big)).reg sz = 512)
    (hallocP : ∀ k st pg lb pu, i = .allocP k st pg lb pu →
      ((u.ctl 0).atJoin (M.code p_big)).reg pg = 0 ∨
        ((u.ctl 0).atJoin (M.code p_big)).reg pg = 1)
    (hlock : ∀ lk rk, i ≠ .lock lk rk)
    (hjoin : ∀ r, i ≠ .join r)
    (hpreempt : ∀ r, i ≠ .preempt r) (hstop : i ≠ .stop) :
    ∃ t r l' d cell w, CStep (M.code p_big) (M.decl p_big) h u
      (some (.act 0 r (visibleTo u.ref r) d cell w i.readsArrival)) t ∧
      PBigInv t ∧ (t.ctl 0).pc = l'.pc ∧
      Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) d u.wallTimeline i r l' ∧
      ((∀ r tg, i = .branch r tg →
        (((u.ctl 0).atJoin (M.code p_big)).reg r ≠ 0 → (t.ctl 0).pc = tg) ∧
        (((u.ctl 0).atJoin (M.code p_big)).reg r = 0 →
          (t.ctl 0).pc = (u.ctl 0).pc + 1)) ∧
      (∀ tg, i = .jump tg → (t.ctl 0).pc = tg) ∧
      ((∀ r tg, i ≠ .branch r tg) → (∀ tg, i ≠ .jump tg) →
        (t.ctl 0).pc = (u.ctl 0).pc + 1) ∧
      (∀ k st sz lb kd pu ly ex, i = .allocS k st sz lb kd pu ly ex →
        ((u.ctl 0).atJoin (M.code p_big)).reg sz ≠ 0 → (t.ctl 0).reg st = 1) ∧
      (∀ k st pg lb pu, i = .allocP k st pg lb pu →
        ((u.ctl 0).atJoin (M.code p_big)).reg pg ≠ 0 → (t.ctl 0).reg st = 1) ∧
      t.ref = Step.apply (applyOpt u.ref r) (.tick 0 d i.readsArrival)) := by
  have hb := pBigBase_eq
  have hended0 : u.ref.ended 0 = false := hu.ended.2.1 (by omega)
  cases i with
  | const r n =>
    have hexec := @Exec.const h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.const r n) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.const r n))) u.wallTimeline r n
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | arith o r a b =>
    have hexec := @Exec.arith h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.arith o r a b) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.arith o r a b))) u.wallTimeline o r a b
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | jump t =>
    have hexec := @Exec.jump h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.jump t) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.jump t))) u.wallTimeline t
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he,
      fun tg he => by
        cases he
        exact hpcv.trans rfl,
      fun hne => (hne t rfl).elim,
      fun k st sz lb kd pu ly ex he => by cases he,
      fun k st pg lb pu he => by cases he, hrefv⟩
  | branch r t =>
    by_cases hreg0 : ((u.ctl 0).atJoin (M.code p_big)).reg r = 0
    · have hexec := @Exec.branchNext h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
        (h.dur (.branch r t) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.branch r t))) u.wallTimeline r t hreg0
      obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
        pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun r' tg he => by
          cases he
          exact ⟨fun hne => (hne hreg0).elim, fun _ => hpcv.trans rfl⟩,
        fun tg he => by cases he,
        fun hne => (hne r t rfl).elim,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
    · have hexec := @Exec.branchTaken h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
        (h.dur (.branch r t) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.branch r t))) u.wallTimeline r t hreg0
      obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
        pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun r' tg he => by
          cases he
          exact ⟨fun _ => hpcv.trans rfl, fun hz => (hreg0 hz).elim⟩,
        fun tg he => by cases he,
        fun hne => (hne r t rfl).elim,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | alloc k sz lb kd pu ly ex =>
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
    rcases halloc k sz lb kd pu ly ex rfl with hreg | hreg
    · have hexec := @Exec.allocFail h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
        (h.dur (.alloc k sz lb kd pu ly ex) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.alloc k sz lb kd pu ly ex)))
        u.wallTimeline k sz lb kd pu ly ex
      obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
        pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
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
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | free k =>
    have hexec := @Exec.free h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.free k) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.free k))) u.wallTimeline k
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | load r k off order ty width =>
    have hexec := @Exec.load h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.load r k off order ty width) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.load r k off order ty width))) u.wallTimeline r k off order ty width
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | store k off v order ty width auth =>
    have hexec := @Exec.store h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.store k off v order ty width auth) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.store k off v order ty width auth))) u.wallTimeline k off v order ty width auth
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | swap r k off v order ty width =>
    have hexec := @Exec.swap h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.swap r k off v order ty width) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.swap r k off v order ty width))) u.wallTimeline r k off v order ty width
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | fence order =>
    have hexec := @Exec.fence h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.fence order) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.fence order))) u.wallTimeline order
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | send qid payload label channel released auth =>
    have hexec := @Exec.send h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.send qid payload label channel released auth)
        (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.send qid payload label channel released auth)))
      u.wallTimeline qid payload label channel released auth
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | ask qid =>
    have hexec := @Exec.ask h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.ask qid) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.ask qid))) u.wallTimeline qid
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | take m qid =>
    have hexec := @Exec.take h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.take m qid) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.take m qid))) u.wallTimeline m qid
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | grant k dst auth =>
    have hexec := @Exec.grant h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.grant k dst auth) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.grant k dst auth))) u.wallTimeline k dst auth
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | pick k ii =>
    have hexec := @Exec.pick h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.pick k ii) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.pick k ii))) u.wallTimeline k ii
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | quarantine k =>
    have hexec := @Exec.quarantine h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.quarantine k) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.quarantine k))) u.wallTimeline k
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | revoke k =>
    have hexec := @Exec.revoke h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.revoke k) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.revoke k))) u.wallTimeline k
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | erase k =>
    have hexec := @Exec.erase h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.erase k) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.erase k))) u.wallTimeline k
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | persist k =>
    have hexec := @Exec.persist h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.persist k) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.persist k))) u.wallTimeline k
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | protect k =>
    have hexec := @Exec.protect h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.protect k) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.protect k))) u.wallTimeline k
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | spawn r dom =>
    have hexec := @Exec.spawn h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.spawn r dom) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.spawn r dom))) u.wallTimeline r dom
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | join r => exact (hjoin r rfl).elim
  | stop => exact (hstop rfl).elim
  | switchDomain dom =>
    have hexec := @Exec.switchDomain h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.switchDomain dom) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.switchDomain dom))) u.wallTimeline dom
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | clock r =>
    by_cases hiso : h.isolated (u.ref.dom 0) = true
    · have hprem : (h.isolated (u.ref.dom 0) = true →
          u.ref.elapsed (u.ref.dom 0) = u.ref.elapsed (u.ref.dom 0)) ∧
          (h.isolated (u.ref.dom 0) = false →
            u.ref.elapsed (u.ref.dom 0) = h.wall u.wallTimeline) := by
        refine ⟨fun _ => rfl, fun hh => ?_⟩
        rw [hiso] at hh
        cases hh
      have hexec := @Exec.clock h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
        (h.dur (.clock r) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.clock r))) u.wallTimeline r
        (u.ref.elapsed (u.ref.dom 0)) hprem
      obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
        pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
    · have hprem : (h.isolated (u.ref.dom 0) = true →
          h.wall u.wallTimeline = u.ref.elapsed (u.ref.dom 0)) ∧
          (h.isolated (u.ref.dom 0) = false →
            h.wall u.wallTimeline = h.wall u.wallTimeline) := by
        exact ⟨fun hh => (hiso hh).elim, fun _ => rfl⟩
      have hexec := @Exec.clock h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
        (h.dur (.clock r) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.clock r))) u.wallTimeline r
        (h.wall u.wallTimeline) hprem
      obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
        pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | hash r a b =>
    have hexec := @Exec.hash h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.hash r a b) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.hash r a b))) u.wallTimeline r a b
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | crypto key nonce purpose algo =>
    have hexec := @Exec.crypto h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.crypto key nonce purpose algo) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.crypto key nonce purpose algo))) u.wallTimeline key nonce purpose algo
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | wrap key dest =>
    have hexec := @Exec.wrap h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.wrap key dest) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.wrap key dest))) u.wallTimeline key dest
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | lock lk rk => exact (hlock lk rk rfl).elim
  | unlock lk =>
    have hexec := @Exec.unlock h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.unlock lk) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.unlock lk))) u.wallTimeline lk
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | ctEq r a b =>
    have hexec := @Exec.ctEq h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.ctEq r a b) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.ctEq r a b))) u.wallTimeline r a b
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | mark pp =>
    have hexec := @Exec.mark h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.mark pp) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.mark pp))) u.wallTimeline pp
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | require pp =>
    have hexec := @Exec.require h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.require pp) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.require pp))) u.wallTimeline pp
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | assert r =>
    have hexec := @Exec.assert h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.assert r) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.assert r))) u.wallTimeline r
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | msgPayload r m =>
    have hexec := @Exec.msgPayload h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.msgPayload r m) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.msgPayload r m))) u.wallTimeline r m
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | share k dst =>
    have hexec := @Exec.share h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.share k dst) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.share k dst))) u.wallTimeline k dst
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | msgPresent r m =>
    have hexec := @Exec.msgPresent h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.msgPresent r m) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.msgPresent r m))) u.wallTimeline r m
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | mac r key data purpose =>
    have hexec := @Exec.mac h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.mac r key data purpose) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.mac r key data purpose))) u.wallTimeline r key data purpose
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | flushTiming =>
    have hexec := @Exec.flushTiming h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur .flushTiming (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) .flushTiming)) u.wallTimeline
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k st sz lb kd pu ly ex he => by cases he,
        fun k st pg lb pu he => by cases he, hrefv⟩
  | preempt r => exact (hpreempt r rfl).elim
  | allocS k st sz lb kd pu ly ex =>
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
    rcases hallocS k st sz lb kd pu ly ex rfl with hreg | hreg
    · have hexec := @Exec.allocSFail h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
        (h.dur (.allocS k st sz lb kd pu ly ex) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.allocS k st sz lb kd pu ly ex)))
        u.wallTimeline k st sz lb kd pu ly ex
      obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
        pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k' st' sz' lb' kd' pu' ly' ex' he hne => by
          cases he
          exact (hne hreg).elim,
        fun k st pg lb pu he => by cases he, hrefv⟩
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
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun r tg he => by cases he, fun tg he => by cases he,
        fun _ _ => hpcv.trans rfl,
        fun k' st' sz' lb' kd' pu' ly' ex' he hne => by
          cases he
          rw [hctlv, updAtSelf]
          simp only [Ctl.set, updAtSelf],
        fun k st pg lb pu he => by cases he, hrefv⟩
  | allocP k st pg lb pu =>
    obtain ⟨t, r, l', d, cell, w, hstep, hinv, hpcv, hexec, hpc', hstatus, hrefp⟩ :=
      pBig_act_allocP hM hpw hf hc hu hpc146 hended0 hinstr (hallocP k st pg lb pu rfl)
    exact ⟨t, r, l', d, cell, w, hstep, hinv, hpcv, hexec,
      fun r' tg he => by cases he,
      fun tg he => by cases he,
      fun _ _ => hpc',
      fun k' st' sz' lb' kd' pu' ly' ex' he => by cases he,
      (fun k' st' pg' lb' pu' he hne => by
        cases he
        exact hstatus hne), hrefp⟩

end Gabbro.Core.Goal.M1
