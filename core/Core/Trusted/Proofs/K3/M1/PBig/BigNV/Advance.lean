module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.AllocBasis
public import Core.Trusted.Proofs.K3.M1.PBig.Big4.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Acting-step existence at `p_big` (assignment K3-NV): from an invariant state whose
  instruction satisfies the register conditions discharged in `Cond0` to `Cond3`,
  context `0` executes its instruction, the invariant is kept (by the classification
  `cstep_pBig_class`), and the program counter advances by one, except at the branch
  at body offset `1`, which is taken to offset `3`. Allocation bases come from
  `allocBasis_exists` over the support list of the invariant. The statement is
  relative to `pBigBase` throughout, so a header change that keeps body offsets
  keeps every proof here.
-/

/-- An acting step at `p_big` from an execution of the instruction at context `0`:
    the step exists, the invariant is kept, and the control after it is the
    execution's control. -/
theorem pBig_act_of_exec {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PBigInv u) (hpc109 : (u.ctl 0).pc ≠ pBigBase + 109)
    {i : Instr} {r : Option Step} {l : Ctl}
    (hinstr : (M.code p_big).instr (u.ctl 0).pc = some i)
    (hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
      u.wallTimeline i r l) :
    ∃ v, CStep (M.code p_big) (M.decl p_big) h u
      (some (.act 0 r (visibleTo u.ref r)
        (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
        (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i))
        i.readsArrival)) v ∧ PBigInv v ∧ (v.ctl 0).pc = l.pc := by
  have hstarted0 : u.ref.started 0 = true := by
    rw [hu.started 0]
    rfl
  have hended0 : u.ref.ended 0 = false := hu.ended.2.1 hpc109
  have hout0 : (M.decl p_big).outside 0 = false := pBig_declAt.1.2 0 (by decide)
  have hfin : ¬ CodeFinal (M.decl p_big) u := by
    intro hfin
    have hend := hfin 0 hstarted0 hout0
    rw [hended0] at hend
    cases hend
  have hstep : CStep (M.code p_big) (M.decl p_big) h u
      (some (.act 0 r (visibleTo u.ref r)
        (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
        (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i))
        i.readsArrival))
      ⟨Step.apply (applyOpt u.ref r)
          (.tick 0 (h.dur i (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) i)) i.readsArrival),
        upd u.ctl 0 l,
        upd u.uarch (h.timingCell (u.ref.dom 0))
          (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i)),
        u.timeline ++ [(0, (applyOpt u.ref r).dom 0,
          h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))]⟩ :=
    CStep.act hfin hout0 hstarted0 hended0 hinstr hexec
  have hpw' : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512 :=
    ⟨⟨9, by omega⟩, by omega⟩
  refine ⟨_, hstep, ?_, rfl⟩
  rcases cstep_pBig_class hM hc hf hpw' hu hstep with (⟨hinv, -, -⟩ | h2 | h3)
  · exact hinv
  · obtain ⟨-, -, -, -, heq, -, -, -, -, -, -, -, -, -⟩ := h2
    simp only [reduceCtorEq] at heq
  · obtain ⟨-, -, -, -, -, -, -, -, heq, -, -, -, -, -, -, -, -, -, -, -⟩ := h3
    simp only [reduceCtorEq] at heq

/-- The next acting step at `p_big` from an invariant state at body offset at most
    `95` whose instruction meets the register conditions: the step exists with its
    execution, the invariant is kept, and the counter advances by one, except at
    offset `1`, where the taken branch lands at offset `3`. -/
theorem pBig_act_next {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PBigInv u) (hpc95 : (u.ctl 0).pc ≤ pBigBase + 95)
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
    (hbranch : ∀ r t, i = .branch r t →
      ((u.ctl 0).atJoin (M.code p_big)).reg r ≠ 0 ∧ t = 9 ∧
        (u.ctl 0).pc = pBigBase + 1)
    (hlock96 : ∀ lk rk, i = .lock lk rk → (u.ctl 0).pc = pBigBase + 96)
    (hjump : ∀ t, i ≠ .jump t) (hjoin : ∀ r, i ≠ .join r)
    (hpreempt : ∀ r, i ≠ .preempt r) (hstop : i ≠ .stop)
    (hpc1 : (u.ctl 0).pc = pBigBase + 1 → ∃ r t, i = .branch r t) :
    ∃ t r l' d cell w, CStep (M.code p_big) (M.decl p_big) h u
      (some (.act 0 r (visibleTo u.ref r) d cell w i.readsArrival)) t ∧
      PBigInv t ∧ (t.ctl 0).pc = l'.pc ∧
      Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) d u.wallTimeline i r l' ∧
      (((u.ctl 0).pc ≠ pBigBase + 1 → (t.ctl 0).pc = (u.ctl 0).pc + 1) ∧
        ((u.ctl 0).pc = pBigBase + 1 → (t.ctl 0).pc = 9)) := by
  have hb : pBigBase = 6 := pBigBase_eq
  have hpc109 : (u.ctl 0).pc ≠ pBigBase + 109 := by omega
  by_cases hpc1eq : (u.ctl 0).pc = pBigBase + 1
  · obtain ⟨rb, tb, hi_eq⟩ := hpc1 hpc1eq
    subst hi_eq
    obtain ⟨hreg, ht2, -⟩ := hbranch rb tb rfl
    have hexec := @Exec.branchTaken h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.branch rb tb) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.branch rb tb)))
      u.wallTimeline rb tb hreg
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun hne => (hne hpc1eq).elim, fun _ => by
        rw [hpcv]
        exact ht2⟩
  cases i with
  | const r n =>
    have hexec := @Exec.const h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.const r n) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.const r n))) u.wallTimeline r n
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | arith o r a b =>
    have hexec := @Exec.arith h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline o r a b
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | jump t => exact (hjump t rfl).elim
  | branch r t =>
    obtain ⟨-, -, hpcb⟩ := hbranch r t rfl
    exact (hpc1eq hpcb).elim
  | alloc k sz lb kd pu ly ex =>
    obtain ⟨L, hnd, hszL, hlenL, hliveL⟩ := hu.support
    have hfit : (2 * L.length + 2) * 512 ≤ 2 ^ 64 := by omega
    obtain ⟨base, hbaseAlign, hbaseDisj, hbaseFreed, hbaseBound, -⟩ :=
      allocBasis_exists (pw := h.pageWords) (L := L) hnd hliveL hszL hfit hu.durRegion
    rcases halloc k sz lb kd pu ly ex rfl with hreg | hreg
    · have hexec := @Exec.allocFail h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
        (h.dur (.alloc k sz lb kd pu ly ex) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.alloc k sz lb kd pu ly ex)))
        u.wallTimeline k sz lb kd pu ly ex (Or.inl hreg)
      obtain ⟨v, hstep, hinv, hpcv⟩ :=
        pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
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
      obtain ⟨v, hstep, hinv, hpcv⟩ :=
        pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | free k =>
    have hexec := @Exec.free h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline k
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | load r k off order ty width =>
    have hexec := @Exec.load h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline r k off order ty width
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | store k off v order ty width auth =>
    have hexec := @Exec.store h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline k off v order ty width auth
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | swap r k off v order ty width =>
    have hexec := @Exec.swap h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline r k off v order ty width
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | fence order =>
    have hexec := @Exec.fence h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline order
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | send qid payload label channel released auth =>
    have hexec := @Exec.send h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline
      qid payload label channel released auth
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | ask qid =>
    have hexec := @Exec.ask h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline qid
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | take m qid =>
    have hexec := @Exec.take h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline m qid
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | grant k dst auth =>
    have hexec := @Exec.grant h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline k dst auth
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | pick k ii =>
    have hexec := @Exec.pick h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline k ii
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | quarantine k =>
    have hexec := @Exec.quarantine h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline k
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | revoke k =>
    have hexec := @Exec.revoke h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline k
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | erase k =>
    have hexec := @Exec.erase h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline k
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | persist k =>
    have hexec := @Exec.persist h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline k
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | protect k =>
    have hexec := @Exec.protect h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline k
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | spawn r dom =>
    have hexec := @Exec.spawn h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline r dom
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | join r => exact (hjoin r rfl).elim
  | stop => exact (hstop rfl).elim
  | switchDomain dom =>
    have hexec := @Exec.switchDomain h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline dom
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | clock r =>
    by_cases hiso : h.isolated (u.ref.dom 0) = true
    · have hprem : (h.isolated (u.ref.dom 0) = true →
          u.ref.elapsed (u.ref.dom 0) = u.ref.elapsed (u.ref.dom 0)) ∧
          (h.isolated (u.ref.dom 0) = false →
            u.ref.elapsed (u.ref.dom 0) = h.wall u.wallTimeline) := by
        refine ⟨fun _ => rfl, fun hh => ?_⟩
        rw [hiso] at hh
        cases hh
      have hexec := @Exec.clock h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline r
        (u.ref.elapsed (u.ref.dom 0)) hprem
      obtain ⟨v, hstep, hinv, hpcv⟩ :=
        pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
    · have hprem : (h.isolated (u.ref.dom 0) = true →
          h.wall u.wallTimeline = u.ref.elapsed (u.ref.dom 0)) ∧
          (h.isolated (u.ref.dom 0) = false →
            h.wall u.wallTimeline = h.wall u.wallTimeline) := by
        refine ⟨fun hh => ?_, fun _ => rfl⟩
        rw [hiso] at hh
        cases hh
      have hexec := @Exec.clock h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline r
        (h.wall u.wallTimeline) hprem
      obtain ⟨v, hstep, hinv, hpcv⟩ :=
        pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | hash r a b =>
    have hexec := @Exec.hash h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline r a b
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | crypto key nonce purpose algo =>
    have hexec := @Exec.crypto h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline key nonce purpose algo
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | wrap key dest =>
    have hexec := @Exec.wrap h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline key dest
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | lock lk rk =>
    obtain h96 := hlock96 lk rk rfl
    exfalso
    omega
  | unlock lk =>
    have hexec := @Exec.unlock h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline lk
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | ctEq r a b =>
    have hexec := @Exec.ctEq h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline r a b
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | mark pp =>
    have hexec := @Exec.mark h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline pp
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | require pp =>
    have hexec := @Exec.require h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline pp
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | assert r =>
    have hexec := @Exec.assert h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline r
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | msgPayload r m =>
    have hexec := @Exec.msgPayload h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline r m
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | share k dst =>
    have hexec := @Exec.share h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline k dst
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | msgPresent r m =>
    have hexec := @Exec.msgPresent h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline r m
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | mac r key data purpose =>
    have hexec := @Exec.mac h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline r key data purpose
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | flushTiming =>
    have hexec := @Exec.flushTiming h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) _ u.wallTimeline
    obtain ⟨v, hstep, hinv, hpcv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | preempt r => exact (hpreempt r rfl).elim
  | allocS k st sz lb kd pu ly ex =>
    obtain ⟨L, hnd, hszL, hlenL, hliveL⟩ := hu.support
    have hfit : (2 * L.length + 2) * 512 ≤ 2 ^ 64 := by omega
    obtain ⟨base, hbaseAlign, hbaseDisj, hbaseFreed, hbaseBound, -⟩ :=
      allocBasis_exists (pw := h.pageWords) (L := L) hnd hliveL hszL hfit hu.durRegion
    rcases hallocS k st sz lb kd pu ly ex rfl with hreg | hreg
    · have hexec := @Exec.allocSFail h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
        (h.dur (.allocS k st sz lb kd pu ly ex) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.allocS k st sz lb kd pu ly ex)))
        u.wallTimeline k st sz lb kd pu ly ex (Or.inl hreg)
      obtain ⟨v, hstep, hinv, hpcv⟩ :=
        pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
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
      obtain ⟨v, hstep, hinv, hpcv⟩ :=
        pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
      exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
        fun _ => hpcv.trans rfl, fun h1c => (hpc1eq h1c).elim⟩
  | allocP k st pg lb pu =>
    obtain ⟨L, hnd, hszL, hlenL, hliveL⟩ := hu.support
    have hfit : (2 * L.length + 2) * 512 ≤ 2 ^ 64 := by omega
    obtain ⟨base, hbaseAlign, hbaseDisj, hbaseFreed, hbaseBound, -⟩ :=
      allocBasis_exists (pw := h.pageWords) (L := L) hnd hliveL hszL hfit hu.durRegion
    rcases hallocP k st pg lb pu rfl with hreg | hreg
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
