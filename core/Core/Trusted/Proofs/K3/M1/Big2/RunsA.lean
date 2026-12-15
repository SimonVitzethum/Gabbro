module
public import Core.Trusted.Proofs.K3.M1.Big2.SegC31
public import Core.Trusted.Proofs.K3.M1.Big.SegA5
public import Core.Trusted.Proofs.K3.M1.Big.SegB7
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Machine-A classification of `p_big` (assignment K3-W3, step 2): every step of a
  run from an invariant state keeps the invariant, its event is in the classified
  form of `Form.lean`, and every reference step it emits is in the classified form.
  An act step dispatches by program counter to the segment classifications; an
  outside step is a receive by context `0`, a crash or a write-back, since the
  header declares no outside party and the hardware is fault-free.
-/
/-- A started context of an invariant state is context `0`. -/
theorem pBig_ctx_eq_zero {u : CSys} (hu : PBigInv u) {c : Ctx}
    (hst : u.ref.started c = true) : c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.started c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- The steps an event emits are in form when the event is in classified form. -/
theorem pBig_allowed_emit {u : CSys} {e : Option CEv} (he : PBigEvForm u e) :
    ∀ st ∈ CEv.emit e, PBigForm u.ref st := by
  intro st hst
  rcases he with (⟨r, vis, d, cell, w, rd, rfl, hform⟩ | ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩)
  · cases r with
    | none =>
      simp only [CEv.emit, Option.toList_none, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hst
      rcases hst with rfl | rfl
      · exact Or.inl ⟨0, d, rd, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨0, cell, w, rfl, rfl⟩)
    | some st0 =>
      simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append, List.append_assoc,
        List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl
      · exact hform _ rfl
      · exact Or.inl ⟨0, d, rd, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨0, cell, w, rfl, rfl⟩)
  · simp only [CEv.emit, List.mem_singleton] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))))
  · simp only [CEv.emit, List.mem_singleton] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · simp only [CEv.emit, List.mem_singleton] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))
  · simp only [CEv.emit, List.mem_singleton] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inl ⟨0, pc, n, cell, w, sc, ds, rfl, rfl⟩))
  · simp only [CEv.emit, List.mem_singleton] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))

/-- An outside step at `p_big` is a receive of context `0` with label `0`, a crash
    or a write-back: the header declares no outside party, and fault-free hardware
    never faults. -/
theorem outsideStep_pBig_class {h : Hw} (hf : h.faults = false)
    {s : State} (hstarted : ∀ c, s.started c = decide (c = 0)) {r : Step}
    (hOut : OutsideStep (Decl.ofText p_big) h h.confined h.faults h.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
    (∃ l, r = .writeBack l) := by
  have hout : ∀ c, (Decl.ofText p_big).outside c = false := pBig_declAt.1
  cases r <;> simp only [OutsideStep, hout, Bool.false_eq_true, false_and] at hOut
  · refine Or.inl ⟨_, _, rfl, ?_, ?_, hOut.2.2⟩
    · have hst := hOut.1
      rw [hstarted] at hst
      simp only [decide_eq_true_eq] at hst
      exact hst
    · have hl := hOut.2.1
      rw [pBig_declAt.2.1] at hl
      exact hl
  · exact Or.inr (Or.inl rfl)
  · rw [hf] at hOut
    cases hOut.1
  · exact Or.inr (Or.inr ⟨_, rfl⟩)

/-- Step classification at `p_big`: from an invariant state, a step under
    fault-free hardware keeps the invariant, its event is in classified form, and
    every reference step it emits is in classified form. -/
theorem cstep_pBig_class {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hc : h.cpuFaults = false) (hf : h.faults = false)
    {u : CSys} (hu : PBigInv u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code p_big) (M.decl p_big) h u e v) :
    PBigInv v ∧ PBigEvForm u e ∧ (∀ st ∈ CEv.emit e, PBigForm u.ref st) := by
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := pBig_ctx_eq_zero hu hstarted
    subst hc0
    rename_i iS rS lS
    obtain ⟨hpc3, hpc112, -⟩ := hu.pcRange
    by_cases h1 : (u.ctl 0).pc ≤ 6
    · obtain ⟨hinv, hform⟩ := act_branch hM hu rfl ⟨hpc3, h1⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h2 : (u.ctl 0).pc ≤ 15
    · obtain ⟨hinv, hform⟩ := act_cryptoWrap hM hu rfl ⟨by omega, h2⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h3 : (u.ctl 0).pc ≤ 18
    · obtain ⟨hinv, hform⟩ := act_allocFree1 hM hu rfl ⟨by omega, h3⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h4 : (u.ctl 0).pc ≤ 20
    · obtain ⟨hinv, hform⟩ := act_allocFailSeg hM hu rfl ⟨by omega, h4⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h5 : (u.ctl 0).pc ≤ 27
    · obtain ⟨hinv, hform⟩ := act_access hM hu rfl ⟨by omega, h5⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h6 : (u.ctl 0).pc ≤ 34
    · obtain ⟨hinv, hform⟩ := act_swap hM hu rfl ⟨by omega, h6⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h7 : (u.ctl 0).pc ≤ 37
    · obtain ⟨hinv, hform⟩ := act_allocFree2 hM hu rfl ⟨by omega, h7⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h8 : (u.ctl 0).pc ≤ 43
    · obtain ⟨hinv, hform⟩ := act_quarantine hM hu rfl ⟨by omega, h8⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h9 : (u.ctl 0).pc ≤ 50
    · obtain ⟨hinv, hform⟩ := act_erase hM hu rfl ⟨by omega, h9⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h10 : (u.ctl 0).pc ≤ 57
    · obtain ⟨hinv, hform⟩ := act_persist hM hu rfl ⟨by omega, h10⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h11 : (u.ctl 0).pc ≤ 63
    · obtain ⟨hinv, hform⟩ := act_protect hM hu rfl ⟨by omega, h11⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h12 : (u.ctl 0).pc ≤ 69
    · obtain ⟨hinv, hform⟩ := act_revoke hM hu rfl ⟨by omega, h12⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h13 : (u.ctl 0).pc ≤ 73
    · obtain ⟨hinv, hform⟩ := act_grant hM hu rfl ⟨by omega, h13⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h14 : (u.ctl 0).pc ≤ 78
    · obtain ⟨hinv, hform⟩ := act_share hM hu rfl ⟨by omega, h14⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h15 : (u.ctl 0).pc ≤ 88
    · obtain ⟨hinv, hform⟩ := act_ctEq hM hu rfl ⟨by omega, h15⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h16 : (u.ctl 0).pc ≤ 89
    · have hpc89 : (u.ctl 0).pc = 89 := by omega
      have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some _ := hinstr
      obtain ⟨hinv, hform⟩ := act_released89 hM hu rfl hpc89 hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h17 : (u.ctl 0).pc ≤ 92
    · have h1 : 90 ≤ (u.ctl 0).pc := by omega
      have h2 : (u.ctl 0).pc ≤ 92 := h17
      interval_cases hpcE : (u.ctl 0).pc
      · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some iS := by
          rw [hpcE]; exact hinstr
        obtain ⟨hinv, hform⟩ := act_hash90 hM hu rfl hpcE hinstr' hexec
        exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
          hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
          hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount,
          hinv.noncesWeak, hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict,
          hinv.keysOnceWeak, hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
          Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
          pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
      · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some iS := by
          rw [hpcE]; exact hinstr
        obtain ⟨hinv, hform⟩ := act_hash91 hM hu rfl hpcE hinstr' hexec
        exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
          hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
          hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount,
          hinv.noncesWeak, hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict,
          hinv.keysOnceWeak, hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
          Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
          pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
      · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some iS := by
          rw [hpcE]; exact hinstr
        obtain ⟨hinv, hform⟩ := act_hash92 hM hu rfl hpcE hinstr' hexec
        exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
          hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
          hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount,
          hinv.noncesWeak, hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict,
          hinv.keysOnceWeak, hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
          Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
          pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h18 : (u.ctl 0).pc ≤ 97
    · obtain ⟨hinv, hform⟩ := act_mac hM hu rfl ⟨by omega, h18⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h19 : (u.ctl 0).pc ≤ 98
    · have hpc98 : (u.ctl 0).pc = 98 := by omega
      obtain ⟨hinv, hform⟩ := act_fence98 hM hu rfl hpc98 hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h20 : (u.ctl 0).pc ≤ 101
    · obtain ⟨hinv, hform⟩ := act_lock hM hu rfl ⟨by omega, h20⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h21 : (u.ctl 0).pc ≤ 103
    · obtain ⟨hinv, hform⟩ := act_mark hM hu rfl ⟨by omega, h21⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h22 : (u.ctl 0).pc ≤ 105
    · obtain ⟨hinv, hform⟩ := act_assert hM hu rfl ⟨by omega, h22⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h23 : (u.ctl 0).pc ≤ 107
    · obtain ⟨hinv, hform⟩ := act_switch hM hu rfl ⟨by omega, h23⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h24 : (u.ctl 0).pc ≤ 109
    · obtain ⟨hinv, hform⟩ := act_ask hM hu rfl ⟨by omega, h24⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    by_cases h25 : (u.ctl 0).pc ≤ 111
    · obtain ⟨hinv, hform⟩ := act_msgSend hM hu rfl ⟨by omega, h25⟩ hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    · have hpc112 : (u.ctl 0).pc = 112 := by omega
      obtain ⟨hinv, hform⟩ := act_stop112
        (w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) iS (touchOf (u.ctl 0) lS iS))
        (rd := iS.readsArrival) hM hu rfl hpc112 hinstr hexec
      exact ⟨⟨hinv.started, hinv.ended, hinv.pcRange, hinv.dom, hinv.startDom, hinv.cells,
        hinv.disjoint, hinv.support, hinv.durRegion, hinv.labs, hinv.rel, hinv.reg0, hinv.regVals,
        hinv.capLive1, hinv.capDistinct, hinv.content, hinv.marked, hinv.askedCount, hinv.noncesWeak,
        hinv.noncesStrict, hinv.keysUsedWeak, hinv.keysUsedStrict, hinv.keysOnceWeak,
        hinv.keysOnceStrict, hinv.ticketLocks, hinv.received, hinv.msgFacts⟩,
        Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
  | env hfin houtStep =>
    rcases outsideStep_pBig_class hf hu.started houtStep with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      have hrecv : ∀ p ∈ (Step.apply u.ref (.recv 0 m)).received,
          p.1 = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64 := by
        intro p hpmem
        have hp' : p ∈ u.ref.received ++ [(0, m)] := hpmem
        rcases List.mem_append.mp hp' with hp' | hp'
        · exact hu.received p hp'
        · simp only [List.mem_singleton] at hp'
          subst hp'
          exact ⟨rfl, hl, hp⟩
      have hev : PBigEvForm u _ := Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)
      exact ⟨⟨hu.started, hu.ended, hu.pcRange, hu.dom, hu.startDom, hu.cells, hu.disjoint,
        hu.support, hu.durRegion, hu.labs, hu.rel, hu.reg0, hu.regVals, hu.capLive1, hu.capDistinct,
        hu.content, hu.marked, hu.askedCount, hu.noncesWeak, hu.noncesStrict, hu.keysUsedWeak,
        hu.keysUsedStrict, hu.keysOnceWeak, hu.keysOnceStrict, hu.ticketLocks, hrecv, hu.msgFacts⟩,
        hev, pBig_allowed_emit hev⟩
    · have hentry : ∀ c, (Ctl.init (elaborateText p_big) c).pc = 3 := by
        intro c
        show (elaborateText p_big).entry c = 3
        rw [← pBig_code_eq hM]
        exact pBig_entry hM c
      have hinv := inv_crash hu hentry
      rw [← pBig_code_eq hM] at hinv
      have hev : PBigEvForm u _ := Or.inr (Or.inr (Or.inl rfl))
      exact ⟨hinv, hev, pBig_allowed_emit hev⟩
    · have hev : PBigEvForm u _ := Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))
      exact ⟨⟨hu.started, hu.ended, hu.pcRange, hu.dom, hu.startDom, hu.cells, hu.disjoint,
        hu.support, hu.durRegion, hu.labs, hu.rel, hu.reg0, hu.regVals, hu.capLive1, hu.capDistinct,
        hu.content, hu.marked, hu.askedCount, hu.noncesWeak, hu.noncesStrict, hu.keysUsedWeak,
        hu.keysUsedStrict, hu.keysOnceWeak, hu.keysOnceStrict, hu.ticketLocks, hu.received,
        hu.msgFacts⟩, hev, pBig_allowed_emit hev⟩
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := pBig_ctx_eq_zero hu hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    exact ⟨⟨hu.started, hu.ended, hu.pcRange, hu.dom, hu.startDom, hu.cells, hu.disjoint,
      hu.support, hu.durRegion, hu.labs, hu.rel, hu.reg0, hu.regVals, hu.capLive1, hu.capDistinct,
      hu.content, hu.marked, hu.askedCount, hu.noncesWeak, hu.noncesStrict, hu.keysUsedWeak,
      hu.keysUsedStrict, hu.keysOnceWeak, hu.keysOnceStrict, hu.ticketLocks, hu.received,
      hu.msgFacts⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, _, wS, scS, dsS, rfl⟩)))),
      pBig_allowed_emit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, _, wS, scS, dsS, rfl⟩)))))⟩
  | noise hfin htouches =>
    rename_i cellS wS
    have hev : PBigEvForm u _ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨cellS, wS, rfl⟩))))
    exact ⟨⟨hu.started, hu.ended, hu.pcRange, hu.dom, hu.startDom, hu.cells, hu.disjoint,
      hu.support, hu.durRegion, hu.labs, hu.rel, hu.reg0, hu.regVals, hu.capLive1, hu.capDistinct,
      hu.content, hu.marked, hu.askedCount, hu.noncesWeak, hu.noncesStrict, hu.keysUsedWeak,
      hu.keysUsedStrict, hu.keysOnceWeak, hu.keysOnceStrict, hu.ticketLocks, hu.received,
      hu.msgFacts⟩, hev, pBig_allowed_emit hev⟩
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Reachable-state classification at `p_big`: by induction on the run, the end
    state keeps the invariant and every event of the run is in classified form at
    the state that emitted it, with every emitted step in classified form there. -/
theorem pBig_a_class {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hc : h.cpuFaults = false) (hf : h.faults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, PBigInv s →
    ReachesBy (CStep (M.code p_big) (M.decl p_big) h) s es u →
    PBigInv u ∧ (∀ e ∈ es, ∃ s, PBigEvForm s e ∧
      (∀ st ∈ CEv.emit e, PBigForm s.ref st)) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_⟩
    intro e he
    cases he
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_pBig_class hM hc hf hs hstep
    obtain ⟨ihinv, ihevs⟩ := ih hinv
    refine ⟨ihinv, ?_⟩
    intro e' he'
    simp only [List.mem_cons] at he'
    rcases he' with rfl | he'
    · exact ⟨_, hev, hemit⟩
    · exact ihevs e' he'

end Gabbro.Core.Goal.M1
