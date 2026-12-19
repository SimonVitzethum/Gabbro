module

public import Core.Trusted.Proofs.K3.M1.PBig.BigFree.BranchFree
public import Core.Trusted.Proofs.K3.M1.PBig.BigFree.CrashFree
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Class

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Machine-A classification of `p_big` from a free invariant state: at a program
  counter beyond the entry segment the state satisfies the canonical invariant
  and the canonical classification applies; inside the entry segment (program
  counters `pBigBase` to `pBigBase + 4`) the free branch-segment classification
  applies — the constant writes register `5` before the branch reads it, and the
  size constant at `pBigBase + 4` writes register `0`, so no entry register is
  ever read before it is written. Outside, transient and noise steps keep the
  free invariant exactly as they keep the canonical one.
-/

/-- Step classification at `p_big` from a free invariant state: from a program
    counter beyond the entry segment this is the canonical classification
    transported along `pBigInv_of_invFree`; inside the entry segment it is the
    free branch classification. -/
theorem cstep_pBig_class_free {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u : CSys} (hu : PBigInvFree u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code p_big) (M.decl p_big) h u e v) :
    PBigInvFree v ∧ PBigEvForm u e ∧ (∀ st ∈ CEv.emit e, PBigForm u.ref st) := by
  by_cases hge : pBigBase + 5 ≤ (u.ctl 0).pc
  · obtain ⟨hinv, hev, hemit⟩ := cstep_pBig_class hM hc hf hpw (pBigInv_of_invFree hge hu) hstep
    exact ⟨pBigInvFree_of_inv hinv, hev, hemit⟩
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := pBig_ctx_eq_zero_free hu hstarted
    subst hc0
    rename_i iS rS lS
    obtain ⟨hpc1, -, -⟩ := hu.pcRange
    by_cases h1 : (u.ctl 0).pc ≤ pBigBase + 3
    · obtain ⟨hinv, hform⟩ := act_branchFree
          (w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) iS (touchOf (u.ctl 0) lS iS))
          (rd := iS.readsArrival) hM hu rfl ⟨hpc1, h1⟩ hinstr hexec
      exact ⟨pBigInvFree_same_ref_ctl hinv rfl rfl, Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
    · have hpc4 : (u.ctl 0).pc = pBigBase + 4 := by omega
      obtain ⟨hinv, hform⟩ := act_crypto7Free
          (w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) iS (touchOf (u.ctl 0) lS iS))
          (rd := iS.readsArrival) hM hu rfl hpc4 hinstr hexec
      exact ⟨pBigInvFree_same_ref_ctl hinv rfl rfl, Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩,
        pBig_allowed_emit (Or.inl ⟨_, _, _, _, _, _, rfl, hform⟩)⟩
  | env houtStep =>
    rcases outsideStep_pBig_class hf hu.started hu.devPending houtStep with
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
        hu.keysUsedStrict, hu.keysOnceWeak, hu.keysOnceStrict, hu.ticketLocks, hrecv,
        hu.msgFacts, hu.failCase, hu.shapeLab, hu.devPending⟩,
        hev, pBig_allowed_emit hev⟩
    · have hentry : ∀ c, (Ctl.init (elaborateText p_big) c).pc = pBigBase := by
        intro c
        show (elaborateText p_big).entry c = pBigBase
        rw [← pBig_code_eq hM]
        exact pBig_entry hM c
      have hinv := inv_crashFree hu hentry
      rw [← pBig_code_eq hM] at hinv
      have hev : PBigEvForm u _ := Or.inr (Or.inr (Or.inl rfl))
      exact ⟨hinv, hev, pBig_allowed_emit hev⟩
    · have hev : PBigEvForm u _ := Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))
      exact ⟨⟨hu.started, hu.ended, hu.pcRange, hu.dom, hu.startDom, hu.cells, hu.disjoint,
        hu.support, hu.durRegion, hu.labs, hu.rel, hu.reg0, hu.regVals, hu.capLive1, hu.capDistinct,
        hu.content, hu.marked, hu.askedCount, hu.noncesWeak, hu.noncesStrict, hu.keysUsedWeak,
        hu.keysUsedStrict, hu.keysOnceWeak, hu.keysOnceStrict, hu.ticketLocks, hu.received,
        hu.msgFacts, hu.failCase, hu.shapeLab, hu.devPending⟩, hev, pBig_allowed_emit hev⟩
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := pBig_ctx_eq_zero_free hu hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    exact ⟨⟨hu.started, hu.ended, hu.pcRange, hu.dom, hu.startDom, hu.cells, hu.disjoint,
      hu.support, hu.durRegion, hu.labs, hu.rel, hu.reg0, hu.regVals, hu.capLive1, hu.capDistinct,
      hu.content, hu.marked, hu.askedCount, hu.noncesWeak, hu.noncesStrict, hu.keysUsedWeak,
      hu.keysUsedStrict, hu.keysOnceWeak, hu.keysOnceStrict, hu.ticketLocks, hu.received,
      hu.msgFacts, hu.failCase, hu.shapeLab, hu.devPending⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, _, wS, scS, dsS, rfl⟩)))),
      pBig_allowed_emit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, _, wS, scS, dsS, rfl⟩)))))⟩
  | noise htouches =>
    rename_i cellS wS
    have hev : PBigEvForm u _ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨cellS, wS, rfl⟩))))
    exact ⟨⟨hu.started, hu.ended, hu.pcRange, hu.dom, hu.startDom, hu.cells, hu.disjoint,
      hu.support, hu.durRegion, hu.labs, hu.rel, hu.reg0, hu.regVals, hu.capLive1, hu.capDistinct,
      hu.content, hu.marked, hu.askedCount, hu.noncesWeak, hu.noncesStrict, hu.keysUsedWeak,
      hu.keysUsedStrict, hu.keysOnceWeak, hu.keysOnceStrict, hu.ticketLocks, hu.received,
      hu.msgFacts, hu.failCase, hu.shapeLab, hu.devPending⟩, hev, pBig_allowed_emit hev⟩
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- The escape-free step classification at `p_big` from a free invariant state:
    an invariant step keeps the free invariant with every emitted step in
    extended classified form at that state. -/
def PBigStepClassFree {M : CodeModel} (h : Hw) : Prop :=
  ∀ {s : CSys} {e : Option CEv} {v : CSys}, PBigInvFree s →
    CStep (M.code p_big) (M.decl p_big) h s e v →
    PBigInvFree v ∧ ∀ st ∈ CEv.emit e, PBigFormX h s.ref st

/-- The trivial extra facts at an emitted tick, touch, outside, transient or
    noise step: the extra predicate is `True` on these step kinds and none of
    them uses a handle. -/
theorem pBigExtra_tick {h : Hw} {s : State} {d : Nat} {rd : Bool} :
    PBigExtra h s (.tick 0 d rd) ∧ PBigExtraCap s (.tick 0 d rd) := by
  refine ⟨True.intro, ?_⟩
  intro cap hcap _
  cases hcap

/-- The trivial extra facts at an emitted touch. -/
theorem pBigExtra_touch {h : Hw} {s : State} {cell w : Nat} :
    PBigExtra h s (.touch 0 cell w) ∧ PBigExtraCap s (.touch 0 cell w) := by
  refine ⟨True.intro, ?_⟩
  intro cap hcap _
  cases hcap

/-- The free step classification from the canonical one: beyond the entry
    segment the canonical classification applies verbatim; inside the entry
    segment the emitted steps are a tick and a touch (the constant, branch and
    arithmetic instructions emit no reference step), whose extra facts are
    trivial, and outside, transient and noise steps likewise. -/
theorem pBigStepClassFree_of_canonical {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    (hclass : PBigStepClass (M := M) h) : PBigStepClassFree (M := M) h := by
  intro u e v hu hstep
  obtain ⟨hinvFree, -, hform⟩ := cstep_pBig_class_free hM hc hf hpw hu hstep
  have htriv : ∀ st ∈ CEv.emit e, PBigExtra h u.ref st ∧ PBigExtraCap u.ref st := by
    intro st hst
    by_cases hge : pBigBase + 5 ≤ (u.ctl 0).pc
    · obtain ⟨-, hformX⟩ := hclass (pBigInv_of_invFree hge hu) hstep
      exact ⟨(hformX st hst).2.1, (hformX st hst).2.2⟩
    cases hstep with
    | act hfin hout hstarted hended hinstr hexec =>
      have hc0 := pBig_ctx_eq_zero_free hu hstarted
      subst hc0
      rename_i iS rS lS
      have hb1 : pBigBase ≤ (u.ctl 0).pc := hu.pcRange.1
      have hb2 : (u.ctl 0).pc ≤ pBigBase + 4 := by omega
      have hpcases : (u.ctl 0).pc = pBigBase + 0 ∨ (u.ctl 0).pc = pBigBase + 1 ∨
          (u.ctl 0).pc = pBigBase + 2 ∨ (u.ctl 0).pc = pBigBase + 3 ∨
          (u.ctl 0).pc = pBigBase + 4 := by omega
      rcases hpcases with h | h | h | h | h
      · rw [pBig_code_eq hM] at hinstr hexec
        rw [h] at hinstr
        have hs : pBigS[0]? = some (.const (.num 5) 1) := by
          rw [pBigS_branch (show (0 : Nat) < 4 by omega)]
          rfl
        have hi : (elaborateText p_big).instr (pBigBase + 0) = some (.const 5 1) := by
          have hh := pBig_instr_at hM hs
          simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
          exact hh
        rw [hi] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec <;>
          simp only [CEv.emit, Option.toList_none, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hst
        · rcases hst with rfl | rfl
          · exact pBigExtra_tick
          · exact pBigExtra_touch
      · rw [pBig_code_eq hM] at hinstr hexec
        rw [h] at hinstr
        have hs : pBigS[1]? = some (.branch (.num 5) (pBigBase + 3)) := by
          rw [pBigS_branch (show (1 : Nat) < 4 by omega)]
          simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have hi : (elaborateText p_big).instr (pBigBase + 1) = some (.branch 5 (pBigBase + 3)) := by
          have hh := pBig_instr_at hM hs
          simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
          exact hh
        rw [hi] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec <;>
          simp only [CEv.emit, Option.toList_none, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hst
        · rcases hst with rfl | rfl
          · exact pBigExtra_tick
          · exact pBigExtra_touch
        · rcases hst with rfl | rfl
          · exact pBigExtra_tick
          · exact pBigExtra_touch
      · rw [pBig_code_eq hM] at hinstr hexec
        rw [h] at hinstr
        have hs : pBigS[2]? = some (.arith .div (.num 6) (.num 5) (.num 5)) := by
          rw [pBigS_branch (show (2 : Nat) < 4 by omega)]
          simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have hi : (elaborateText p_big).instr (pBigBase + 2) = some (.arith .div 6 5 5) := by
          have hh := pBig_instr_at hM hs
          simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
          exact hh
        rw [hi] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec <;>
          simp only [CEv.emit, Option.toList_none, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hst
        · rcases hst with rfl | rfl
          · exact pBigExtra_tick
          · exact pBigExtra_touch
      · rw [pBig_code_eq hM] at hinstr hexec
        rw [h] at hinstr
        have hs : pBigS[3]? = some (.arith .add (.num 6) (.num 5) (.num 5)) := by
          rw [pBigS_branch (show (3 : Nat) < 4 by omega)]
          simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have hi : (elaborateText p_big).instr (pBigBase + 3) = some (.arith .add 6 5 5) := by
          have hh := pBig_instr_at hM hs
          simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
          exact hh
        rw [hi] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec <;>
          simp only [CEv.emit, Option.toList_none, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hst
        · rcases hst with rfl | rfl
          · exact pBigExtra_tick
          · exact pBigExtra_touch
      · rw [pBig_code_eq hM] at hinstr hexec
        rw [h] at hinstr
        have hs : pBigS[4]? = some (.const (.num 0) 512) := by
          rw [pBigS_cryptoWrap (show (0 : Nat) < 18 by omega)]
          rfl
        have hi : (elaborateText p_big).instr (pBigBase + 4) = some (.const 0 512) := by
          have hh := pBig_instr_at hM hs
          simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
          exact hh
        rw [hi] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec <;>
          simp only [CEv.emit, Option.toList_none, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hst
        · rcases hst with rfl | rfl
          · exact pBigExtra_tick
          · exact pBigExtra_touch
    | env houtStep =>
      simp only [CEv.emit, List.mem_singleton] at hst
      subst hst
      rcases outsideStep_pBig_class hf hu.started hu.devPending houtStep with
        (⟨c, m, rfl, hc0, -, -⟩ | rfl | ⟨l, rfl⟩)
      · subst hc0
        refine ⟨True.intro, ?_⟩
        intro cap hcap _
        cases hcap
      · refine ⟨True.intro, ?_⟩
        intro cap hcap _
        cases hcap
      · refine ⟨True.intro, ?_⟩
        intro cap hcap _
        cases hcap
    | spec hfin hout hstarted hended hpcEq hwin htrans =>
      simp only [CEv.emit, List.mem_singleton] at hst
      subst hst
      refine ⟨True.intro, ?_⟩
      intro cap hcap _
      cases hcap
    | noise htouches =>
      simp only [CEv.emit, List.mem_singleton] at hst
      subst hst
      refine ⟨True.intro, ?_⟩
      intro cap hcap _
      cases hcap
    | glitch hfin hcpu hout hstarted hended =>
      rw [hc] at hcpu
      cases hcpu
  exact ⟨hinvFree, fun st hst => ⟨hform st hst, (htriv st hst).1, (htriv st hst).2⟩⟩

end Gabbro.Core.Goal.M1
