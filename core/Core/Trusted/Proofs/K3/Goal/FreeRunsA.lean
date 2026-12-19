module

public import Core.Trusted.Proofs.K3.GuaranteesA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-A classification at `p0` from a free start: every catalogue-conformant start at `p0`'s
  declared domains and durable region (here `none`, so the reference state is the empty start),
  with entry registers and handles holding any word or handle a loader may leave, at the top
  label. The write at the entry then fixes register `0` to `0` at label `0` before the send
  reads it, so the send is public and every guarantee of A still holds.
-/

/-- The invariant of the states reachable at `p0` from a free admissible start: the reference
    invariant of `P0RefInv`, context `0` at the send or the jump, every other context at its
    entry, and canonical label bookkeeping in every control; number and handle registers are
    free, as a loader may leave them. -/
def P0InvFree (u : CSys) : Prop :=
  P0RefInv u.ref ∧ ((u.ctl 0).pc = 3 ∨ (u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5) ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = 3) ∧
    (∀ c r, ((u.ctl c).lab r = 0 ∨ (u.ctl c).lab r = 1 <<< 64) ∧ (u.ctl c).rel r = false ∧
      (u.ctl c).msg r = none ∧
      ((u.ctl c).capLab r = 0 ∨ (u.ctl c).capLab r = 1 <<< 64) ∧ (u.ctl c).msgLab r = 0 ∧
      (u.ctl c).taken r = 0 ∧ (u.ctl c).ctl = []) ∧
    ((u.ctl 0).pc ≠ 3 → (u.ctl 0).lab 0 = 0 ∧ (u.ctl 0).reg 0 = 0)

/-- A reference step of a run at `p0` from a free start: the send of context `0` with any
    question and payload at label `0`, its tick or touch, a receive, a crash, a write-back, a
    transient run, or noise. -/
def AllowedStepFree (r : Step) : Prop :=
  (∃ m, r = .send 0 m 0 false none ∧ m.label = 0) ∨ (∃ d _rd, r = .tick 0 d _rd) ∨
  (∃ cell w, r = .touch 0 cell w) ∨
  (∃ m, r = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
  (∃ l, r = .writeBack l) ∨ (∃ pc n cell w sc ds, r = .spec 0 pc n cell w sc ds) ∨
  ∃ cell w, r = .noise cell w

/-- An event of a step at `p0` from a free start. -/
def P0EvFormFree (u : CSys) (e : Option CEv) : Prop :=
  (∃ d cell w m, e = some (.act 0 (some (.send 0 m 0 false none)) true d cell w false) ∧
    m.label = 0 ∧ (u.ctl 0).pc = 4) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧ (u.ctl 0).pc = 3) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧ (u.ctl 0).pc = 5) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds) ∧
    (pc = 3 ∨ pc = 4 ∨ pc = 5)) ∨
  ∃ cell w, e = some (.noise cell w)

/-- The context of a step from a free-start invariant state which has started is `0`. -/
theorem p0_ctx_eq_zero_free {u : CSys} (hu : P0InvFree u) {c : Ctx} (hst : u.ref.started c = true) :
    c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.1.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- The steps a classified free-start event emits are allowed steps. -/
theorem allowed_emit_free {u : CSys} {e : Option CEv} (he : @P0EvFormFree u e) :
    ∀ st ∈ CEv.emit e, AllowedStepFree st := by
  intro st hst
  rcases he with (⟨d, cell, w, m, rfl, hmlab, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl ⟨m, rfl, hmlab⟩
    · exact Or.inr (Or.inl ⟨d, false, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inl ⟨d, false, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inl ⟨d, false, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl⟩))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cell, w, rfl⟩))))))

/-- Step classification at `p0` from a free start. -/
theorem cstep_p0_class_free {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0InvFree u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M0.code p0) (M0.decl p0) h u e v) :
    P0InvFree v ∧ @P0EvFormFree u e ∧ (∀ st ∈ CEv.emit e, AllowedStepFree st) := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hlabreg⟩ := hu
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := p0_ctx_eq_zero_free ⟨href, hpcInv, hpcOther, hctlInv, hlabreg⟩ hstarted
    subst hc0
    have hctl0 : (u.ctl 0).ctl = [] := (hctlInv 0 0).2.2.2.2.2.2
    have haj := ctl_atJoin_fields hctl0 (M0.code p0)
    have hctlLabA : ((u.ctl 0).atJoin (M0.code p0)).ctlLab = 0 := by
      simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
    obtain (⟨hpc0, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc2, rfl⟩) := p0_code_instr_cases _ _ hinstr
    · cases hexec
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact p0RefInv_tick href _ _ false
      · refine Or.inr (Or.inl ?_)
        simp only [upd, ↓reduceIte]
        show ((u.ctl 0).atJoin (M0.code p0)).pc + 1 = 4
        rw [haj.1, hpc0]
      · intro c hcne
        simp only [upd, hcne, ↓reduceIte]
        exact hpcOther c hcne
      · intro c r
        by_cases hc0' : c = 0
        · subst hc0'
          simp only [upd, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show (upd ((u.ctl 0).atJoin (M0.code p0)).lab 0
                (((u.ctl 0).atJoin (M0.code p0)).ctlLab) r = 0 ∨
              upd ((u.ctl 0).atJoin (M0.code p0)).lab 0
                (((u.ctl 0).atJoin (M0.code p0)).ctlLab) r = 1 <<< 64)
            by_cases hr : r = 0
            · subst hr
              refine Or.inl ?_
              show upd ((u.ctl 0).atJoin (M0.code p0)).lab 0
                  (((u.ctl 0).atJoin (M0.code p0)).ctlLab) 0 = 0
              rw [updAtSelf, hctlLabA]
            · rw [updAtOther _ _ hr, haj.2.2.1 r]
              exact (hctlInv 0 r).1
          · show (upd ((u.ctl 0).atJoin (M0.code p0)).rel 0 false r) = false
            by_cases hr : r = 0
            · subst hr
              show upd ((u.ctl 0).atJoin (M0.code p0)).rel 0 false 0 = false
              rw [updAtSelf]
            · show upd ((u.ctl 0).atJoin (M0.code p0)).rel 0 false r = false
              rw [updAtOther _ _ hr, haj.2.2.2.1 r]
              exact (hctlInv 0 r).2.1
          · show ((u.ctl 0).atJoin (M0.code p0)).msg r = none
            rw [haj.2.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.1
          · show (u.ctl 0).capLab r = 0 ∨ (u.ctl 0).capLab r = 1 <<< 64
            exact (hctlInv 0 r).2.2.2.1
          · show (u.ctl 0).msgLab r = 0
            exact (hctlInv 0 r).2.2.2.2.1
          · show (u.ctl 0).taken r = 0
            exact (hctlInv 0 r).2.2.2.2.2.1
          · show ((u.ctl 0).atJoin (M0.code p0)).ctl = []
            exact haj.2.2.2.2.2.2
        · simp only [upd, hc0', ↓reduceIte]
          exact hctlInv c r
      · intro _
        refine ⟨?_, ?_⟩
        · show upd ((u.ctl 0).atJoin (M0.code p0)).lab 0
              (((u.ctl 0).atJoin (M0.code p0)).ctlLab) 0 = 0
          rw [updAtSelf, hctlLabA]
        · show upd ((u.ctl 0).atJoin (M0.code p0)).reg 0 (0 % 2 ^ 64) 0 = 0
          rw [updAtSelf]
      · refine Or.inr (Or.inl ⟨h.dur (.const 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.const 0 0)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 0)
            (touchOf (u.ctl 0) ((((u.ctl 0).atJoin (M0.code p0)).set 0 0
              (((u.ctl 0).atJoin (M0.code p0)).ctlLab)).next) (.const 0 0)), ?_, hpc0⟩)
        simp only [visibleTo, Instr.readsArrival]
      · refine allowed_emit_free (u := u) ?_
        refine Or.inr (Or.inl ⟨h.dur (.const 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.const 0 0)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 0)
            (touchOf (u.ctl 0) ((((u.ctl 0).atJoin (M0.code p0)).set 0 0
              (((u.ctl 0).atJoin (M0.code p0)).ctlLab)).next) (.const 0 0)), ?_, hpc0⟩)
        simp only [visibleTo, Instr.readsArrival]
    · have hlabreg4 := hlabreg (by rw [hpc1]; omega)
      have hlabA : ((u.ctl 0).atJoin (M0.code p0)).lab 0 = 0 :=
        (haj.2.2.1 0).trans hlabreg4.1
      have hregA : ((u.ctl 0).atJoin (M0.code p0)).reg 0 = 0 :=
        (haj.2.1 0).trans hlabreg4.2
      cases hexec
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact p0RefInv_tick href _ _ false
      · refine Or.inr (Or.inr ?_)
        simp only [upd, ↓reduceIte]
        show ((u.ctl 0).atJoin (M0.code p0)).pc + 1 = 5
        rw [haj.1, hpc1]
      · intro c hcne
        simp only [upd, hcne, ↓reduceIte]
        exact hpcOther c hcne
      · intro c r
        by_cases hc0' : c = 0
        · subst hc0'
          simp only [upd, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show ((u.ctl 0).atJoin (M0.code p0)).lab r = 0 ∨
                ((u.ctl 0).atJoin (M0.code p0)).lab r = 1 <<< 64
            rw [haj.2.2.1 r]
            exact (hctlInv 0 r).1
          · show ((u.ctl 0).atJoin (M0.code p0)).rel r = false
            rw [haj.2.2.2.1 r]
            exact (hctlInv 0 r).2.1
          · show ((u.ctl 0).atJoin (M0.code p0)).msg r = none
            rw [haj.2.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.1
          · show (u.ctl 0).capLab r = 0 ∨ (u.ctl 0).capLab r = 1 <<< 64
            exact (hctlInv 0 r).2.2.2.1
          · show (u.ctl 0).msgLab r = 0
            exact (hctlInv 0 r).2.2.2.2.1
          · show (u.ctl 0).taken r = 0
            exact (hctlInv 0 r).2.2.2.2.2.1
          · show ((u.ctl 0).atJoin (M0.code p0)).ctl = []
            exact haj.2.2.2.2.2.2
        · simp only [upd, hc0', ↓reduceIte]
          exact hctlInv c r
      · intro _
        exact ⟨hlabA, hregA⟩
      · refine Or.inl ⟨h.dur (.send 0 0 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M0.code p0)).next)
              (.send 0 0 0 0 false none)), ⟨(u.ctl 0).reg 0, 0, (u.ctl 0).reg 0⟩, ?_, rfl, hpc1⟩
        simp only [haj.2.1, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, joinLabel_zero_zero,
          authMsg, visibleTo, Bool.false_eq_true, ite_false, Instr.readsArrival]
      · refine allowed_emit_free (u := u) ?_
        refine Or.inl ⟨h.dur (.send 0 0 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M0.code p0)).next)
              (.send 0 0 0 0 false none)), ⟨(u.ctl 0).reg 0, 0, (u.ctl 0).reg 0⟩, ?_, rfl, hpc1⟩
        simp only [haj.2.1, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, joinLabel_zero_zero,
          authMsg, visibleTo, Bool.false_eq_true, ite_false, Instr.readsArrival]
    · cases hexec
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact p0RefInv_tick href _ _ false
      · refine Or.inl ?_
        simp only [upd, ↓reduceIte]
      · intro c hcne
        simp only [upd, hcne, ↓reduceIte]
        exact hpcOther c hcne
      · intro c r
        by_cases hc0' : c = 0
        · subst hc0'
          simp only [upd, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show ((u.ctl 0).atJoin (M0.code p0)).lab r = 0 ∨
                ((u.ctl 0).atJoin (M0.code p0)).lab r = 1 <<< 64
            rw [haj.2.2.1 r]
            exact (hctlInv 0 r).1
          · show ((u.ctl 0).atJoin (M0.code p0)).rel r = false
            rw [haj.2.2.2.1 r]
            exact (hctlInv 0 r).2.1
          · show ((u.ctl 0).atJoin (M0.code p0)).msg r = none
            rw [haj.2.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.1
          · show (u.ctl 0).capLab r = 0 ∨ (u.ctl 0).capLab r = 1 <<< 64
            exact (hctlInv 0 r).2.2.2.1
          · show (u.ctl 0).msgLab r = 0
            exact (hctlInv 0 r).2.2.2.2.1
          · show (u.ctl 0).taken r = 0
            exact (hctlInv 0 r).2.2.2.2.2.1
          · show ((u.ctl 0).atJoin (M0.code p0)).ctl = []
            exact haj.2.2.2.2.2.2
        · simp only [upd, hc0', ↓reduceIte]
          exact hctlInv c r
      · intro hne
        exact absurd (show ((upd u.ctl 0 ({ ((u.ctl 0).atJoin (M0.code p0)) with pc := 3 }) 0).pc) = 3 from rfl) hne
      · refine Or.inr (Or.inr (Or.inl ⟨h.dur (.jump 3) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.jump 3)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump 3)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M0.code p0)) with pc := 3 }) (.jump 3)),
          ?_, hpc2⟩))
        simp only [visibleTo, Instr.readsArrival]
      · refine allowed_emit_free (u := u) ?_
        refine Or.inr (Or.inr (Or.inl ⟨h.dur (.jump 3) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.jump 3)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump 3)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M0.code p0)) with pc := 3 }) (.jump 3)),
          ?_, hpc2⟩))
        simp only [visibleTo, Instr.readsArrival]
  | env houtStep =>
    rcases outsideStep_p0_class hf href houtStep with (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      refine ⟨⟨p0RefInv_recv href hl hp, hpcInv, hpcOther, hctlInv, hlabreg⟩, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
      · refine allowed_emit_free (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
    · refine ⟨⟨p0RefInv_crash href, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · refine Or.inl ?_
        show (Ctl.init (M0.code p0) 0).pc = 3
        simp only [Ctl.init, p0_code_entry]
      · intro c _
        show (Ctl.init (M0.code p0) c).pc = 3
        simp only [Ctl.init, p0_code_entry]
      · intro c r
        refine ⟨Or.inl rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl⟩
      · exact fun hne => (hne (p0_code_entry 0)).elim
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · refine allowed_emit_free (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · refine ⟨⟨p0RefInv_writeBack href l, hpcInv, hpcOther, hctlInv, hlabreg⟩, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
      · refine allowed_emit_free (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := p0_ctx_eq_zero_free ⟨href, hpcInv, hpcOther, hctlInv, hlabreg⟩ hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨⟨?_, hpcInv, hpcOther, hctlInv, hlabreg⟩, ?_, ?_⟩
    · exact p0RefInv_spec href 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0),
        wS, scS, dsS, rfl, hpcEq.symm ▸ hpcInv⟩))))))
    · refine allowed_emit_free (u := u) ?_
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0),
        wS, scS, dsS, rfl, hpcEq.symm ▸ hpcInv⟩))))))
  | noise htouches =>
    refine ⟨⟨href, hpcInv, hpcOther, hctlInv, hlabreg⟩, ?_, ?_⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))))))
    · refine allowed_emit_free (u := u) ?_
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))))))
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Reachable-state classification at `p0` from a free start (`a_class_free`). -/
theorem a_class_free {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, P0InvFree s →
    ReachesBy (CStep (M0.code p0) (M0.decl p0) h) s es u →
    P0InvFree u ∧ (∀ e ∈ es, ∃ s, @P0EvFormFree s e) ∧
      (∀ st ∈ emitted CEv.emit es, AllowedStepFree st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_p0_class_free hf hc hs hstep
    obtain ⟨ihinv, ihevs, ihsteps⟩ := ih hinv
    refine ⟨ihinv, ?_, ?_⟩
    · intro e' he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact ⟨_, hev⟩
      · exact ihevs e' he'
    · intro st hst
      simp only [emitted, List.flatMap_cons, List.mem_append] at hst
      rcases hst with hst | hst
      · exact hemit st hst
      · exact ihsteps st hst

/-- A free admissible start at `p0` keeps the free-start invariant. -/
theorem p0InvFree_init {s : State} {ctl : Ctx → Ctl} (hs : AdmissibleStart s)
    (hdom : s.dom = M0.initDom p0) (hdur : s.durRegion = durableOfText p0)
    (hctl : AdmissibleCtl (M0.code p0) ctl) :
    P0InvFree ⟨s, ctl, fun _ => 0, []⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hdomains, hdurable⟩ := p0_declAt
  have hdurNone : s.durRegion = none := hdur.trans hdurable
  obtain ⟨hcells, hword, _, hended, _, _, _, _, _, _, hasked, _, hdurableS, hdirty, hreceived,
    hprompted, haskedBy, _, _, _, hstarted, _, _, _, hstartDom, _, _, _, _, _, _, _, _, _, _,
    _, _, hdevPending⟩ := hs
  have hinDur : ∀ l, s.inDurable l = false := fun l => by
    simp only [State.inDurable, hdurNone]
  refine ⟨⟨fun c => congrFun hstarted c, fun c => congrFun hended c, fun c => ?_, fun c => ?_,
    fun l => congrFun hcells l, fun l => ?_, fun l => ?_, hdurNone, hasked, haskedBy, hprompted,
    hdirty, (fun p hp => by rw [hreceived] at hp; cases hp), hdevPending⟩, ?_, ?_, ?_, ?_⟩
  · exact (congrFun hdom c).trans (hdomains c)
  · exact (congrFun hstartDom c).trans ((congrFun hdom c).trans (hdomains c))
  · rw [congrFun hword l]
    exact if_neg (fun h => Bool.false_ne_true (hinDur l ▸ h))
  · rw [congrFun hdurableS l]
    exact if_neg (fun h => Bool.false_ne_true (hinDur l ▸ h))
  · exact Or.inl ((hctl 0).1.trans (p0_code_entry 0))
  · intro c _
    exact (hctl c).1.trans (p0_code_entry c)
  · intro c r
    exact ⟨Or.inr ((hctl c).2.1 r |>.1), (hctl c).2.1 r |>.2.2.2.1, (hctl c).2.1 r |>.2.2.2.2.1,
      Or.inr ((hctl c).2.1 r |>.2.1), (hctl c).2.1 r |>.2.2.1, (hctl c).2.1 r |>.2.2.2.2.2.1,
      (hctl c).2.2⟩
  · exact fun hne => (hne ((hctl 0).1.trans (p0_code_entry 0))).elim

/-- An allowed free-start step is no access. -/
theorem allowedFree_ne_access {r : Step} (hr : AllowedStepFree r) {c : Ctx} {cap : Cap} {ev : Event}
    {a : Option Msg} {d : Nat} : r ≠ .access c cap ev a d := by
  rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no wrap. -/
theorem allowedFree_ne_wrap {r : Step} (hr : AllowedStepFree r) {c : Ctx} {key : Cap} {dest : Loc} :
    r ≠ .wrap c key dest := by
  rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no constant-time comparison. -/
theorem allowedFree_ne_ctEq {r : Step} (hr : AllowedStepFree r) {c : Ctx} {a b : Cap} {d : Nat} :
    r ≠ .ctEq c a b d := by
  rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no cryptographic step. -/
theorem allowedFree_ne_crypto {r : Step} (hr : AllowedStepFree r) {c : Ctx} {key : Cap} {n : Option Loc}
    {p : Nat} {al : Option Msg} {d : Nat} : r ≠ .crypto c key n p al d := by
  rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no erasure. -/
theorem allowedFree_ne_erase {r : Step} (hr : AllowedStepFree r) {c : Ctx} {via : Cap} :
    r ≠ .erase c via := by
  rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no lock acquisition. -/
theorem allowedFree_ne_lockAcquire {r : Step} (hr : AllowedStepFree r) {c : Ctx} {l : Nat} {rk : Nat} :
    r ≠ .lockAcquire c l rk := by
  rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step ends no context. -/
theorem allowedFree_ne_endCtx {r : Step} (hr : AllowedStepFree r) {c : Ctx} : r ≠ .endCtx c := by
  rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step switches no domain. -/
theorem allowedFree_ne_switchDomain {r : Step} (hr : AllowedStepFree r) {c : Ctx} {d : Domain} :
    r ≠ .switchDomain c d := by
  rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step requires no point. -/
theorem allowedFree_ne_require {r : Step} (hr : AllowedStepFree r) {c : Ctx} {p : Nat} :
    r ≠ .require c p := by
  rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step uses no handle. -/
theorem allowedFree_capUsed_none {r : Step} (hr : AllowedStepFree r) : r.capUsed = none := by
  rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl

/-- An allowed free-start step writes no word by wrapping. -/
theorem allowedFree_not_writesMem {r : Step} (hr : AllowedStepFree r) {l : Loc} :
    ¬ r.WritesMem l := by
  rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> exact h

/-- No step of an allowed free-start run uses a handle. -/
theorem allowedFree_bind_capUsed_false {run : Run} (hallowed : ∀ r ∈ run, AllowedStepFree r) {i : Nat}
    {u : Cap} (h : (run[i]?).bind Step.capUsed = some u) : False := by
  cases hri : run[i]? with
  | none =>
    rw [hri] at h
    cases h
  | some r =>
    rw [hri] at h
    simp only [Option.bind_some] at h
    have hm := hallowed r (List.mem_of_getElem? hri)
    rw [allowedFree_capUsed_none hm] at h
    cases h


end Gabbro.Core.Goal
