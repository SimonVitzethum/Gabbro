module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.Secure
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.StepsA
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Continuation over machine A at `p_preempt` (assignment K3-W6): from every reached state,
  context `0` reaches a synchronising step within at most one extension step (a `const`
  before its sends, the spawn, the preempt and its stop immediately), and context `2` reaches
  its send within at most one jump. On fair infinite runs both contexts advance or end after
  the last fault, glitch and crash (the progress proof in `Progresses`).
-/

/-- An acting step from an invariant state at `p_preempt` is a const of context `0`, a send,
    the spawn, the preempt or the stop of context `0`, or the send or jump of context `2`. -/
theorem pm_act_form {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PmInv u) {e : Option CEv} {v : CSys}
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u e v)
    {c : Ctx} {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (he : e = some (.act c r vv d cell w rd)) :
    (c = 0 ∧ ((((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 8) ∧ r = none ∧ vv = false) ∨
      (((u.ctl 0).pc = 5) ∧ r = some (.send 0 ⟨2, 0, 2⟩ 0 false none) ∧ vv = true) ∨
      (((u.ctl 0).pc = 9) ∧ r = some (.send 0 ⟨0, 0, 0⟩ 0 false none) ∧ vv = true) ∨
      ((u.ctl 0).pc = 6 ∧ r = some (.spawn 0 2 0) ∧ vv = true) ∨
      ((u.ctl 0).pc = 7 ∧ (∃ shp, r = some (.preempt 0 2 shp)) ∧ vv = true) ∨
      ((u.ctl 0).pc = 10 ∧ (∃ shp, r = some (.endCtx 0 shp)) ∧ vv = true))) ∨
    (c = 2 ∧ (((u.ctl 2).pc = 11 ∧ r = some (.send 2 ⟨0, 0, 0⟩ 0 false none) ∧ vv = true) ∨
      ((u.ctl 2).pc = 12 ∧ r = none ∧ vv = false))) := by
  obtain ⟨-, hev, -⟩ := cstep_pm_class hf hc hu hs
  rw [he] at hev
  clear hu
  rcases hev with (⟨d', cell', w', h1, hpc⟩ | ⟨d', cell', w', h1, hpc⟩ |
    ⟨d', cell', w', h1, hpc⟩ | ⟨d', cell', w', h1, hpc, -⟩ | ⟨d', cell', w', shp', h1, hpc, -, -⟩ |
    ⟨d', cell', w', shp', h1, hpc⟩ | hrest)
  · simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact Or.inl ⟨hc0, Or.inl ⟨hpc, hr, hvv⟩⟩
  · simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact Or.inl ⟨hc0, Or.inr (Or.inl ⟨hpc, hr, hvv⟩)⟩
  · simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact Or.inl ⟨hc0, Or.inr (Or.inr (Or.inl ⟨hpc, hr, hvv⟩))⟩
  · simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact Or.inl ⟨hc0, Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hr, hvv⟩)))⟩
  · simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact Or.inl ⟨hc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, ⟨shp', hr⟩, hvv⟩))))⟩
  · simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact Or.inl ⟨hc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hpc, ⟨shp', hr⟩, hvv⟩)))))⟩
  · rcases hrest with (⟨d', cell', w', h1, hpc⟩ | ⟨d', cell', w', h1, hpc⟩ | hrest2)
    · simp only [Option.some.injEq, CEv.act.injEq] at h1
      obtain ⟨hc2, hr, hvv, -, -, -, -⟩ := h1
      exact Or.inr ⟨hc2, Or.inl ⟨hpc, hr, hvv⟩⟩
    · simp only [Option.some.injEq, CEv.act.injEq] at h1
      obtain ⟨hc2, hr, hvv, -, -, -, -⟩ := h1
      exact Or.inr ⟨hc2, Or.inr ⟨hpc, hr, hvv⟩⟩
    · rcases hrest2 with (⟨c', m, h1, -, -, -⟩ | h1 | ⟨l, h1⟩ | ⟨c', pc, n, cell', w', sc, ds, h1, -⟩ |
        ⟨cell', w', h1⟩ | ⟨l, h1⟩)
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · cases h1

/-- Context `0` is enabled at an invariant state where it has not ended. -/
theorem pm_enabled_zero {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PmInv u) (hend0 : u.ref.ended 0 = false) :
    Enabled (elaborateText p_preempt) (Decl.ofText p_preempt) h u 0 := by
  rcases hu.2.1 with hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := const1_step_pm hf hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send2_step_pm hf hc hu hpc
    exact ⟨some (.send 0 ⟨2, 0, 2⟩ 0 false none), true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := spawn_step_pm hf hc hu hpc
    exact ⟨some (.spawn 0 2 0), true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, shp, hstep, -, -⟩ :=
      preempt_step_pm hf hc hu hpc (hu.2.2.2.2.2.1 (Or.inl hpc)) (hu.2.2.2.2.1 (Or.inr (Or.inr (Or.inr hpc))))
    exact ⟨some (.preempt 0 2 shp), true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := const5_step_pm hf hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send6_step_pm hf hc hu hpc
    exact ⟨some (.send 0 ⟨0, 0, 0⟩ 0 false none), true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, shp, hstep, -, -⟩ := stop0_step_pm hf hc hu hpc hend0
    exact ⟨some (.endCtx 0 shp), true, d, cell, w, false, v, hstep⟩

/-- Context `2` is enabled at an invariant state where it has started and not ended and
    context `0` has not ended. -/
theorem pm_enabled_two {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PmInv u) (hst2 : u.ref.started 2 = true) (hend2 : u.ref.ended 2 = false) :
    Enabled (elaborateText p_preempt) (Decl.ofText p_preempt) h u 2 := by
  rcases hu.2.2.2.2.2.2.2.1 with hpc | hpc
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send8_step_pm hf hc hu hpc hst2 hend2
    exact ⟨some (.send 2 ⟨0, 0, 0⟩ 0 false none), true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := jump2_step_pm hf hc hu hpc hst2 hend2
    exact ⟨none, false, d, cell, w, false, v, hstep⟩

/-- A step that is no acting step of context `0` and no crash keeps the address of context
    `0`. -/
theorem pm_pc_preserved_zero {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : PmInv u) {e : Option CEv}
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u e v)
    (hnoact : ∀ r vv d cell w rd, e ≠ some (.act 0 r vv d cell w rd))
    (hnocrash : e ≠ some (.env .crash)) :
    (v.ctl 0).pc = (u.ctl 0).pc := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInv u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther,
    hctlInv, hspw⟩
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases pm_ctx_started hu' hstarted with rfl | rfl
    · exact (hnoact _ _ _ _ _ _ rfl).elim
    · simp only [upd, show ¬ ((0 : Ctx) = 2) from by decide, ↓reduceIte]
  | env hout =>
    rename_i r
    rcases pm_outside_class hf hu' hout with (⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
    · show (afterOutside (elaborateText p_preempt) (.recv c m) u.ctl 0).pc = (u.ctl 0).pc
      simp only [afterOutside]
    · exact (hnocrash rfl).elim
    · show (afterOutside (elaborateText p_preempt) (.writeBack l) u.ctl 0).pc = (u.ctl 0).pc
      simp only [afterOutside]
    · show (afterOutside (elaborateText p_preempt) (.drainDev l) u.ctl 0).pc = (u.ctl 0).pc
      simp only [afterOutside]
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    rfl
  | noise htouches =>
    rfl
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- The address after a control-only acting step of context `0` at a `const` address is the
    next address. -/
theorem pm_act_const_pc {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : PmInv u) {d cell w : Nat} {rd : Bool}
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 0 none false d cell w rd)) v)
    (hpc : (u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 8) : (v.ctl 0).pc = (u.ctl 0).pc + 1 := by
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    obtain ⟨-, -, -, -, -, -, -, -, -, hctlInv, -⟩ := hu
    have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pPreempt_instr_cases _ _ hinstr
    · cases hexec
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = (u.ctl 0).pc + 1
      rw [haj.1]
    · omega
    · omega
    · omega
    · cases hexec
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = (u.ctl 0).pc + 1
      rw [haj.1]
    · omega
    · omega
    · omega
    · omega

/-- The address after a preempt step of context `0` is `8`. -/
theorem pm_act_preempt_pc {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : PmInv u) {d cell w : Nat} {rd : Bool}
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 0 (some (.preempt 0 2 shp)) true d cell w rd)) v) :
    (v.ctl 0).pc = 8 ∧ (v.ctl 2).pc = (u.ctl 2).pc := by
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    obtain ⟨-, -, -, -, -, -, -, -, -, hctlInv, -⟩ := hu
    have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pPreempt_instr_cases _ _ hinstr
    · cases hexec
    · cases hexec
    · cases hexec
    · have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
        rw [haj.2.1 0]
        have hreg := (hctlInv 0 0).1
        rwa [if_pos ⟨rfl, rfl, Or.inr (Or.inr hpc')⟩] at hreg
      rw [← hregA] at hexec
      cases hexec
      refine ⟨?_, ?_⟩
      · simp only [upd, ↓reduceIte]
        show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 8
        rw [haj.1, hpc']
      · simp only [upd, show ¬ ((2 : Ctx) = 0) from by decide, ↓reduceIte]
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec

/-- The address after a jump step of context `2` is `11`. -/
theorem pm_act_jump2_pc {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : PmInv u) {d cell w : Nat} {rd : Bool}
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 2 none false d cell w rd)) v)
    (hpc : (u.ctl 2).pc = 12) : (v.ctl 2).pc = 11 ∧ (v.ctl 0).pc = (u.ctl 0).pc ∧
      v.ref.spawner 2 = u.ref.spawner 2 ∧ v.ref.ended 0 = u.ref.ended 0 := by
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pPreempt_instr_cases _ _ hinstr
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · cases hexec
      refine ⟨?_, ?_, rfl, rfl⟩
      · simp only [upd, ↓reduceIte]
      · simp only [upd, show ¬ ((0 : Ctx) = 2) from by decide, ↓reduceIte]

/-- Continuation over A at `p_preempt`: every reached, started, unended context reaches a
    synchronising step within at most one extension step, with no crash, fault or register
    fault in between: context `0` sends at once at `2` and `6`, spawns at `3`, preempts at
    `4`, stops at `7`, and goes through a `const` at `1` and `5`; context `2` sends at `8`
    and goes through its jump at `9`. -/
theorem k3m1_preempt_continues {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_preempt h) (hcpu : h.cpuFaults = false) :
    M.Continues p_preempt h := by
  obtain ⟨hf, -⟩ := pPreempt_rowsHold_faultfree hE hrows
  intro es u c hr hstarted _ _ hended
  have hinv : PmInv u := (pm_a_class_of hE hrows hr).1
  rw [pm_step_of_class hE]
  rcases pm_ctx_started hinv hstarted with rfl | rfl
  · rcases hinv.2.1 with hpc | hpc | hpc | hpc | hpc | hpc | hpc
    · obtain ⟨d1, cell1, w1, v1, hs1, hinv1, hpc1⟩ := const1_step_pm hf hcpu hinv hpc
      obtain ⟨d, cell, w, v, hstep, -, -⟩ := send2_step_pm hf hcpu hinv1 hpc1.1
      refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 false)], v1,
        .send 0 ⟨2, 0, 2⟩ 0 false none, true, d, cell, w, false, v,
        ReachesBy.cons _ hs1 (ReachesBy.refl v1), ?_, ?_, ?_, hstep, rfl, True.intro⟩
      · intro hh
        simp only [List.mem_singleton] at hh
        cases hh
      · intro l vv hh
        simp only [List.mem_singleton] at hh
        cases hh
      · intro c' pc r' vv cap hh
        simp only [List.mem_singleton] at hh
        cases hh
    · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send2_step_pm hf hcpu hinv hpc
      refine Or.inr ⟨[], u, .send 0 ⟨2, 0, 2⟩ 0 false none, true, d, cell, w, false, v,
        ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
        fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
    · obtain ⟨d, cell, w, v, hstep, -, -⟩ := spawn_step_pm hf hcpu hinv hpc
      refine Or.inr ⟨[], u, .spawn 0 2 0, true, d, cell, w, false, v,
        ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
        fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
    · obtain ⟨d1, cell1, w1, v1, shp, hs1, hinv1, hpc1, -, -⟩ :=
        preempt_step_pm hf hcpu hinv hpc (hinv.2.2.2.2.2.1 (Or.inl hpc))
          (hinv.2.2.2.2.1 (Or.inr (Or.inr (Or.inr hpc))))
      obtain ⟨d2, cell2, w2, v2, hs2, hinv2, hpc2⟩ := const5_step_pm hf hcpu hinv1 hpc1
      obtain ⟨d, cell, w, v, hstep, -, -⟩ := send6_step_pm hf hcpu hinv2 hpc2.1
      refine Or.inr ⟨[some (.act 0 (some (.preempt 0 2 shp)) true d1 cell1 w1 false),
            some (.act 0 none false d2 cell2 w2 false)], v2,
          .send 0 ⟨0, 0, 0⟩ 0 false none, true, d, cell, w, false, v,
          ReachesBy.cons _ hs1 (ReachesBy.cons _ hs2 (ReachesBy.refl v2)), ?_, ?_, ?_, hstep,
          rfl, True.intro⟩
      · intro hh
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hh
        rcases hh with hh | hh <;> cases hh
      · intro l vv hh
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hh
        rcases hh with hh | hh <;> cases hh
      · intro c' pc r' vv cap hh
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hh
        rcases hh with hh | hh <;> cases hh
    · obtain ⟨d1, cell1, w1, v1, hs1, hinv1, hpc1⟩ := const5_step_pm hf hcpu hinv hpc
      obtain ⟨d, cell, w, v, hstep, -, -⟩ := send6_step_pm hf hcpu hinv1 hpc1.1
      refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 false)], v1,
        .send 0 ⟨0, 0, 0⟩ 0 false none, true, d, cell, w, false, v,
        ReachesBy.cons _ hs1 (ReachesBy.refl v1), ?_, ?_, ?_, hstep, rfl, True.intro⟩
      · intro hh
        simp only [List.mem_singleton] at hh
        cases hh
      · intro l vv hh
        simp only [List.mem_singleton] at hh
        cases hh
      · intro c' pc r' vv cap hh
        simp only [List.mem_singleton] at hh
        cases hh
    · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send6_step_pm hf hcpu hinv hpc
      refine Or.inr ⟨[], u, .send 0 ⟨0, 0, 0⟩ 0 false none, true, d, cell, w, false, v,
        ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
        fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
    · obtain ⟨d, cell, w, v, shp, hstep, -, -, -⟩ := stop0_step_pm hf hcpu hinv hpc hended
      refine Or.inr ⟨[], u, .endCtx 0 shp, true, d, cell, w, false, v,
        ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
        fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
  · rcases hinv.2.2.2.2.2.2.2.1 with hpc | hpc
    · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send8_step_pm hf hcpu hinv hpc hstarted hended
      refine Or.inr ⟨[], u, .send 2 ⟨0, 0, 0⟩ 0 false none, true, d, cell, w, false, v,
        ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
        fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
    · obtain ⟨d1, cell1, w1, v1, hs1, hinv1, hpc1, hst2v1, hend2v1, hend0v1⟩ :=
        jump2_step_pm hf hcpu hinv hpc hstarted hended
      obtain ⟨d, cell, w, v, hstep, -, -⟩ :=
        send8_step_pm hf hcpu hinv1 hpc1 (hst2v1.trans hstarted) (hend2v1.trans hended)
      refine Or.inr ⟨[some (.act 2 none false d1 cell1 w1 false)], v1,
        .send 2 ⟨0, 0, 0⟩ 0 false none, true, d, cell, w, false, v,
        ReachesBy.cons _ hs1 (ReachesBy.refl v1), ?_, ?_, ?_, hstep, rfl, True.intro⟩
      · intro hh
        simp only [List.mem_singleton] at hh
        cases hh
      · intro l vv hh
        simp only [List.mem_singleton] at hh
        cases hh
      · intro c' pc r' vv cap hh
        simp only [List.mem_singleton] at hh
        cases hh

end Gabbro.Core.Goal.M1
