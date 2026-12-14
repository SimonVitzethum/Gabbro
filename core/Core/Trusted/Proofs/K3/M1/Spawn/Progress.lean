module

public import Core.Trusted.Proofs.K3.M1.Spawn.Secure
public import Core.Trusted.Proofs.K3.M1.Spawn.StepsA
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Continuation and progress over machine A at `p_spawnjoin` (assignment K3-W6): from every
  reached state, context `0` reaches a synchronising send or spawn within a few steps (through
  the const, a jump, or the join once context `1` has ended, whose stop is itself
  synchronising), and context `1` reaches its stop; on fair infinite runs both contexts advance
  after the last fault, glitch and crash, since context `0` is enabled at infinitely many steps
  (at the join address it is enabled once context `1` has ended, and context `1` is enabled at
  every step until it ends, so fairness ends it if the join is ever reached without the end).
-/

/-- An acting step from an invariant state at `p_spawnjoin` is a const or jump of context `0`
    (control only), a send, spawn or join of context `0`, or the stop of context `1`. -/
theorem sj_act_form {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SjInv u) {e : Option CEv} {v : CSys}
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v)
    {c : Ctx} {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (he : e = some (.act c r vv d cell w rd)) :
    (c = 0 ∧ ((((u.ctl 0).pc = 1 ∨ (u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 10) ∧ r = none ∧
        vv = false) ∨
      (((u.ctl 0).pc = 2 ∨ (u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 9) ∧
        r = some (.send 0 ⟨1, 0, 1⟩ 0 false none) ∧ vv = true) ∨
      ((u.ctl 0).pc = 3 ∧ r = some (.spawn 0 1 0) ∧ vv = true) ∨
      ((u.ctl 0).pc = 5 ∧ r = some (.join 0 1) ∧ vv = true))) ∨
    (c = 1 ∧ (u.ctl 1).pc = 8 ∧ r = some (.endCtx 1) ∧ vv = true) := by
  obtain ⟨-, hev, -⟩ := cstep_sj_class hf hc hu hs
  rw [he] at hev
  rcases hev with (⟨d', cell', w', h1, hpc⟩ | ⟨d', cell', w', h1, hpc⟩ |
    ⟨d', cell', w', h1, hpc, -⟩ | ⟨d', cell', w', h1, hpc, -⟩ | ⟨d', cell', w', h1, hpc⟩ |
    ⟨c', m, h1, -, -, -⟩ | h1 | ⟨l, h1⟩ | ⟨c', pc, n, cell', w', sc, ds, h1, -⟩ |
    ⟨cell', w', h1⟩)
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
    exact Or.inl ⟨hc0, Or.inr (Or.inr (Or.inr ⟨hpc, hr, hvv⟩))⟩
  · simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc1, hr, hvv, -, -, -, -⟩ := h1
    exact Or.inr ⟨hc1, hpc, hr, hvv⟩
  · cases h1
  · cases h1
  · cases h1
  · cases h1
  · cases h1

/-- Context `0` is enabled at an invariant state whose address is not the join address `5`. -/
theorem sj_enabled_zero {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SjInv u) (hpc5 : ¬ ((u.ctl 0).pc = 5)) :
    Enabled (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u 0 := by
  rcases hu.2.1 with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := const_step_sj hf hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send_step_sj hf hc hu (Or.inl hpc)
    exact ⟨some (.send 0 ⟨1, 0, 1⟩ 0 false none), true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := spawn_step_sj hf hc hu hpc
    exact ⟨some (.spawn 0 1 0), true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send_step_sj hf hc hu (Or.inr (Or.inl hpc))
    exact ⟨some (.send 0 ⟨1, 0, 1⟩ 0 false none), true, d, cell, w, false, v, hstep⟩
  · exact absurd hpc hpc5
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ :=
      send_step_sj hf hc hu (Or.inr (Or.inr (Or.inl hpc)))
    exact ⟨some (.send 0 ⟨1, 0, 1⟩ 0 false none), true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := jump_step_sj hf hc hu (Or.inl hpc)
    exact ⟨none, false, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ :=
      send_step_sj hf hc hu (Or.inr (Or.inr (Or.inr hpc)))
    exact ⟨some (.send 0 ⟨1, 0, 1⟩ 0 false none), true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := jump_step_sj hf hc hu (Or.inr hpc)
    exact ⟨none, false, d, cell, w, false, v, hstep⟩

/-- Context `1` is enabled at an invariant state where it has started and not ended. -/
theorem sj_enabled_one {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SjInv u) (hst1 : u.ref.started 1 = true) (hend1 : u.ref.ended 1 = false) :
    Enabled (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u 1 := by
  obtain ⟨d, cell, w, v, hstep, -, -⟩ := stop_step_sj hf hc hu hst1 hend1
  exact ⟨some (.endCtx 1), true, d, cell, w, false, v, hstep⟩

/-- A step that is no acting step of context `0` and no crash keeps the address of context
    `0`. -/
theorem sj_pc_preserved_zero {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : SjInv u) {e : Option CEv}
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v)
    (hnoact : ∀ r vv d cell w rd, e ≠ some (.act 0 r vv d cell w rd))
    (hnocrash : e ≠ some (.env .crash)) :
    (v.ctl 0).pc = (u.ctl 0).pc := by
  obtain ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases sj_ctx_started ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩
      hstarted with rfl | rfl
    · exact (hnoact _ _ _ _ _ _ rfl).elim
    · simp only [upd, show ¬ ((0 : Ctx) = 1) from Nat.zero_ne_one, ↓reduceIte]
  | env hfin hout =>
    rename_i r
    rcases sj_outside_class hf ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther,
      hctlInv⟩ hout with (⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩)
    · show (afterOutside (elaborateText p_spawnjoin) (.recv c m) u.ctl 0).pc = (u.ctl 0).pc
      simp only [afterOutside]
    · exact (hnocrash rfl).elim
    · show (afterOutside (elaborateText p_spawnjoin) (.writeBack l) u.ctl 0).pc = (u.ctl 0).pc
      simp only [afterOutside]
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    rfl
  | noise hfin htouches =>
    rfl
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- The address after a control-only acting step of context `0` at address `1` is `2`. -/
theorem sj_act_const_pc {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : SjInv u) {d cell w : Nat} {rd : Bool}
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 0 none false d cell w rd)) v)
    (hpc : (u.ctl 0).pc = 1) : (v.ctl 0).pc = 2 := by
  obtain ⟨-, hform⟩ := sj_act_form hf hc hu hs rfl
  rcases hform with ⟨-, hform0⟩ | ⟨-, -, hr, -⟩
  · rcases hform0 with ⟨-, hr, -⟩ | hform1
    · revert hpc
      cases hs with
      | act hfin hout hstarted hended hinstr hexec =>
        intro hpc
        obtain ⟨-, -, -, -, -, -, -, -, hctl0⟩ := hu.2.2.2.2.2.2.2 0 0
        have haj := ctl_atJoin_fields hctl0 (elaborateText p_spawnjoin)
        obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
          ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
          pSpawnJoin_instr_cases _ _ hinstr
        · cases hexec
          simp only [upd, ↓reduceIte]
          show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 2
          rw [haj.1, hpc]
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
    · rcases hform1 with ⟨-, hr, -⟩ | hform2
      · cases hr
      · rcases hform2 with ⟨-, hr, -⟩ | ⟨-, hr, -⟩
        · cases hr
        · cases hr
  · cases hr

/-- The address after a control-only acting step of context `0` at the jump addresses is `9`. -/
theorem sj_act_jump_pc {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : SjInv u) {d cell w : Nat} {rd : Bool}
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 0 none false d cell w rd)) v)
    (hpc : (u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 10) : (v.ctl 0).pc = 9 := by
  obtain ⟨-, hform⟩ := sj_act_form hf hc hu hs rfl
  rcases hform with ⟨-, hform0⟩ | ⟨-, -, hr, -⟩
  · rcases hform0 with ⟨-, hr, -⟩ | hform1
    · revert hpc
      cases hs with
      | act hfin hout hstarted hended hinstr hexec =>
        intro hpc
        obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
          ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
          pSpawnJoin_instr_cases _ _ hinstr
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · cases hexec
          simp only [upd, ↓reduceIte]
        · omega
        · omega
        · cases hexec
          simp only [upd, ↓reduceIte]
    · rcases hform1 with ⟨-, hr, -⟩ | hform2
      · cases hr
      · rcases hform2 with ⟨-, hr, -⟩ | ⟨-, hr, -⟩
        · cases hr
        · cases hr
  · cases hr

/-- The address after a join step of context `0` is `6`. -/
theorem sj_act_join_pc {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : SjInv u) {d cell w : Nat} {rd : Bool}
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 0 (some (.join 0 1)) true d cell w rd)) v) : (v.ctl 0).pc = 6 := by
  obtain ⟨-, hform⟩ := sj_act_form hf hc hu hs rfl
  rcases hform with ⟨-, hform0⟩ | ⟨-, -, hr, -⟩
  · rcases hform0 with ⟨-, hr, -⟩ | hform1
    · cases hr
    · rcases hform1 with ⟨-, hr, -⟩ | hform2
      · cases hr
      · rcases hform2 with ⟨-, hr, -⟩ | ⟨hpc5, hr, -⟩
        · cases hr
        · revert hpc5
          cases hs with
          | act hfin hout hstarted hended hinstr hexec =>
            intro hpc5
            obtain ⟨-, -, -, -, -, -, -, -, hctl0⟩ := hu.2.2.2.2.2.2.2 0 0
            have haj := ctl_atJoin_fields hctl0 (elaborateText p_spawnjoin)
            cases hexec
            simp only [upd, ↓reduceIte]
            show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 6
            rw [haj.1, hpc5]
  · cases hr

/-- Continuation over A at `p_spawnjoin`: every reached, started, unended context reaches a
    synchronising step within at most three extension steps, with no crash, fault or register
    fault in between: context `1` stops at once; context `0` sends or spawns at once at the
    sending and spawn addresses, goes through the const or a jump at addresses `1`, `7`, `10`,
    and at the join address `5` goes through the stop of context `1` and the join when context
    `1` has not ended, or through the join alone when it has. -/
theorem k3m1_spawnjoin_continues {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_spawnjoin h) (hcpu : h.cpuFaults = false) :
    M.Continues p_spawnjoin h := by
  obtain ⟨hf, -⟩ := pSpawnJoin_rowsHold_faultfree hE hrows
  intro es u c hr hstarted _ _ hended
  have hinv : SjInv u := (sj_a_class_of hE hrows hr).1
  rw [sj_step_of hE]
  rcases sj_ctx_started hinv hstarted with rfl | rfl
  · rcases hinv.2.1 with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
    · obtain ⟨d1, cell1, w1, v1, hs1, hinv1, hpc1, -⟩ := const_step_sj hf hcpu hinv hpc
      obtain ⟨d, cell, w, v, hstep, -, -⟩ := send_step_sj hf hcpu hinv1 (Or.inl hpc1)
      refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 false)], v1,
        .send 0 ⟨1, 0, 1⟩ 0 false none, true, d, cell, w, false, v,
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
    · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send_step_sj hf hcpu hinv (Or.inl hpc)
      refine Or.inr ⟨[], u, .send 0 ⟨1, 0, 1⟩ 0 false none, true, d, cell, w, false, v,
        ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
        fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
    · obtain ⟨d, cell, w, v, hstep, -, -⟩ := spawn_step_sj hf hcpu hinv hpc
      refine Or.inr ⟨[], u, .spawn 0 1 0, true, d, cell, w, false, v,
        ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
        fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
    · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send_step_sj hf hcpu hinv (Or.inr (Or.inl hpc))
      refine Or.inr ⟨[], u, .send 0 ⟨1, 0, 1⟩ 0 false none, true, d, cell, w, false, v,
        ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
        fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
    · by_cases hend1 : u.ref.ended 1 = true
      · obtain ⟨d1, cell1, w1, v1, hs1, hinv1, hpc1⟩ :=
          join_step_sj hf hcpu hinv hpc hend1
        obtain ⟨d, cell, w, v, hstep, -, -⟩ :=
          send_step_sj hf hcpu hinv1 (Or.inr (Or.inr (Or.inl hpc1)))
        refine Or.inr ⟨[some (.act 0 (some (.join 0 1)) true d1 cell1 w1 false)], v1,
          .send 0 ⟨1, 0, 1⟩ 0 false none, true, d, cell, w, false, v,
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
      · have hend1f : u.ref.ended 1 = false := by
          cases h1 : u.ref.ended 1 with
          | false => rfl
          | true => exact absurd h1 hend1
        have hst1 : u.ref.started 1 = true := hinv.2.2.2.2.1 (Or.inr (Or.inl hpc))
        obtain ⟨d1, cell1, w1, v1, hs1, hinv1, -, hend1', hctl01⟩ :=
          stop_step_sj hf hcpu hinv hst1 hend1f
        have hpc5v1 : (v1.ctl 0).pc = 5 := (congrArg Ctl.pc hctl01).trans hpc
        obtain ⟨d2, cell2, w2, v2, hs2, hinv2, hpc2⟩ :=
          join_step_sj hf hcpu hinv1 hpc5v1 hend1'
        obtain ⟨d, cell, w, v, hstep, -, -⟩ :=
          send_step_sj hf hcpu hinv2 (Or.inr (Or.inr (Or.inl hpc2)))
        refine Or.inr ⟨[some (.act 1 (some (.endCtx 1)) true d1 cell1 w1 false),
            some (.act 0 (some (.join 0 1)) true d2 cell2 w2 false)], v2,
          .send 0 ⟨1, 0, 1⟩ 0 false none, true, d, cell, w, false, v,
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
    · obtain ⟨d, cell, w, v, hstep, -, -⟩ :=
        send_step_sj hf hcpu hinv (Or.inr (Or.inr (Or.inl hpc)))
      refine Or.inr ⟨[], u, .send 0 ⟨1, 0, 1⟩ 0 false none, true, d, cell, w, false, v,
        ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
        fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
    · obtain ⟨d1, cell1, w1, v1, hs1, hinv1, hpc1⟩ := jump_step_sj hf hcpu hinv (Or.inl hpc)
      obtain ⟨d, cell, w, v, hstep, -, -⟩ :=
        send_step_sj hf hcpu hinv1 (Or.inr (Or.inr (Or.inr hpc1)))
      refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 false)], v1,
        .send 0 ⟨1, 0, 1⟩ 0 false none, true, d, cell, w, false, v,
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
    · obtain ⟨d, cell, w, v, hstep, -, -⟩ :=
        send_step_sj hf hcpu hinv (Or.inr (Or.inr (Or.inr hpc)))
      refine Or.inr ⟨[], u, .send 0 ⟨1, 0, 1⟩ 0 false none, true, d, cell, w, false, v,
        ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
        fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩
    · obtain ⟨d1, cell1, w1, v1, hs1, hinv1, hpc1⟩ := jump_step_sj hf hcpu hinv (Or.inr hpc)
      obtain ⟨d, cell, w, v, hstep, -, -⟩ :=
        send_step_sj hf hcpu hinv1 (Or.inr (Or.inr (Or.inr hpc1)))
      refine Or.inr ⟨[some (.act 0 none false d1 cell1 w1 false)], v1,
        .send 0 ⟨1, 0, 1⟩ 0 false none, true, d, cell, w, false, v,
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
  · obtain ⟨d, cell, w, v, hstep, -, -, -, -⟩ := stop_step_sj hf hcpu hinv hstarted hended
    refine Or.inr ⟨[], u, .endCtx 1, true, d, cell, w, false, v,
      ReachesBy.refl u, List.not_mem_nil, fun _ _ => List.not_mem_nil,
      fun _ _ _ _ _ => List.not_mem_nil, hstep, rfl, True.intro⟩


end Gabbro.Core.Goal.M1
