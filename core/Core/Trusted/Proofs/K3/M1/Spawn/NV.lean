module

public import Core.Trusted.Proofs.K3.M1.Spawn.StepsA
public import Core.Trusted.Proofs.K3.HardwareChoice

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Occurrence facts for `p_spawnjoin` at NV:485 (assignment K3-W6): concrete runs from the start
  reaching a state whose next step is the spawn, the end of context `1`, or the join, over any
  model with the elaboration pinning and hardware satisfying the selected rows. The hardware
  witness is transported from the `p0` witness: both programs select rows `7` and `3` and the
  generic host contract.
-/

/-- Some hardware satisfies the rows of `p_spawnjoin` under an elaboration pinning: the `p0`
    witness, whose rows are the same `[7, 3]` and whose blind host matches the generic contract
    that both texts select. -/
theorem sj_rowsHold_witness {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_spawnjoin h ∧ h.faults = false ∧ h.cpuFaults = false := by
  obtain ⟨h, hh⟩ := p0_rowsHold_witness
  have hos : osOfText p_spawnjoin = 0 := pSpawnJoin_text.2.2.1
  have hos0 : osOfText p0 = 0 := p0_selections.2.1
  have hrows : M.rowsHold p_spawnjoin h := by
    refine ⟨?_, hh.2.1, ?_⟩
    · intro i hi
      rw [pSpawnJoin_rowsOf hE] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact hh.1 7 (by rw [p0_rowsOf]; exact List.mem_cons_self)
      · exact hh.1 3 (by rw [p0_rowsOf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [hh.2.2, hos, hos0]
  exact ⟨h, hrows, p0_rowsHold_faultfree hh⟩

/-- The step relation of `p_spawnjoin` under an elaboration pinning is the trusted `CStep`. -/
theorem sj_step_of {M : CodeModel} (hE : M.elaborate = elaborateText) (h : Hw) :
    M.step p_spawnjoin h = CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h := by
  show CStep (M.code p_spawnjoin) (M.decl p_spawnjoin) h = _
  rw [pSpawnJoin_code_of hE]
  rfl

/-- The start state of `p_spawnjoin` under an elaboration pinning. -/
theorem sj_init_of {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.init p_spawnjoin = codeInit (elaborateText p_spawnjoin)
      (domainsOfText p_spawnjoin) none := by
  have hdurable : durableOfText p_spawnjoin = none := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ :=
      pSpawnJoin_declAt
    exact hd
  show codeInit (M.code p_spawnjoin) (domainsOfText p_spawnjoin) (durableOfText p_spawnjoin) = _
  rw [pSpawnJoin_code_of hE, hdurable]

/-- The spawn of context `1` occurs at `p_spawnjoin`: the constant, the first send, and the spawn
    itself, as a concrete run reaching the spawn step. -/
theorem k3m1_nv485_spawnjoin_spawn {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_spawnjoin h ∧ ∃ s t d cell w,
      Reaches (M.step p_spawnjoin h) (M.init p_spawnjoin) s ∧
      M.step p_spawnjoin h s (some (.act 0 (some (.spawn 0 1 0)) true d cell w false)) t := by
  obtain ⟨h, hrows, hf, hc⟩ := sj_rowsHold_witness hE
  refine ⟨h, hrows, ?_⟩
  rw [sj_init_of hE, sj_step_of hE]
  obtain ⟨d1, c1, w1, v1, hs1, hinv1, hpc1, he1⟩ :=
    const_step_sj hf hc sjInv_init (by show (Ctl.init (elaborateText p_spawnjoin) 0).pc = 1; simp only [Ctl.init, pSpawnJoin_entry_all, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte])
  obtain ⟨d2, c2, w2, v2, hs2, hinv2, hpc2, he2⟩ :=
    send_step_sj hf hc hinv1 (Or.inl hpc1)
  obtain ⟨d3, c3, w3, v3, hs3, -, -, -, -⟩ := spawn_step_sj hf hc hinv2 (by rw [hpc2, hpc1])
  exact ⟨v2, v3, d3, c3, w3,
    Reaches.cons _ hs1 (Reaches.cons _ hs2 (Reaches.refl v2)), hs3⟩

/-- The end of context `1` occurs at `p_spawnjoin`: after the spawn, context `1`'s stop fires. -/
theorem k3m1_nv485_spawnjoin_endctx {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_spawnjoin h ∧ ∃ s t d cell w,
      Reaches (M.step p_spawnjoin h) (M.init p_spawnjoin) s ∧
      M.step p_spawnjoin h s (some (.act 1 (some (.endCtx 1)) true d cell w false)) t := by
  obtain ⟨h, hrows, hf, hc⟩ := sj_rowsHold_witness hE
  refine ⟨h, hrows, ?_⟩
  rw [sj_init_of hE, sj_step_of hE]
  obtain ⟨d1, c1, w1, v1, hs1, hinv1, hpc1, he1⟩ :=
    const_step_sj hf hc sjInv_init (by show (Ctl.init (elaborateText p_spawnjoin) 0).pc = 1; simp only [Ctl.init, pSpawnJoin_entry_all, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte])
  obtain ⟨d2, c2, w2, v2, hs2, hinv2, hpc2, he2⟩ :=
    send_step_sj hf hc hinv1 (Or.inl hpc1)
  obtain ⟨d3, c3, w3, v3, hs3, hinv3, hpc3, hst3, he3⟩ :=
    spawn_step_sj hf hc hinv2 (by rw [hpc2, hpc1])
  have hend3 : v3.ref.ended 1 = false := by
    rw [he3, he2, he1]
    show (State.empty (domainsOfText p_spawnjoin) none).ended 1 = false
    rfl
  obtain ⟨d4, c4, w4, v4, hs4, -, -, -⟩ := stop_step_sj hf hc hinv3 hst3 hend3
  exact ⟨v3, v4, d4, c4, w4,
    Reaches.cons _ hs1 (Reaches.cons _ hs2 (Reaches.cons _ hs3 (Reaches.refl v3))), hs4⟩

/-- The join of context `1` occurs at `p_spawnjoin`: after the spawn and the end of context `1`,
    the send at address `4` and then the join fire. -/
theorem k3m1_nv485_spawnjoin_join {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_spawnjoin h ∧ ∃ s t d cell w,
      Reaches (M.step p_spawnjoin h) (M.init p_spawnjoin) s ∧
      M.step p_spawnjoin h s (some (.act 0 (some (.join 0 1)) true d cell w false)) t := by
  obtain ⟨h, hrows, hf, hc⟩ := sj_rowsHold_witness hE
  refine ⟨h, hrows, ?_⟩
  rw [sj_init_of hE, sj_step_of hE]
  obtain ⟨d1, c1, w1, v1, hs1, hinv1, hpc1, he1⟩ :=
    const_step_sj hf hc sjInv_init (by show (Ctl.init (elaborateText p_spawnjoin) 0).pc = 1; simp only [Ctl.init, pSpawnJoin_entry_all, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte])
  obtain ⟨d2, c2, w2, v2, hs2, hinv2, hpc2, he2⟩ :=
    send_step_sj hf hc hinv1 (Or.inl hpc1)
  obtain ⟨d3, c3, w3, v3, hs3, hinv3, hpc3, hst3, he3⟩ :=
    spawn_step_sj hf hc hinv2 (by rw [hpc2, hpc1])
  have hend3 : v3.ref.ended 1 = false := by
    rw [he3, he2, he1]
    show (State.empty (domainsOfText p_spawnjoin) none).ended 1 = false
    rfl
  obtain ⟨d4, c4, w4, v4, hs4, hinv4, -, hend4, hctl4⟩ := stop_step_sj hf hc hinv3 hst3 hend3
  obtain ⟨d5, c5, w5, v5, hs5, hinv5, hpc5, he5⟩ :=
    send_step_sj hf hc hinv4 (Or.inr (Or.inl (by rw [hctl4]; exact hpc3)))
  obtain ⟨d6, c6, w6, v6, hs6, -, -⟩ :=
    join_step_sj hf hc hinv5 (by rw [hpc5, show (v4.ctl 0).pc = 4 from by rw [hctl4]; exact hpc3]) (by rw [he5]; exact hend4)
  exact ⟨v5, v6, d6, c6, w6,
    Reaches.cons _ hs1 (Reaches.cons _ hs2 (Reaches.cons _ hs3
      (Reaches.cons _ hs4 (Reaches.cons _ hs5 (Reaches.refl v5))))), hs6⟩

/-- The step forms of the spawn, end and join occurrences at `p_spawnjoin`: the reference steps
    `spawn 0 1 0`, `endCtx 1` and `join 0 1` are emitted by the respective acting steps. -/
theorem k3m1_nv488_spawnjoin_steps {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (∃ h, M.rowsHold p_spawnjoin h ∧ ∃ s t e', Reaches (M.step p_spawnjoin h) (M.init p_spawnjoin) s ∧
      M.step p_spawnjoin h s e' t ∧ (.spawn 0 1 0 : Step) ∈ CEv.emit e') ∧
    (∃ h, M.rowsHold p_spawnjoin h ∧ ∃ s t e', Reaches (M.step p_spawnjoin h) (M.init p_spawnjoin) s ∧
      M.step p_spawnjoin h s e' t ∧ (.endCtx 1 : Step) ∈ CEv.emit e') ∧
    (∃ h, M.rowsHold p_spawnjoin h ∧ ∃ s t e', Reaches (M.step p_spawnjoin h) (M.init p_spawnjoin) s ∧
      M.step p_spawnjoin h s e' t ∧ (.join 0 1 : Step) ∈ CEv.emit e') := by
  obtain ⟨h1, hr1, s1, t1, d1, c1, w1, hreach1, hstep1⟩ := k3m1_nv485_spawnjoin_spawn hE
  obtain ⟨h2, hr2, s2, t2, d2, c2, w2, hreach2, hstep2⟩ := k3m1_nv485_spawnjoin_endctx hE
  obtain ⟨h3, hr3, s3, t3, d3, c3, w3, hreach3, hstep3⟩ := k3m1_nv485_spawnjoin_join hE
  refine ⟨⟨h1, hr1, s1, t1, _, hreach1, hstep1, ?_⟩, ⟨h2, hr2, s2, t2, _, hreach2, hstep2, ?_⟩,
    ⟨h3, hr3, s3, t3, _, hreach3, hstep3, ?_⟩⟩
  · simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil]
    exact Or.inl True.intro
  · simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil]
    exact Or.inl True.intro
  · simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil]
    exact Or.inl True.intro

end Gabbro.Core.Goal.M1
