module

public import Core.Trusted.Proofs.K3.BP.TransientB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Coupling of thread derivations at `p0` (assignment K3-B4): two derivations starting from
  phase-related strengthened-invariant controls, whose event lists agree below `N`, advance
  together to the first event at or after `N`, staying phase-related throughout. The only
  slack is the silent jump, which has no event: a derivation may take it before an answer
  while the other takes it after, so phases `1` and `4` are related.
-/

/-- Two thread derivations at `p0` from phase-related controls, agreeing below `N`, advance
    together to the first event at or after `N`, staying related; remaining events at or
    after `N` of either derivation are still present afterwards. -/
theorem thread_couple {hw : Hw} (hc : hw.cpuFaults = false) {z z' : Execution} {N : Nat}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0) (hDom' : ∀ i d, z'.DomainAt 0 i d → d = 0) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread z (M0.code p0) hw 0 t evs →
      ∀ {t2 : TCtl} {evs' : List (Nat × Ev)}, Thread z' (M0.code p0) hw 0 t2 evs' →
      BInvD hw t → BInvD hw t2 → BRel t t2 →
      evs.Pairwise (fun p q => p.1 < q.1) → evs'.Pairwise (fun p q => p.1 < q.1) →
      (∀ p ∈ evs, p.1 < N → p ∈ evs') → (∀ p ∈ evs', p.1 < N → p ∈ evs) →
      ∃ th th2 eh eh', Thread z (M0.code p0) hw 0 th eh ∧
        Thread z' (M0.code p0) hw 0 th2 eh' ∧
        BInvD hw th ∧ BInvD hw th2 ∧ BRel th th2 ∧
        (∀ p ∈ eh, N ≤ p.1) ∧ (∀ p ∈ eh', N ≤ p.1) ∧
        (∀ p ∈ evs, N ≤ p.1 → p ∈ eh) ∧ (∀ p ∈ evs', N ≤ p.1 → p ∈ eh') ∧
        List.Sublist eh evs ∧ List.Sublist eh' evs' := by
  intro t evs h1
  induction h1 with
  | @done t =>
      intro t2 evs' h2 ht ht2 hrel _ hpair2 _ hmem2
      have hb1 : ∀ p ∈ ([] : List (Nat × Ev)), N ≤ p.1 := by
        intro p hp
        cases hp
      refine ⟨t, t2, [], evs', Thread.done t, h2, ht, ht2, hrel, hb1,
        mem_ge_trans hb1 hmem2, ?_, ?_, List.Sublist.refl _, List.Sublist.refl _⟩
      · intro p hp _
        cases hp
      · intro p hp _
        exact hp
  | @silent t t' ins evs dm w hown hins hs hdm htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hins
      · subst rins
        cases hs with
        | const r v =>
            have htj := bInvD_atJoin ht (M0.code p0).joinAt
            have hpcj : (t.atJoin (M0.code p0).joinAt).pc = 3 := hpc1
            have ht1post : BInvD hw { ((t.atJoin (M0.code p0).joinAt).put 0 0
                (t.atJoin (M0.code p0).joinAt).ctlLab).next with
                owed := some (⟨.const 0 0, t.view (.const 0 0),
                  t.touchOf ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                  hw.timingCell dm, w, false⟩ : Pending) } :=
              bInvD_silent_const htj hpcj (hDom _ dm hdm)
            have hph1 : bPhase t = 0 := by
              simp only [bPhase, hown, hpc1] <;> rfl
            apply ih h2 ht1post ht2 _ hpair1 hpair2 hmem1 hmem2
            simp only [BRel, hph1] at hrel
            rcases hrel with h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))
            · refine Or.inl ?_
              rw [h]
              rfl
            · cases h
            · cases h
            · cases h
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
            have htj := bInvD_atJoin ht (M0.code p0).joinAt
            have hpcj : (t.atJoin (M0.code p0).joinAt).pc = 5 := hpc1
            have ht1post : BInvD hw { { (t.atJoin (M0.code p0).joinAt) with pc := 3 } with
                owed := some (⟨.jump 3, t.view (.jump 3),
                  t.touchOf { (t.atJoin (M0.code p0).joinAt) with pc := 3 } (.jump 3),
                  hw.timingCell dm, w, false⟩ : Pending) } :=
              bInvD_silent_jump htj hpcj (hDom _ dm hdm)
            have hph1 : bPhase t = 6 := by
              simp only [bPhase, hown, hpc1] <;> rfl
            apply ih h2 ht1post ht2 _ hpair1 hpair2 hmem1 hmem2
            simp only [BRel, hph1] at hrel
            rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h.symm⟩)))
            · cases h
            · cases h
            · refine Or.inl ?_
              rw [h]
              rfl
            · cases h
  | @emit t t' ins i e evs dm w hown hins hem hdm htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
          (hmem1 _ List.mem_cons_self hiN) (head_min_of_pairwise hiN hpair1 hmem2)
        have hmem1' := mem_tail_map1 hmem1 hev' hpair1
        have hmem2' := mem_tail_map2 hmem2 hev' hpair2
        obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hins
        · subst rins
          cases hem
        · subst rins
          cases hem with
          | send q p label channel released auth ai hAuth =>
              have hph1 : bPhase t = 3 := by
                simp only [bPhase, hown, hpc1] <;> rfl
              have hpcj : (t.atJoin (M0.code p0).joinAt).pc = 4 := hpc1
              have ht1post := bInvD_emit_send (w := w) (bInvD_atJoin ht _) hpcj (hDom i dm hdm)
              cases h2 with
              | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
                  obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                    p0_code_instr_cases t2.pc ins2 hins2
                  · have hph2 : bPhase t2 = 0 := by
                      simp only [bPhase, hown2, hpc2] <;> rfl
                    simp only [BRel, hph1, hph2] at hrel
                    rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
                  · rw [rins2] at hs2
                    cases hs2
                  · have hph2 : bPhase t2 = 6 := by
                      simp only [bPhase, hown2, hpc2] <;> rfl
                    simp only [BRel, hph1, hph2] at hrel
                    rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
              | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
                  have hev'' := hev'
                  simp only [List.cons.injEq] at hev'
                  obtain ⟨-, rfl⟩ := hev'
                  rw [hev'']
                  obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                    p0_code_instr_cases t2.pc ins2 hins2
                  · rw [rins2] at hem2
                    cases hem2
                  · subst rins2
                    have ht2'eq : t2' = (t2.atJoin (M0.code p0).joinAt).next := by
                      cases hem2 with
                      | send q2 p2 label2 channel2 released2 auth2 ai2 hAuth2 => rfl
                    rw [ht2'eq] at htail2
                    have hpcj2 : (t2.atJoin (M0.code p0).joinAt).pc = 4 := hpc2
                    have ht2post := bInvD_emit_send (w := w2) (bInvD_atJoin ht2 _) hpcj2
                      (hDom' _ dm2 hdm2)
                    obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2,
                        hm1, hm2, hsub1, hsub2⟩ :=
                      ih (evs' := evs2) htail2 ht1post ht2post
                        (by simp only [BRel, bPhase, TCtl.next, hpcj, hpcj2] <;> exact Or.inl True.intro)
                        (by exact (List.pairwise_cons.mp hpair1).2)
                        (by exact (List.pairwise_cons.mp hpair2).2)
                        (by exact hmem1')
                        (by exact hmem2')
                    exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
                  · rw [rins2] at hem2
                    cases hem2
              | @done _ => cases hev'
              | @tick _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
              | @touch _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
              | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
              | @stop _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
              | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
              | @answer _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
              | @crash _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
              | @glitch _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        · rw [rins] at hem
          cases hem
      · exact couple_stop hiN (Thread.emit dm w hown hins hem hdm htail) h2 ht ht2 hrel
          hpair1 hmem2
  | @tick t p i evs hown htk hu htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
          (hmem1 _ List.mem_cons_self hiN) (head_min_of_pairwise hiN hpair1 hmem2)
        have hmem1' := mem_tail_map1 hmem1 hev' hpair1
        have hmem2' := mem_tail_map2 hmem2 hev' hpair2
        have ht1post := bInvD_tick ht hown htk
        cases h2 with
        | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
            obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
              p0_code_instr_cases t2.pc ins2 hins2
            · subst rins2
              cases hs2 with
              | const r2 v2 =>
                  have hph2 : bPhase t2 = 0 := by
                    simp only [bPhase, hown2, hpc2] <;> rfl
                  have ht2s : BInvD hw { ((t2.atJoin (M0.code p0).joinAt).put 0 0
                      (t2.atJoin (M0.code p0).joinAt).ctlLab).next with
                      owed := some (⟨.const 0 0, t2.view (.const 0 0),
                        t2.touchOf ((t2.atJoin (M0.code p0).joinAt).put 0 0
                          (t2.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                        hw.timingCell dm2, w2, false⟩ : Pending) } :=
                    bInvD_silent_const (bInvD_atJoin ht2 (M0.code p0).joinAt) hpc2 (hDom' _ dm2 hdm2)
                  have hpc2s : (((t2.atJoin (M0.code p0).joinAt).put 0 0
                      (t2.atJoin (M0.code p0).joinAt).ctlLab).next).pc = 4 := by
                    show t2.pc + 1 = 4
                    rw [hpc2]
                  cases htail2 with
                  | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                      cases hown3
                  | @tick t2s p2 i3 evs3 hown3 htk3 hu3 htail3 =>
                      have hev'' := hev'
                      simp only [List.cons.injEq] at hev'
                      obtain ⟨-, rfl⟩ := hev'
                      rw [hev'']
                      have ht2post := bInvD_tick ht2s hown3 htk3
                      have hpc2s'' : ({ ((t2.atJoin (M0.code p0).joinAt).put 0 0
                          (t2.atJoin (M0.code p0).joinAt).ctlLab).next with
                          owed := some (⟨.const 0 0, t2.view (.const 0 0),
                            t2.touchOf ((t2.atJoin (M0.code p0).joinAt).put 0 0
                              (t2.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                            hw.timingCell dm2, w2, false⟩ : Pending) }).pc = 4 := hpc2s
                      rcases bPhase_tick_pre ht hown htk with ⟨hph1, hpc1v⟩ | ⟨hph1, hpc1v⟩ | ⟨hph1, hpc1v⟩
                      · simp only [BRel, hph1, hph2] at hrel
                        rcases hrel with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
                        · cases h
                        · cases h
                        · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2,
                              hm1, hm2, hsub1, hsub2⟩ :=
                            ih (evs' := evs3) htail3 ht1post ht2post
                              (by
                                rcases bPhase_tick_post ht hown htk with ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ <;>
                                  rcases bPhase_tick_post ht2s hown3 htk3 with ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ <;>
                                  simp only [BRel, hp1, hp2] <;>
                                  first
                                    | exact True.intro
                                    | exact Or.inl True.intro
                                    | omega)
                              (by exact (List.pairwise_cons.mp hpair1).2)
                              (by exact (List.pairwise_cons.mp hpair2).2)
                              (by exact hmem1')
                              (by exact hmem2')
                          exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
                        · cases h
                        · cases h
                      · simp only [BRel, hph1, hph2] at hrel
                        rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
                      · simp only [BRel, hph1, hph2] at hrel
                        rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> cases h
                  | @done _ => cases hev'
                  | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                      cases hown3
                  | @touch _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
                  | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
                  | @stop _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
                  | @stopCrash _ _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
                  | @answer _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
                  | @crash _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
                  | @glitch _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
            · rw [rins2] at hs2
              cases hs2
            · subst rins2
              cases hs2 with
              | jump k =>
                  have hph2 : bPhase t2 = 6 := by
                    simp only [bPhase, hown2, hpc2] <;> rfl
                  have ht2j := bInvD_atJoin ht2 (M0.code p0).joinAt
                  have hpcj2 : (t2.atJoin (M0.code p0).joinAt).pc = 5 := hpc2
                  have ht2s : BInvD hw { { (t2.atJoin (M0.code p0).joinAt) with pc := 3 } with
                      owed := some (⟨.jump 3, t2.view (.jump 3),
                        t2.touchOf { (t2.atJoin (M0.code p0).joinAt) with pc := 3 } (.jump 3),
                        hw.timingCell dm2, w2, false⟩ : Pending) } :=
                    bInvD_silent_jump ht2j hpcj2 (hDom' _ dm2 hdm2)
                  cases htail2 with
                  | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                      cases hown3
                  | @tick t2s p2 i3 evs3 hown3 htk3 hu3 htail3 =>
                      have hev'' := hev'
                      simp only [List.cons.injEq] at hev'
                      obtain ⟨-, rfl⟩ := hev'
                      rw [hev'']
                      have ht2post := bInvD_tick ht2s hown3 htk3
                      have hpc2s'' : ({ { (t2.atJoin (M0.code p0).joinAt) with pc := 3 } with
                          owed := some (⟨.jump 3, t2.view (.jump 3),
                            t2.touchOf { (t2.atJoin (M0.code p0).joinAt) with pc := 3 } (.jump 3),
                            hw.timingCell dm2, w2, false⟩ : Pending) }).pc = 3 := rfl
                      rcases bPhase_tick_pre ht hown htk with ⟨hph1, hpc1v⟩ | ⟨hph1, hpc1v⟩ | ⟨hph1, hpc1v⟩
                      · simp only [BRel, hph1, hph2] at hrel
                        rcases hrel with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
                      · simp only [BRel, hph1, hph2] at hrel
                        rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
                      · simp only [BRel, hph1, hph2] at hrel
                        rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
                        · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2,
                              hm1, hm2, hsub1, hsub2⟩ :=
                            ih (evs' := evs3) htail3 ht1post ht2post
                              (by
                                rcases bPhase_tick_post ht hown htk with ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ <;>
                                  rcases bPhase_tick_post ht2s hown3 htk3 with ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ <;>
                                  simp only [BRel, hp1, hp2] <;>
                                  first
                                    | exact True.intro
                                    | exact Or.inl True.intro
                                    | omega)
                              (by exact (List.pairwise_cons.mp hpair1).2)
                              (by exact (List.pairwise_cons.mp hpair2).2)
                              (by exact hmem1')
                              (by exact hmem2')
                          exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
                        · cases h
                        · cases h
                        · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2,
                              hm1, hm2, hsub1, hsub2⟩ :=
                            ih (evs' := evs3) htail3 ht1post ht2post
                              (by
                                rcases bPhase_tick_post ht hown htk with ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ <;>
                                  rcases bPhase_tick_post ht2s hown3 htk3 with ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ <;>
                                  simp only [BRel, hp1, hp2] <;>
                                  first
                                    | exact True.intro
                                    | exact Or.inl True.intro
                                    | omega)
                              (by exact (List.pairwise_cons.mp hpair1).2)
                              (by exact (List.pairwise_cons.mp hpair2).2)
                              (by exact hmem1')
                              (by exact hmem2')
                          exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
                        · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2,
                              hm1, hm2, hsub1, hsub2⟩ :=
                            ih (evs' := evs3) htail3 ht1post ht2post
                              (by
                                rcases bPhase_tick_post ht hown htk with ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ <;>
                                  rcases bPhase_tick_post ht2s hown3 htk3 with ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ <;>
                                  simp only [BRel, hp1, hp2] <;>
                                  first
                                    | exact True.intro
                                    | exact Or.inl True.intro
                                    | omega)
                              (by exact (List.pairwise_cons.mp hpair1).2)
                              (by exact (List.pairwise_cons.mp hpair2).2)
                              (by exact hmem1')
                              (by exact hmem2')
                          exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
                  | @done _ => cases hev'
                  | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                      cases hown3
                  | @touch _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
                  | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
                  | @stop _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
                  | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
                  | @answer _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
                  | @crash _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
                  | @glitch _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @tick t2 p2 i2 evs2 hown2 htk2 hu2 htail2 =>
            have hev'' := hev'
            simp only [List.cons.injEq] at hev'
            obtain ⟨-, rfl⟩ := hev'
            rw [hev'']
            have ht2post := bInvD_tick ht2 hown2 htk2
            rcases bPhase_tick_pre ht hown htk with ⟨hph1, hpc1v⟩ | ⟨hph1, hpc1v⟩ | ⟨hph1, hpc1v⟩ <;>
              rcases bPhase_tick_pre ht2 hown2 htk2 with ⟨hph2, hpc2v⟩ | ⟨hph2, hpc2v⟩ | ⟨hph2, hpc2v⟩ <;>
              simp only [BRel, hph1, hph2] at hrel
            · rcases hrel with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
              · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1,
                    hm2, hsub1, hsub2⟩ :=
                  ih (evs' := evs2) htail2 ht1post ht2post
                    (by
                      rcases bPhase_tick_post ht hown htk with ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ <;>
                        rcases bPhase_tick_post ht2 hown2 htk2 with ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ <;>
                        simp only [BRel, hp1, hp2] <;>
                        first
                          | exact True.intro
                          | exact Or.inl True.intro
                          | omega)
                    (by exact (List.pairwise_cons.mp hpair1).2)
                    (by exact (List.pairwise_cons.mp hpair2).2)
                    (by exact hmem1')
                    (by exact hmem2')
                exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
              · cases h
              · cases h
              · cases h
              · cases h
            · rcases hrel with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | (cases h; done) | (exact absurd h (by rw [hph1]; decide)) | (exact absurd h (by rw [hph2]; decide))
            · rcases hrel with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> first | (cases h; done) | (exact absurd h (by rw [hph1]; decide)) | (exact absurd h (by rw [hph2]; decide))
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | (cases h; done) | (exact absurd h (by rw [hph1]; decide)) | (exact absurd h (by rw [hph2]; decide))
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
              · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1,
                    hm2, hsub1, hsub2⟩ :=
                  ih (evs' := evs2) htail2 ht1post ht2post
                    (by
                      rcases bPhase_tick_post ht hown htk with ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ <;>
                        rcases bPhase_tick_post ht2 hown2 htk2 with ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ <;>
                        simp only [BRel, hp1, hp2] <;>
                        first
                          | exact True.intro
                          | exact Or.inl True.intro
                          | omega)
                    (by exact (List.pairwise_cons.mp hpair1).2)
                    (by exact (List.pairwise_cons.mp hpair2).2)
                    (by exact hmem1')
                    (by exact hmem2')
                exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
              · cases h
              · cases h
              · cases h
              · cases h
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | (cases h; done) | (exact absurd h (by rw [hph1]; decide)) | (exact absurd h (by rw [hph2]; decide))
            · rcases hrel with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | (cases h; done) | (exact absurd h (by rw [hph1]; decide)) | (exact absurd h (by rw [hph2]; decide))
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> first | (cases h; done) | (exact absurd h (by rw [hph1]; decide)) | (exact absurd h (by rw [hph2]; decide))
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
              · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1,
                    hm2, hsub1, hsub2⟩ :=
                  ih (evs' := evs2) htail2 ht1post ht2post
                    (by
                      rcases bPhase_tick_post ht hown htk with ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ <;>
                        rcases bPhase_tick_post ht2 hown2 htk2 with ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ <;>
                        simp only [BRel, hp1, hp2] <;>
                        first
                          | exact True.intro
                          | exact Or.inl True.intro
                          | omega)
                    (by exact (List.pairwise_cons.mp hpair1).2)
                    (by exact (List.pairwise_cons.mp hpair2).2)
                    (by exact hmem1')
                    (by exact hmem2')
                exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
              · cases h
              · cases h
              · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1,
                    hm2, hsub1, hsub2⟩ :=
                  ih (evs' := evs2) htail2 ht1post ht2post
                    (by
                      rcases bPhase_tick_post ht hown htk with ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ <;>
                        rcases bPhase_tick_post ht2 hown2 htk2 with ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ <;>
                        simp only [BRel, hp1, hp2] <;>
                        first
                          | exact True.intro
                          | exact Or.inl True.intro
                          | omega)
                    (by exact (List.pairwise_cons.mp hpair1).2)
                    (by exact (List.pairwise_cons.mp hpair2).2)
                    (by exact hmem1')
                    (by exact hmem2')
                exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
              · cases h
        | @done _ => cases hev'
        | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
            simp only [List.cons.injEq, Prod.mk.injEq] at hev'
            obtain ⟨⟨-, rfl⟩, -⟩ := hev'
            cases hem2
        | @touch _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @stop _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @stopCrash _ _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @answer _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @crash _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @glitch _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
      · exact couple_stop hiN (Thread.tick hown htk hu htail) h2 ht ht2 hrel hpair1 hmem2
  | @touch t p i evs hown htk htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
          (hmem1 _ List.mem_cons_self hiN) (head_min_of_pairwise hiN hpair1 hmem2)
        have hmem1' := mem_tail_map1 hmem1 hev' hpair1
        have hmem2' := mem_tail_map2 hmem2 hev' hpair2
        have ht1post := bInvD_touch ht hown htk
        cases h2 with
        | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
            obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
              p0_code_instr_cases t2.pc ins2 hins2
            · subst rins2
              cases hs2 with
              | const r2 v2 =>
                  have hph2 : bPhase t2 = 0 := by
                    simp only [bPhase, hown2, hpc2] <;> rfl
                  rcases bPhase_touch_pre ht hown htk with ⟨hph1, -⟩ | ⟨hph1, -⟩ | ⟨hph1, -⟩ <;>
                    simp only [BRel, hph1, hph2] at hrel <;>
                    exact absurd hrel (by omega)
            · rw [rins2] at hs2
              cases hs2
            · subst rins2
              cases hs2 with
              | jump k =>
                  have hph2 : bPhase t2 = 6 := by
                    simp only [bPhase, hown2, hpc2] <;> rfl
                  rcases bPhase_touch_pre ht hown htk with ⟨hph1, -⟩ | ⟨hph1, -⟩ | ⟨hph1, -⟩ <;>
                    simp only [BRel, hph1, hph2] at hrel <;>
                    exact absurd hrel (by omega)
        | @touch t2 p2 i2 evs2 hown2 htk2 htail2 =>
            have hev'' := hev'
            simp only [List.cons.injEq] at hev'
            obtain ⟨-, rfl⟩ := hev'
            rw [hev'']
            have ht2post := bInvD_touch ht2 hown2 htk2
            rcases bPhase_touch_pre ht hown htk with ⟨hph1, hpc1v⟩ | ⟨hph1, hpc1v⟩ | ⟨hph1, hpc1v⟩ <;>
              rcases bPhase_touch_pre ht2 hown2 htk2 with ⟨hph2, hpc2v⟩ | ⟨hph2, hpc2v⟩ | ⟨hph2, hpc2v⟩ <;>
              simp only [BRel] at hrel
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
              · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1,
                      hm2, hsub1, hsub2⟩ :=
                  ih htail2 ht1post ht2post
                    (by
                      rcases bPhase_touch_post ht hown htk with ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ <;>
                        rcases bPhase_touch_post ht2 hown2 htk2 with ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ <;>
                        simp only [BRel, hp1, hp2] <;>
                        first
                          | exact Or.inl rfl
                          | exact True.intro
                          | exact Or.inl True.intro
                          | (rw [hpc2v] at hpc2'; exact absurd hpc2' (by decide))
                          | (rw [hpc1v] at hpc1'; exact absurd hpc1' (by decide)))
                    (by exact (List.pairwise_cons.mp hpair1).2)
                    (by exact (List.pairwise_cons.mp hpair2).2)
                    (by exact hmem1')
                    (by exact hmem2')
                exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2

              · exact absurd h (by rw [hph1]; decide)
              · exact absurd h (by rw [hph1]; decide)
              · exact absurd h (by rw [hph1]; decide)
              · exact absurd h (by rw [hph1]; decide)
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
                first
                  | exact absurd h (by rw [hph1, hph2]; decide)
                  | exact absurd h (by rw [hph1]; decide)
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
                first
                  | exact absurd h (by rw [hph1, hph2]; decide)
                  | exact absurd h (by rw [hph1]; decide)
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
                first
                  | exact absurd h (by rw [hph1, hph2]; decide)
                  | exact absurd h (by rw [hph1]; decide)
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
              · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1,
                      hm2, hsub1, hsub2⟩ :=
                  ih htail2 ht1post ht2post
                    (by
                      rcases bPhase_touch_post ht hown htk with ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ <;>
                        rcases bPhase_touch_post ht2 hown2 htk2 with ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ <;>
                        simp only [BRel, hp1, hp2] <;>
                        first
                          | exact Or.inl rfl
                          | exact True.intro
                          | exact Or.inl True.intro
                          | (rw [hpc2v] at hpc2'; exact absurd hpc2' (by decide))
                          | (rw [hpc1v] at hpc1'; exact absurd hpc1' (by decide)))
                    (by exact (List.pairwise_cons.mp hpair1).2)
                    (by exact (List.pairwise_cons.mp hpair2).2)
                    (by exact hmem1')
                    (by exact hmem2')
                exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2

              · exact absurd h (by rw [hph1]; decide)
              · exact absurd h (by rw [hph1]; decide)
              · exact absurd h (by rw [hph1]; decide)
              · exact absurd h (by rw [hph1]; decide)
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
                first
                  | exact absurd h (by rw [hph1, hph2]; decide)
                  | exact absurd h (by rw [hph1]; decide)
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
                first
                  | exact absurd h (by rw [hph1, hph2]; decide)
                  | exact absurd h (by rw [hph1]; decide)
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
                first
                  | exact absurd h (by rw [hph1, hph2]; decide)
                  | exact absurd h (by rw [hph1]; decide)
            · rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
              · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1,
                      hm2, hsub1, hsub2⟩ :=
                  ih htail2 ht1post ht2post
                    (by
                      rcases bPhase_touch_post ht hown htk with ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ | ⟨hp1, -, hpc1'⟩ <;>
                        rcases bPhase_touch_post ht2 hown2 htk2 with ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ | ⟨hp2, -, hpc2'⟩ <;>
                        simp only [BRel, hp1, hp2] <;>
                        first
                          | exact Or.inl rfl
                          | exact True.intro
                          | exact Or.inl True.intro
                          | (rw [hpc2v] at hpc2'; exact absurd hpc2' (by decide))
                          | (rw [hpc1v] at hpc1'; exact absurd hpc1' (by decide)))
                    (by exact (List.pairwise_cons.mp hpair1).2)
                    (by exact (List.pairwise_cons.mp hpair2).2)
                    (by exact hmem1')
                    (by exact hmem2')
                exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2

              · exact absurd h (by rw [hph1]; decide)
              · exact absurd h (by rw [hph1]; decide)
              · exact absurd h (by rw [hph1]; decide)
              · exact absurd h (by rw [hph1]; decide)
        | @done _ => cases hev'
        | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
            simp only [List.cons.injEq, Prod.mk.injEq] at hev'
            obtain ⟨⟨-, rfl⟩, -⟩ := hev'
            cases hem2
        | @tick _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @stop _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @stopCrash _ _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @answer _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @crash _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @glitch _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
      · exact couple_stop hiN (Thread.touch hown htk htail) h2 ht ht2 hrel hpair1 hmem2
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
          (hmem1 _ List.mem_cons_self hiN) (head_min_of_pairwise hiN hpair1 hmem2)
        have hmem1' := mem_tail_map1 hmem1 hev' hpair1
        have hmem2' := mem_tail_map2 hmem2 hev' hpair2
        cases h2 with
        | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
            obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
              p0_code_instr_cases t2.pc ins2 hins2
            · rw [rins2] at hs2
              cases hs2
            · cases htail2 with
              | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                  cases hown3
              | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                  cases hown3
              | @done _ => cases hev'
              | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                  cases hown3
              | @tick _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
              | @touch _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
              | @stop _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
              | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
              | @answer _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
              | @crash _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
              | @glitch _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @spec t2 i2 pc2 n2 w2 ds2 sc2 evs2 dm2 hown2 hdom2 hpcEq2 hn2 htr2 htail2 =>
            have hev'' := hev'
            simp only [List.cons.injEq] at hev'
            obtain ⟨-, rfl⟩ := hev'
            rw [hev'']
            rcases bPhase_none_pre ht hown with ⟨hph1, -⟩ | ⟨hph1, -⟩
            · rcases bPhase_none_pre ht2 hown2 with ⟨hph2, -⟩ | ⟨hph2, -⟩
              · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2, hsub1, hsub2⟩ :=
                  (by exact (List.pairwise_cons.mp hpair1).2)
                  (by exact (List.pairwise_cons.mp hpair2).2)
                  (by exact hmem1')
                  (by exact hmem2')
                exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
              · simp only [BRel, hph1, hph2] at hrel
                exact absurd hrel (by omega)
            · rcases bPhase_none_pre ht2 hown2 with ⟨hph2, -⟩ | ⟨hph2, -⟩
              · simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨-, h⟩ | ⟨h, -⟩
                · cases h
                · cases h
                · cases h
              · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2, hsub1, hsub2⟩ :=
                  (by exact (List.pairwise_cons.mp hpair1).2)
                  (by exact (List.pairwise_cons.mp hpair2).2)
                  (by exact hmem1')
                  (by exact hmem2')
                exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
        | @done _ => cases hev'
        | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
            simp only [List.cons.injEq, Prod.mk.injEq] at hev'
            obtain ⟨⟨-, rfl⟩, -⟩ := hev'
            cases hem2
        | @tick _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @touch _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @stop _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @answer _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @crash _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
        | @glitch _ _ _ _ _ _ _ _ _ => simp only [List.cons.injEq, Prod.mk.injEq] at hev'; cases hev'.1.2
      · exact couple_stop hiN (Thread.spec dm hown hdom hpcEq hn htr htail) h2 ht ht2 hrel
          hpair1 hmem2
  | @stop t i evs dm hown hins hdom htail =>
      obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
      obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @answer t i m evs htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
          (hmem1 _ List.mem_cons_self hiN) (head_min_of_pairwise hiN hpair1 hmem2)
        subst hev'
        have hmem1' := mem_tail_map1 hmem1 rfl hpair1
        have hmem2' := mem_tail_map2 hmem2 rfl hpair2
        cases h2 with
        | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
            obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
              p0_code_instr_cases t2.pc ins2 hins2
            · rw [rins2] at hs2
              cases hs2
            · subst rins2
              cases hs2 with
              | jump k =>
                  have hph2 : bPhase t2 = 1 := by
                    simp only [bPhase, hown2, hpc2] <;> rfl
                  have ht2j := bInvD_atJoin ht2 (M0.code p0).joinAt
                  have hpcj2 : (t2.atJoin (M0.code p0).joinAt).pc = 4 := hpc2
                  have ht2s : BInvD hw { { (t2.atJoin (M0.code p0).joinAt) with pc := 3 } with
                      owed := some (⟨.jump 3, t2.view (.jump 3),
                        t2.touchOf { (t2.atJoin (M0.code p0).joinAt) with pc := 3 } (.jump 3),
                        hw.timingCell dm2, w2, false⟩ : Pending) } :=
                    bInvD_silent_jump ht2j hpcj2 (hDom' _ dm2 hdm2)
                  cases htail2 with
                  | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                      cases hown3
                  | @answer t2s i3 m3 evs3 htail3 =>
                      simp only [BRel, hph2] at hrel
                      rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩
                      · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2,
                            hm1, hm2, hsub1, hsub2⟩ :=
                          ih htail3 ht ht2s
                            (by exact Or.inr (Or.inl ⟨h, rfl⟩))
                            (by exact (List.pairwise_cons.mp hpair1).2)
                            (by exact (List.pairwise_cons.mp hpair2).2)
                            (by exact hmem1')
                            (by exact hmem2')
                        exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
                      · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2,
                            hm1, hm2, hsub1, hsub2⟩ :=
                          ih htail3 ht ht2s
                            (by exact Or.inr (Or.inl ⟨h, rfl⟩))
                            (by exact (List.pairwise_cons.mp hpair1).2)
                            (by exact (List.pairwise_cons.mp hpair2).2)
                            (by exact hmem1')
                            (by exact hmem2')
                        exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
                      · obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2,
                            hm1, hm2, hsub1, hsub2⟩ :=
                          ih htail3 ht ht2s
                            (by exact Or.inl h)
                            (by exact (List.pairwise_cons.mp hpair1).2)
                            (by exact (List.pairwise_cons.mp hpair2).2)
                            (by exact hmem1')
                            (by exact hmem2')
                        exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
                  | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                      cases hown3
        | @answer t2 i2 m2 evs2 htail2 =>
            obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2, hsub1, hsub2⟩ :=
              (by exact (List.pairwise_cons.mp hpair1).2)
              (by exact (List.pairwise_cons.mp hpair2).2)
              (by exact hmem1')
              (by exact hmem2')
            exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
        | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
            cases hem2
      · exact couple_stop hiN (Thread.answer htail) h2 ht ht2 hrel hpair1 hmem2
  | @crash t i evs htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
          (hmem1 _ List.mem_cons_self hiN) (head_min_of_pairwise hiN hpair1 hmem2)
        subst hev'
        have hmem1' := mem_tail_map1 hmem1 rfl hpair1
        have hmem2' := mem_tail_map2 hmem2 rfl hpair2
        have hphinit : bPhase (TCtl.init (M0.code p0) 0) = 0 := by
          simp only [bPhase, show (TCtl.init (M0.code p0) 0).pc = 3 from p0_code_entry 0] <;>
            rfl
        cases h2 with
        | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
            obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
              p0_code_instr_cases t2.pc ins2 hins2
            · rw [rins2] at hs2
              cases hs2
            · subst rins2
              cases hs2 with
              | jump k =>
                  cases htail2 with
                  | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                      cases hown3
                  | @crash t2s i3 evs3 htail3 =>
                      obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1,
                          hm2, hsub1, hsub2⟩ :=
                        ih htail3 (bInvD_init hw 0) (bInvD_init hw 0)
                          (by simp only [BRel, hphinit]; exact Or.inl True.intro)
                          (by exact (List.pairwise_cons.mp hpair1).2)
                          (by exact (List.pairwise_cons.mp hpair2).2)
                          (by exact hmem1')
                          (by exact hmem2')
                      exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
                  | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                      cases hown3
        | @crash t2 i2 evs2 htail2 =>
            obtain ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2, hsub1, hsub2⟩ :=
              ih htail2 (bInvD_init hw 0) (bInvD_init hw 0)
                (by simp only [BRel, hphinit]; exact Or.inl True.intro)
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2
                hmem1' hmem2'
            exact couple_lift hiN hth1 hth2 hB1 hB2 hrel' hb1 hb2 hm1 hm2 hsub1 hsub2
        | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
            cases hem2
      · exact couple_stop hiN (Thread.crash htail) h2 ht ht2 hrel hpair1 hmem2
  | @glitch t i r v h evs hg hown _ ih =>
      rw [hc] at hg
      cases hg

end Gabbro.Core.Goal
