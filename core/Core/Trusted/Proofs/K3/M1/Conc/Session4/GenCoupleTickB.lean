module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenCoupleDefB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  The tick case of the coupling of thread derivations over B for the
  generalised session body (assignment K3-W5 r6, the tick case of
  `thread_couple` in `F1/FamB3/CoupleThreadB`): below the bound, two
  derivations consuming the same tick event advance together; a silent step
  of the second derivation before its tick is peeked (only the matching
  silent instruction is phase-related), and at or after the bound the
  coupled derivations stop.
-/

/-- Tick case of the coupling: consuming a common tick event below the bound
    on both sides, or stopping at the bound. -/
theorem couple_tick_sessGen {C : Code} {outFirst : Bool}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = 1 ∧ i = (if outFirst then .send 0 2 0 0 false none else .ask 0)) ∨
      (pc = 2 ∧ i = .take 1 0) ∨ (pc = 3 ∧ i = .msgPayload 2 1) ∨
      (pc = 4 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 5 ∧ i = .jump 2))
    {hw : Hw} (hc : hw.cpuFaults = false) {z z' : Execution} {N : Nat}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0) (hDom' : ∀ i d, z'.DomainAt 0 i d → d = 0)
    (hNoRecv : ∀ j c m, z.event j ≠ some (.recv c m))
    (hNoRecv' : ∀ j c m, z'.event j ≠ some (.recv c m))
    {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)}
    (ht : SessGenBInvD outFirst hw t) (hown : t.owed = some p) (htk : p.ticked = false)
    (hu : z.uarchAt i p.cell = p.w)
    (htail : Thread z C hw 0 { t with owed := some { p with ticked := true } } evs)
    (ih : SessGenCoupleFrom z z' C hw outFirst N
      { t with owed := some { p with ticked := true } } evs)
    {t2 : TCtl} {evs' : List (Nat × Ev)} (h2 : Thread z' C hw 0 t2 evs')
    (ht2 : SessGenBInvD outFirst hw t2) (hrel : SessGenBRel t t2)
    (hpair1 : ((i, .tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs).Pairwise
      (fun p q => p.1 < q.1))
    (hpair2 : evs'.Pairwise (fun p q => p.1 < q.1))
    (hmem1 : ∀ q ∈ (i, .tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs,
      q.1 < N → q ∈ evs')
    (hmem2 : ∀ q ∈ evs',
      q.1 < N → q ∈ (i, .tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs) :
    ∃ th th2 eh eh', Thread z C hw 0 th eh ∧ Thread z' C hw 0 th2 eh' ∧
      SessGenBInvD outFirst hw th ∧ SessGenBInvD outFirst hw th2 ∧ SessGenBRel th th2 ∧
      (∀ p ∈ eh, N ≤ p.1) ∧ (∀ p ∈ eh', N ≤ p.1) ∧
      (∀ q ∈ (i, .tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs,
        N ≤ q.1 → q ∈ eh) ∧ (∀ p ∈ evs', N ≤ p.1 → p ∈ eh') ∧
      List.Sublist eh ((i, .tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs) ∧
      List.Sublist eh' evs' := by
  have hInstr6 : ∀ pc i, C.instr pc = some i →
      (pc = 1 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 1 ∧ i = .ask 0) ∨
      (pc = 2 ∧ i = .take 1 0) ∨ (pc = 3 ∧ i = .msgPayload 2 1) ∨
      (pc = 4 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 5 ∧ i = .jump 2) :=
    fun pc i h => instrCases_sessGen_six hInstr h
  by_cases hiN : i < N
  · obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
      (hmem1 _ List.mem_cons_self hiN) (head_min_of_pairwise hiN hpair1 hmem2)
    have hmem1' := mem_tail_map1 hmem1 hev' hpair1
    have hmem2' := mem_tail_map2 hmem2 hev' hpair2
    have ht1post := sessGenBInvD_tick ht hown htk
    rcases sessGenPhase_tick_pair ht hown htk with ⟨hph1, hph1post⟩ | ⟨hph1, hph1post⟩ |
      ⟨hph1, hph1post⟩ | ⟨hph1, hph1post⟩ | ⟨hph1, hph1post⟩
    · cases h2 with
      | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
          obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
            ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr6 t2.pc ins2 hins2
          · rw [rins2] at hs2
            cases hs2
          · rw [rins2] at hs2
            cases hs2
          · have hph2 : sessGenPhase t2 = 2 := by simp only [sessGenPhase, hown2, hpc2]
            simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · have hph2 : sessGenPhase t2 = 3 := by simp only [sessGenPhase, hown2, hpc2]
            simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · rw [rins2] at hs2
            cases hs2
          · have hph2 : sessGenPhase t2 = 5 := by simp only [sessGenPhase, hown2, hpc2]
            simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
      | @tick t2 p2 i2 evs2 hown2 htk2 hu2 htail2 =>
          have hev'' := hev'
          simp only [List.cons.injEq] at hev'
          obtain ⟨-, rfl⟩ := hev'
          rw [hev'']
          have ht2post := sessGenBInvD_tick ht2 hown2 htk2
          rcases sessGenPhase_tick_pair ht2 hown2 htk2 with ⟨hph2, hph2post⟩ |
            ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩
          · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht1post ht2post (Or.inl (hph1post.trans hph2post.symm))
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
            exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
      | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
          simp only [List.cons.injEq, Prod.mk.injEq] at hev'
          obtain ⟨⟨-, rfl⟩, -⟩ := hev'
          cases hem2
      | @done _ => cases hev'
      | @touch _ _ _ _ _ _ _ => cases hev'
      | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hev'
      | @stop _ _ _ _ _ _ _ _ => cases hev'
      | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
      | @answer _ _ _ _ _ => cases hev'
      | @crash _ _ _ _ => cases hev'
      | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
    · cases h2 with
      | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
          obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
            ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr6 t2.pc ins2 hins2
          · rw [rins2] at hs2
            cases hs2
          · rw [rins2] at hs2
            cases hs2
          · subst rins2
            cases hs2 with
            | take m2 q2 j2 msg2 hev2 _ _ _ =>
                exact (hNoRecv' j2 0 msg2 hev2).elim
            | takeNone m2 q2 _ =>
                have ht2j := sessGenBInvD_atJoin ht2 C.joinAt
                have hpcj2 : (t2.atJoin C.joinAt).pc = 2 := hpc2
                have ht2s : SessGenBInvD outFirst hw { sessPostTake (t2.atJoin C.joinAt) with
                      owed := some (⟨.take 1 0, (t2.atJoin C.joinAt).view (.take 1 0),
                        (t2.atJoin C.joinAt).touchOf (sessPostTake (t2.atJoin C.joinAt))
                          (.take 1 0), hw.timingCell dm2, w2, false⟩ : Pending) } :=
                    sessGenBInvD_silent_take ht2j hpcj2 (hDom' _ dm2 hdm2)
                have hph2s : sessGenPhase { sessPostTake (t2.atJoin C.joinAt) with
                      owed := some (⟨.take 1 0, (t2.atJoin C.joinAt).view (.take 1 0),
                        (t2.atJoin C.joinAt).touchOf (sessPostTake (t2.atJoin C.joinAt))
                          (.take 1 0), hw.timingCell dm2, w2, false⟩ : Pending) } = 12 := by
                  simp only [sessPostTake, sessGenPhase, hpcj2]
                cases htail2 with
                | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                    cases hown3
                | @tick t2s p3 i3 evs3 hown3 htk3 hu3 htail3 =>
                    have hev'' := hev'
                    simp only [List.cons.injEq] at hev'
                    obtain ⟨-, rfl⟩ := hev'
                    rw [hev'']
                    have ht2post := sessGenBInvD_tick ht2s hown3 htk3
                    rcases sessGenPhase_tick_pair ht2s hown3 htk3 with ⟨hph2, hph2post⟩ |
                      ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ |
                      ⟨hph2, hph2post⟩
                    · exact absurd (hph2.symm.trans hph2s) (by omega)
                    · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                        hs1, hs2⟩ :=
                        ih htail3 ht1post ht2post (Or.inl (hph1post.trans hph2post.symm))
                          (List.pairwise_cons.mp hpair1).2
                          (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                      exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
                    · exact absurd (hph2.symm.trans hph2s) (by omega)
                    · exact absurd (hph2.symm.trans hph2s) (by omega)
                    · exact absurd (hph2.symm.trans hph2s) (by omega)
                | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                    cases hown3
                | @touch t2s p3 i3 evs3 hown3 htk3 _ =>
                    have hfalse : p3.ticked = false := rfl
                    rw [hfalse] at htk3
                    cases htk3
                | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                    cases hown3
                | @done _ => cases hev'
                | @stop _ _ _ _ _ _ _ _ => cases hev'
                | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
                | @answer _ _ _ _ _ => cases hev'
                | @crash _ _ _ _ => cases hev'
                | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
          · have hph2 : sessGenPhase t2 = 3 := by simp only [sessGenPhase, hown2, hpc2]
            simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · rw [rins2] at hs2
            cases hs2
          · have hph2 : sessGenPhase t2 = 5 := by simp only [sessGenPhase, hown2, hpc2]
            simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
      | @tick t2 p2 i2 evs2 hown2 htk2 hu2 htail2 =>
          have hev'' := hev'
          simp only [List.cons.injEq] at hev'
          obtain ⟨-, rfl⟩ := hev'
          rw [hev'']
          have ht2post := sessGenBInvD_tick ht2 hown2 htk2
          rcases sessGenPhase_tick_pair ht2 hown2 htk2 with ⟨hph2, hph2post⟩ |
            ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht1post ht2post (Or.inl (hph1post.trans hph2post.symm))
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
            exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
      | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
          simp only [List.cons.injEq, Prod.mk.injEq] at hev'
          obtain ⟨⟨-, rfl⟩, -⟩ := hev'
          cases hem2
      | @done _ => cases hev'
      | @touch _ _ _ _ _ _ _ => cases hev'
      | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hev'
      | @stop _ _ _ _ _ _ _ _ => cases hev'
      | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
      | @answer _ _ _ _ _ => cases hev'
      | @crash _ _ _ _ => cases hev'
      | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
    · cases h2 with
      | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
          obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
            ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr6 t2.pc ins2 hins2
          · rw [rins2] at hs2
            cases hs2
          · rw [rins2] at hs2
            cases hs2
          · have hph2 : sessGenPhase t2 = 2 := by simp only [sessGenPhase, hown2, hpc2]
            simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · subst rins2
            cases hs2 with
            | msgPayload r2 m2 =>
                have ht2j := sessGenBInvD_atJoin ht2 C.joinAt
                have hpcj2 : (t2.atJoin C.joinAt).pc = 3 := hpc2
                have ht2s : SessGenBInvD outFirst hw { sessPostMsgPayload (t2.atJoin C.joinAt) with
                      owed := some (⟨.msgPayload 2 1,
                        (t2.atJoin C.joinAt).view (.msgPayload 2 1),
                        (t2.atJoin C.joinAt).touchOf (sessPostMsgPayload (t2.atJoin C.joinAt))
                          (.msgPayload 2 1), hw.timingCell dm2, w2, false⟩ : Pending) } :=
                    sessGenBInvD_silent_msgPayload ht2j hpcj2 (hDom' _ dm2 hdm2)
                have hph2s : sessGenPhase { sessPostMsgPayload (t2.atJoin C.joinAt) with
                      owed := some (⟨.msgPayload 2 1,
                        (t2.atJoin C.joinAt).view (.msgPayload 2 1),
                        (t2.atJoin C.joinAt).touchOf (sessPostMsgPayload (t2.atJoin C.joinAt))
                          (.msgPayload 2 1), hw.timingCell dm2, w2, false⟩ : Pending) } = 14 := by
                  simp only [sessPostMsgPayload, TCtl.next, TCtl.put, sessGenPhase, hpcj2]
                cases htail2 with
                | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                    cases hown3
                | @tick t2s p3 i3 evs3 hown3 htk3 hu3 htail3 =>
                    have hev'' := hev'
                    simp only [List.cons.injEq] at hev'
                    obtain ⟨-, rfl⟩ := hev'
                    rw [hev'']
                    have ht2post := sessGenBInvD_tick ht2s hown3 htk3
                    rcases sessGenPhase_tick_pair ht2s hown3 htk3 with ⟨hph2, hph2post⟩ |
                      ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ |
                      ⟨hph2, hph2post⟩
                    · exact absurd (hph2.symm.trans hph2s) (by omega)
                    · exact absurd (hph2.symm.trans hph2s) (by omega)
                    · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                        hs1, hs2⟩ :=
                        ih htail3 ht1post ht2post (Or.inl (hph1post.trans hph2post.symm))
                          (List.pairwise_cons.mp hpair1).2
                          (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                      exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
                    · exact absurd (hph2.symm.trans hph2s) (by omega)
                    · exact absurd (hph2.symm.trans hph2s) (by omega)
                | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                    cases hown3
                | @touch t2s p3 i3 evs3 hown3 htk3 _ =>
                    have hfalse : p3.ticked = false := rfl
                    rw [hfalse] at htk3
                    cases htk3
                | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                    cases hown3
                | @done _ => cases hev'
                | @stop _ _ _ _ _ _ _ _ => cases hev'
                | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
                | @answer _ _ _ _ _ => cases hev'
                | @crash _ _ _ _ => cases hev'
                | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
          · rw [rins2] at hs2
            cases hs2
          · have hph2 : sessGenPhase t2 = 5 := by simp only [sessGenPhase, hown2, hpc2]
            simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
      | @tick t2 p2 i2 evs2 hown2 htk2 hu2 htail2 =>
          have hev'' := hev'
          simp only [List.cons.injEq] at hev'
          obtain ⟨-, rfl⟩ := hev'
          rw [hev'']
          have ht2post := sessGenBInvD_tick ht2 hown2 htk2
          rcases sessGenPhase_tick_pair ht2 hown2 htk2 with ⟨hph2, hph2post⟩ |
            ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht1post ht2post (Or.inl (hph1post.trans hph2post.symm))
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
            exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
      | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
          simp only [List.cons.injEq, Prod.mk.injEq] at hev'
          obtain ⟨⟨-, rfl⟩, -⟩ := hev'
          cases hem2
      | @done _ => cases hev'
      | @touch _ _ _ _ _ _ _ => cases hev'
      | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hev'
      | @stop _ _ _ _ _ _ _ _ => cases hev'
      | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
      | @answer _ _ _ _ _ => cases hev'
      | @crash _ _ _ _ => cases hev'
      | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
    · cases h2 with
      | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
          obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
            ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr6 t2.pc ins2 hins2
          · rw [rins2] at hs2
            cases hs2
          · rw [rins2] at hs2
            cases hs2
          · have hph2 : sessGenPhase t2 = 2 := by simp only [sessGenPhase, hown2, hpc2]
            simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · have hph2 : sessGenPhase t2 = 3 := by simp only [sessGenPhase, hown2, hpc2]
            simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · rw [rins2] at hs2
            cases hs2
          · have hph2 : sessGenPhase t2 = 5 := by simp only [sessGenPhase, hown2, hpc2]
            simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
      | @tick t2 p2 i2 evs2 hown2 htk2 hu2 htail2 =>
          have hev'' := hev'
          simp only [List.cons.injEq] at hev'
          obtain ⟨-, rfl⟩ := hev'
          rw [hev'']
          have ht2post := sessGenBInvD_tick ht2 hown2 htk2
          rcases sessGenPhase_tick_pair ht2 hown2 htk2 with ⟨hph2, hph2post⟩ |
            ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht1post ht2post (Or.inl (hph1post.trans hph2post.symm))
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
            exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
      | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
          simp only [List.cons.injEq, Prod.mk.injEq] at hev'
          obtain ⟨⟨-, rfl⟩, -⟩ := hev'
          cases hem2
      | @done _ => cases hev'
      | @touch _ _ _ _ _ _ _ => cases hev'
      | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hev'
      | @stop _ _ _ _ _ _ _ _ => cases hev'
      | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
      | @answer _ _ _ _ _ => cases hev'
      | @crash _ _ _ _ => cases hev'
      | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
    · cases h2 with
      | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
          obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
            ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr6 t2.pc ins2 hins2
          · rw [rins2] at hs2
            cases hs2
          · rw [rins2] at hs2
            cases hs2
          · have hph2 : sessGenPhase t2 = 2 := by simp only [sessGenPhase, hown2, hpc2]
            simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · have hph2 : sessGenPhase t2 = 3 := by simp only [sessGenPhase, hown2, hpc2]
            simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · rw [rins2] at hs2
            cases hs2
          · subst rins2
            cases hs2 with
            | jump k2 =>
                have ht2j := sessGenBInvD_atJoin ht2 C.joinAt
                have hpcj2 : (t2.atJoin C.joinAt).pc = 5 := hpc2
                have ht2s : SessGenBInvD outFirst hw { { (t2.atJoin C.joinAt) with pc := 2 } with
                      owed := some (⟨.jump 2, (t2.atJoin C.joinAt).view (.jump 2),
                        (t2.atJoin C.joinAt).touchOf { (t2.atJoin C.joinAt) with pc := 2 }
                          (.jump 2), hw.timingCell dm2, w2, false⟩ : Pending) } :=
                    sessGenBInvD_silent_jump ht2j hpcj2 (hDom' _ dm2 hdm2)
                have hph2s : sessGenPhase { { (t2.atJoin C.joinAt) with pc := 2 } with
                      owed := some (⟨.jump 2, (t2.atJoin C.joinAt).view (.jump 2),
                        (t2.atJoin C.joinAt).touchOf { (t2.atJoin C.joinAt) with pc := 2 }
                          (.jump 2), hw.timingCell dm2, w2, false⟩ : Pending) } = 18 := by
                  simp only [sessGenPhase]
                cases htail2 with
                | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                    cases hown3
                | @tick t2s p3 i3 evs3 hown3 htk3 hu3 htail3 =>
                    have hev'' := hev'
                    simp only [List.cons.injEq] at hev'
                    obtain ⟨-, rfl⟩ := hev'
                    rw [hev'']
                    have ht2post := sessGenBInvD_tick ht2s hown3 htk3
                    rcases sessGenPhase_tick_pair ht2s hown3 htk3 with ⟨hph2, hph2post⟩ |
                      ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ |
                      ⟨hph2, hph2post⟩
                    · exact absurd (hph2.symm.trans hph2s) (by omega)
                    · exact absurd (hph2.symm.trans hph2s) (by omega)
                    · exact absurd (hph2.symm.trans hph2s) (by omega)
                    · exact absurd (hph2.symm.trans hph2s) (by omega)
                    · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                        hs1, hs2⟩ :=
                        ih htail3 ht1post ht2post (Or.inl (hph1post.trans hph2post.symm))
                          (List.pairwise_cons.mp hpair1).2
                          (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                      exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
                | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                    cases hown3
                | @touch t2s p3 i3 evs3 hown3 htk3 _ =>
                    have hfalse : p3.ticked = false := rfl
                    rw [hfalse] at htk3
                    cases htk3
                | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                    cases hown3
                | @done _ => cases hev'
                | @stop _ _ _ _ _ _ _ _ => cases hev'
                | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
                | @answer _ _ _ _ _ => cases hev'
                | @crash _ _ _ _ => cases hev'
                | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
      | @tick t2 p2 i2 evs2 hown2 htk2 hu2 htail2 =>
          have hev'' := hev'
          simp only [List.cons.injEq] at hev'
          obtain ⟨-, rfl⟩ := hev'
          rw [hev'']
          have ht2post := sessGenBInvD_tick ht2 hown2 htk2
          rcases sessGenPhase_tick_pair ht2 hown2 htk2 with ⟨hph2, hph2post⟩ |
            ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩ | ⟨hph2, hph2post⟩
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht1post ht2post (Or.inl (hph1post.trans hph2post.symm))
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
            exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
      | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
          simp only [List.cons.injEq, Prod.mk.injEq] at hev'
          obtain ⟨⟨-, rfl⟩, -⟩ := hev'
          cases hem2
      | @done _ => cases hev'
      | @touch _ _ _ _ _ _ _ => cases hev'
      | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hev'
      | @stop _ _ _ _ _ _ _ _ => cases hev'
      | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
      | @answer _ _ _ _ _ => cases hev'
      | @crash _ _ _ _ => cases hev'
      | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
  · exact couple_stop_sessGen hiN (Thread.tick hown htk hu htail) h2 ht ht2 hrel hpair1 hmem2

end Gabbro.Core.Goal.M1.Session4
