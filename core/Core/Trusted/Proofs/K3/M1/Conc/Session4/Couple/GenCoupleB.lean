module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.Couple.GenCoupleMiscB
public import Core.Trusted.Proofs.K3.M1.Conc.Session4.Couple.GenCoupleSpecB
public import Core.Trusted.Proofs.K3.M1.Conc.Session4.Couple.GenCoupleTouchB
public import Core.Trusted.Proofs.K3.M1.Conc.Session4.Couple.GenCoupleTickB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  Coupling of thread derivations over B for the generalised session body
  (`thread_couple_sessGen`, the `F1/FamB3` pattern of `thread_couple`): two
  derivations from phase-related strengthened-invariant controls, whose
  event lists agree below `N`, advance together to the first event at or
  after `N`, staying phase-related throughout. The tick, touch, transient,
  answer and crash cases are the lemmas of `GenCoupleTickB`,
  `GenCoupleTouchB`, `GenCoupleSpecB` and `GenCoupleMiscB`; the silent steps
  are the slack of `SessGenBRel`.
-/

/-- Two thread derivations at context `0` of the generalised session body
    from phase-related controls, agreeing below `N`, advance together to the
    first event at or after `N`, staying related; remaining events at or
    after `N` of either derivation are still present afterwards. -/
theorem thread_couple_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {hw : Hw} (hc : hw.cpuFaults = false)
    {z z' : Execution} {N : Nat}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0) (hDom' : ∀ i d, z'.DomainAt 0 i d → d = 0)
    (hNoRecv : ∀ j c m, z.event j ≠ some (.recv c m))
    (hNoRecv' : ∀ j c m, z'.event j ≠ some (.recv c m)) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread z (M.code txt) hw 0 t evs →
      SessGenCoupleFrom z z' (M.code txt) hw outFirst N t evs := by
  intro t evs h1
  induction h1 with
  | @done t =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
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
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
        F.instrCases t.pc ins hins
      · by_cases ho : outFirst = true
        · subst ho
          simp only [↓reduceIte] at rins
          rw [rins] at hs
          cases hs
        · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
          subst hf
          have rins' : ins = .ask 0 := rins
          rw [rins'] at hs
          cases hs
      · subst rins
        cases hs with
        | take m q j msg hev _ _ _ =>
            exact (hNoRecv j 0 msg hev).elim
        | takeNone m q _ =>
            have htj := sessGenBInvD_atJoin ht (M.code txt).joinAt
            have hpcj : (t.atJoin (M.code txt).joinAt).pc = 2 := hpc1
            have htpost : SessGenBInvD outFirst hw
                { sessPostTake (t.atJoin (M.code txt).joinAt) with
                  owed := some (⟨.take 1 0, (t.atJoin (M.code txt).joinAt).view (.take 1 0),
                    (t.atJoin (M.code txt).joinAt).touchOf
                      (sessPostTake (t.atJoin (M.code txt).joinAt)) (.take 1 0),
                    hw.timingCell dm, w, false⟩ : Pending) } :=
              sessGenBInvD_silent_take htj hpcj (hDom _ dm hdm)
            have hph1 : sessGenPhase t = 2 := by simp only [sessGenPhase, hown, hpc1]
            have hph1post : sessGenPhase { sessPostTake (t.atJoin (M.code txt).joinAt) with
                  owed := some (⟨.take 1 0, (t.atJoin (M.code txt).joinAt).view (.take 1 0),
                    (t.atJoin (M.code txt).joinAt).touchOf
                      (sessPostTake (t.atJoin (M.code txt).joinAt)) (.take 1 0),
                    hw.timingCell dm, w, false⟩ : Pending) } = 12 := by
              simp only [sessPostTake, sessGenPhase, hpcj]
            simp only [SessGenBRel, hph1] at hrel
            rcases hrel with h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
            · exact ih h2 htpost ht2 (Or.inr (Or.inr (Or.inl ⟨hph1post, h.symm⟩)))
                hpair1 hpair2 hmem1 hmem2
            · exact ih h2 htpost ht2 (Or.inl (hph1post.trans h.symm)) hpair1 hpair2 hmem1 hmem2
            · exact absurd h (by omega)
            · exact absurd h (by omega)
            · exact absurd h (by omega)
            · exact absurd h (by omega)
            · exact absurd h (by omega)
      · subst rins
        cases hs with
        | msgPayload r m =>
            have htj := sessGenBInvD_atJoin ht (M.code txt).joinAt
            have hpcj : (t.atJoin (M.code txt).joinAt).pc = 3 := hpc1
            have htpost : SessGenBInvD outFirst hw
                { sessPostMsgPayload (t.atJoin (M.code txt).joinAt) with
                  owed := some (⟨.msgPayload 2 1,
                    (t.atJoin (M.code txt).joinAt).view (.msgPayload 2 1),
                    (t.atJoin (M.code txt).joinAt).touchOf
                      (sessPostMsgPayload (t.atJoin (M.code txt).joinAt)) (.msgPayload 2 1),
                    hw.timingCell dm, w, false⟩ : Pending) } :=
              sessGenBInvD_silent_msgPayload htj hpcj (hDom _ dm hdm)
            have hph1 : sessGenPhase t = 3 := by simp only [sessGenPhase, hown, hpc1]
            have hph1post : sessGenPhase { sessPostMsgPayload (t.atJoin (M.code txt).joinAt)
                with owed := some (⟨.msgPayload 2 1,
                    (t.atJoin (M.code txt).joinAt).view (.msgPayload 2 1),
                    (t.atJoin (M.code txt).joinAt).touchOf
                      (sessPostMsgPayload (t.atJoin (M.code txt).joinAt)) (.msgPayload 2 1),
                    hw.timingCell dm, w, false⟩ : Pending) } = 14 := by
              simp only [sessPostMsgPayload, TCtl.next, TCtl.put, sessGenPhase, hpcj]
            simp only [SessGenBRel, hph1] at hrel
            rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
            · exact ih h2 htpost ht2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hph1post, h.symm⟩)))))
                hpair1 hpair2 hmem1 hmem2
            · exact absurd h (by omega)
            · exact absurd h (by omega)
            · exact ih h2 htpost ht2 (Or.inl (hph1post.trans h.symm)) hpair1 hpair2 hmem1 hmem2
            · exact absurd h (by omega)
            · exact absurd h (by omega)
            · exact absurd h (by omega)
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
            have htj := sessGenBInvD_atJoin ht (M.code txt).joinAt
            have hpcj : (t.atJoin (M.code txt).joinAt).pc = 5 := hpc1
            have htpost : SessGenBInvD outFirst hw
                { { (t.atJoin (M.code txt).joinAt) with pc := 2 } with
                  owed := some (⟨.jump 2, (t.atJoin (M.code txt).joinAt).view (.jump 2),
                    (t.atJoin (M.code txt).joinAt).touchOf
                      { (t.atJoin (M.code txt).joinAt) with pc := 2 } (.jump 2),
                    hw.timingCell dm, w, false⟩ : Pending) } :=
              sessGenBInvD_silent_jump htj hpcj (hDom _ dm hdm)
            have hph1 : sessGenPhase t = 5 := by simp only [sessGenPhase, hown, hpc1]
            have hph1post : sessGenPhase { { (t.atJoin (M.code txt).joinAt) with pc := 2 } with
                  owed := some (⟨.jump 2, (t.atJoin (M.code txt).joinAt).view (.jump 2),
                    (t.atJoin (M.code txt).joinAt).touchOf
                      { (t.atJoin (M.code txt).joinAt) with pc := 2 } (.jump 2),
                    hw.timingCell dm, w, false⟩ : Pending) } = 18 := by
              simp only [sessGenPhase]
            simp only [SessGenBRel, hph1] at hrel
            rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
            · exact ih h2 htpost ht2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hph1post, h.symm⟩)))))) hpair1 hpair2 hmem1 hmem2
            · exact absurd h (by omega)
            · exact absurd h (by omega)
            · exact absurd h (by omega)
            · exact absurd h (by omega)
            · exact ih h2 htpost ht2 (Or.inl (hph1post.trans h.symm)) hpair1 hpair2 hmem1 hmem2
            · exact absurd h (by omega)
  | @emit t t' ins i e evs dm w hown hins hem hdm htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
          (hmem1 _ List.mem_cons_self hiN) (head_min_of_pairwise hiN hpair1 hmem2)
        have hmem1' := mem_tail_map1 hmem1 hev' hpair1
        have hmem2' := mem_tail_map2 hmem2 hev' hpair2
        obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
          F.instrCases t.pc ins hins
        · by_cases ho : outFirst = true
          · subst ho
            simp only [↓reduceIte] at rins
            subst rins
            cases hem with
            | send q p label channel released auth ai hAuth =>
                have htj := sessGenBInvD_atJoin ht (M.code txt).joinAt
                have hpcj : (t.atJoin (M.code txt).joinAt).pc = 1 := hpc1
                have ht1post := sessGenBInvD_emit_sendHead (w := w) rfl htj hpcj (hDom i dm hdm)
                cases h2 with
                | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
                    obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
                      ⟨hpc2, rins2⟩) := F.instrCases t2.pc ins2 hins2
                    · simp only [↓reduceIte] at rins2
                      rw [rins2] at hs2
                      cases hs2
                    · have hph1 : sessGenPhase t = 1 := by simp only [sessGenPhase, hown, hpc1]
                      have hph2 : sessGenPhase t2 = 2 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                    · have hph1 : sessGenPhase t = 1 := by simp only [sessGenPhase, hown, hpc1]
                      have hph2 : sessGenPhase t2 = 3 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                    · rw [rins2] at hs2
                      cases hs2
                    · have hph1 : sessGenPhase t = 1 := by simp only [sessGenPhase, hown, hpc1]
                      have hph2 : sessGenPhase t2 = 5 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
                    have hev'' := hev'
                    simp only [List.cons.injEq] at hev'
                    obtain ⟨-, rfl⟩ := hev'
                    rw [hev'']
                    have hph1 : sessGenPhase t = 1 := by simp only [sessGenPhase, hown, hpc1]
                    obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
                      ⟨hpc2, rins2⟩) := F.instrCases t2.pc ins2 hins2
                    · simp only [↓reduceIte] at rins2
                      subst rins2
                      cases hem2 with
                      | send q2 p2 label2 channel2 released2 auth2 ai2 hAuth2 =>
                          have htj2 := sessGenBInvD_atJoin ht2 (M.code txt).joinAt
                          have hpcj2 : (t2.atJoin (M.code txt).joinAt).pc = 1 := hpc2
                          have ht2post := sessGenBInvD_emit_sendHead (w := w2) rfl htj2 hpcj2
                            (hDom' _ dm2 hdm2)
                          obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                            hs1, hs2⟩ :=
                            ih htail2 ht1post ht2post
                              (Or.inl (by simp only [sessGenPhase, TCtl.next, hpcj, hpcj2]))
                              (List.pairwise_cons.mp hpair1).2
                              (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                          exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
                    · have hph2 : sessGenPhase t2 = 2 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                    · have hph2 : sessGenPhase t2 = 3 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                    · have hph2 : sessGenPhase t2 = 4 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                    · have hph2 : sessGenPhase t2 = 5 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                | @done _ => cases hev'
                | @tick _ _ _ _ _ _ _ _ => cases hev'
                | @touch _ _ _ _ _ _ _ => cases hev'
                | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hev'
                | @stop _ _ _ _ _ _ _ _ => cases hev'
                | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
                | @answer _ _ _ _ _ => cases hev'
                | @crash _ _ _ _ => cases hev'
                | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
          · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
            subst hf
            have rins' : ins = .ask 0 := rins
            subst rins'
            cases hem with
            | ask qq =>
                have htj := sessGenBInvD_atJoin ht (M.code txt).joinAt
                have hpcj : (t.atJoin (M.code txt).joinAt).pc = 1 := hpc1
                have ht1post := sessGenBInvD_emit_ask (w := w) rfl htj hpcj (hDom i dm hdm)
                cases h2 with
                | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
                    obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
                      ⟨hpc2, rins2⟩) := F.instrCases t2.pc ins2 hins2
                    · have rins2' : ins2 = .ask 0 := rins2
                      rw [rins2'] at hs2
                      cases hs2
                    · have hph1 : sessGenPhase t = 1 := by simp only [sessGenPhase, hown, hpc1]
                      have hph2 : sessGenPhase t2 = 2 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                    · have hph1 : sessGenPhase t = 1 := by simp only [sessGenPhase, hown, hpc1]
                      have hph2 : sessGenPhase t2 = 3 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                    · rw [rins2] at hs2
                      cases hs2
                    · have hph1 : sessGenPhase t = 1 := by simp only [sessGenPhase, hown, hpc1]
                      have hph2 : sessGenPhase t2 = 5 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
                    have hev'' := hev'
                    simp only [List.cons.injEq] at hev'
                    obtain ⟨-, rfl⟩ := hev'
                    rw [hev'']
                    have hph1 : sessGenPhase t = 1 := by simp only [sessGenPhase, hown, hpc1]
                    obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
                      ⟨hpc2, rins2⟩) := F.instrCases t2.pc ins2 hins2
                    · have rins2' : ins2 = .ask 0 := rins2
                      subst rins2'
                      cases hem2 with
                      | ask qq2 =>
                          have htj2 := sessGenBInvD_atJoin ht2 (M.code txt).joinAt
                          have hpcj2 : (t2.atJoin (M.code txt).joinAt).pc = 1 := hpc2
                          have ht2post := sessGenBInvD_emit_ask (w := w2) rfl htj2 hpcj2
                            (hDom' _ dm2 hdm2)
                          obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                            hs1, hs2⟩ :=
                            ih htail2 ht1post ht2post
                              (Or.inl (by simp only [sessGenPhase, TCtl.next, hpcj, hpcj2]))
                              (List.pairwise_cons.mp hpair1).2
                              (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                          exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
                    · have hph2 : sessGenPhase t2 = 2 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                    · have hph2 : sessGenPhase t2 = 3 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                    · have hph2 : sessGenPhase t2 = 4 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                    · have hph2 : sessGenPhase t2 = 5 := by simp only [sessGenPhase, hown2, hpc2]
                      simp only [SessGenBRel, hph1, hph2] at hrel
                      exact absurd hrel (by omega)
                | @done _ => cases hev'
                | @tick _ _ _ _ _ _ _ _ => cases hev'
                | @touch _ _ _ _ _ _ _ => cases hev'
                | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hev'
                | @stop _ _ _ _ _ _ _ _ => cases hev'
                | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
                | @answer _ _ _ _ _ => cases hev'
                | @crash _ _ _ _ => cases hev'
                | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
        · rw [rins] at hem
          cases hem
        · rw [rins] at hem
          cases hem
        · subst rins
          cases hem with
          | send q p label channel released auth ai hAuth =>
              have htj := sessGenBInvD_atJoin ht (M.code txt).joinAt
              have hpcj : (t.atJoin (M.code txt).joinAt).pc = 4 := hpc1
              have ht1post := sessGenBInvD_emit_sendLoop (w := w) htj hpcj (hDom i dm hdm)
              cases h2 with
              | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
                  obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
                    ⟨hpc2, rins2⟩) := F.instrCases t2.pc ins2 hins2
                  · by_cases ho : outFirst = true
                    · subst ho
                      simp only [↓reduceIte] at rins2
                      rw [rins2] at hs2
                      cases hs2
                    · have hf : outFirst = false := by
                        simp only [Bool.not_eq_true] at ho; exact ho
                      subst hf
                      have rins2' : ins2 = .ask 0 := rins2
                      rw [rins2'] at hs2
                      cases hs2
                  · have hph1 : sessGenPhase t = 4 := by simp only [sessGenPhase, hown, hpc1]
                    have hph2 : sessGenPhase t2 = 2 := by simp only [sessGenPhase, hown2, hpc2]
                    simp only [SessGenBRel, hph1, hph2] at hrel
                    exact absurd hrel (by omega)
                  · have hph1 : sessGenPhase t = 4 := by simp only [sessGenPhase, hown, hpc1]
                    have hph2 : sessGenPhase t2 = 3 := by simp only [sessGenPhase, hown2, hpc2]
                    simp only [SessGenBRel, hph1, hph2] at hrel
                    exact absurd hrel (by omega)
                  · rw [rins2] at hs2
                    cases hs2
                  · have hph1 : sessGenPhase t = 4 := by simp only [sessGenPhase, hown, hpc1]
                    have hph2 : sessGenPhase t2 = 5 := by simp only [sessGenPhase, hown2, hpc2]
                    simp only [SessGenBRel, hph1, hph2] at hrel
                    exact absurd hrel (by omega)
              | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
                  have hev'' := hev'
                  simp only [List.cons.injEq] at hev'
                  obtain ⟨-, rfl⟩ := hev'
                  rw [hev'']
                  have hph1 : sessGenPhase t = 4 := by simp only [sessGenPhase, hown, hpc1]
                  obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
                    ⟨hpc2, rins2⟩) := F.instrCases t2.pc ins2 hins2
                  · have hph2 : sessGenPhase t2 = 1 := by simp only [sessGenPhase, hown2, hpc2]
                    simp only [SessGenBRel, hph1, hph2] at hrel
                    exact absurd hrel (by omega)
                  · have hph2 : sessGenPhase t2 = 2 := by simp only [sessGenPhase, hown2, hpc2]
                    simp only [SessGenBRel, hph1, hph2] at hrel
                    exact absurd hrel (by omega)
                  · have hph2 : sessGenPhase t2 = 3 := by simp only [sessGenPhase, hown2, hpc2]
                    simp only [SessGenBRel, hph1, hph2] at hrel
                    exact absurd hrel (by omega)
                  · subst rins2
                    cases hem2 with
                    | send q2 p2 label2 channel2 released2 auth2 ai2 hAuth2 =>
                        have htj2 := sessGenBInvD_atJoin ht2 (M.code txt).joinAt
                        have hpcj2 : (t2.atJoin (M.code txt).joinAt).pc = 4 := hpc2
                        have ht2post := sessGenBInvD_emit_sendLoop (w := w2) htj2 hpcj2
                          (hDom' _ dm2 hdm2)
                        obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                          hs1, hs2⟩ :=
                          ih htail2 ht1post ht2post
                            (Or.inl (by simp only [sessGenPhase, TCtl.next, hpcj, hpcj2]))
                            (List.pairwise_cons.mp hpair1).2
                            (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                        exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
                  · have hph2 : sessGenPhase t2 = 5 := by simp only [sessGenPhase, hown2, hpc2]
                    simp only [SessGenBRel, hph1, hph2] at hrel
                    exact absurd hrel (by omega)
              | @done _ => cases hev'
              | @tick _ _ _ _ _ _ _ _ => cases hev'
              | @touch _ _ _ _ _ _ _ => cases hev'
              | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hev'
              | @stop _ _ _ _ _ _ _ _ => cases hev'
              | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
              | @answer _ _ _ _ _ => cases hev'
              | @crash _ _ _ _ => cases hev'
              | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
        · rw [rins] at hem
          cases hem
      · exact couple_stop_sessGen hiN (Thread.emit dm w hown hins hem hdm htail) h2 ht ht2
          hrel hpair1 hmem2
  | @tick t p i evs hown htk hu htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      exact couple_tick_sessGen F.instrCases hc hDom hDom' hNoRecv hNoRecv' ht hown htk hu
        htail ih h2 ht2 hrel hpair1 hpair2 hmem1 hmem2
  | @touch t p i evs hown htk htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      exact couple_touch_sessGen F.instrCases hc ht hown htk htail ih h2 ht2 hrel hpair1 hpair2
        hmem1 hmem2
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      exact couple_spec_sessGen F.instrCases hc hNoRecv hNoRecv' ht hown hdom hpcEq hn htr
        htail ih h2 ht2 hrel hpair1 hpair2 hmem1 hmem2
  | @stop t i evs dm hown hins hdom htail =>
      obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
        F.instrCases t.pc .stop hins
      · by_cases ho : outFirst = true
        · subst ho
          simp only [↓reduceIte] at heq
          cases heq
        · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
          subst hf
          have heq' : Instr.stop = .ask 0 := heq
          cases heq'
      · cases heq
      · cases heq
      · cases heq
      · cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
      obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
        F.instrCases t.pc .stop hins
      · by_cases ho : outFirst = true
        · subst ho
          simp only [↓reduceIte] at heq
          cases heq
        · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
          subst hf
          have heq' : Instr.stop = .ask 0 := heq
          cases heq'
      · cases heq
      · cases heq
      · cases heq
      · cases heq
  | @answer t i m evs htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      exact couple_answer_sessGen F.instrCases hc hDom hDom' hNoRecv hNoRecv' ht htail ih h2
        ht2 hrel hpair1 hpair2 hmem1 hmem2
  | @crash t i evs htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · exact couple_crash_sessGen F hc hNoRecv hNoRecv' hiN htail ih h2 hpair1 hpair2 hmem1
          hmem2
      · exact couple_stop_sessGen hiN (Thread.crash htail) h2 ht ht2 hrel hpair1 hmem2
  | @glitch t i r v h evs hg hown _ ih =>
      rw [hc] at hg
      cases hg

end Gabbro.Core.Goal.M1.Session4
