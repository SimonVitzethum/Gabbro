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
  The touch case of the coupling of thread derivations over B for the
  generalised session body (assignment K3-W5 r6, the touch case of
  `thread_couple` in `F1/FamB3/CoupleThreadB`): below the bound, two
  derivations consuming the same touch event advance together (a silent
  step of the second derivation cannot precede a touch, since the touch
  needs a ticked instruction owed); at or after the bound they stop.
-/

/-- Touch case of the coupling: consuming a common touch event below the
    bound on both sides, or stopping at the bound. -/
theorem couple_touch_sessGen {C : Code} {outFirst : Bool}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = 1 ∧ i = (if outFirst then .send 0 2 0 0 false none else .ask 0)) ∨
      (pc = 2 ∧ i = .take 1 0) ∨ (pc = 3 ∧ i = .msgPayload 2 1) ∨
      (pc = 4 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 5 ∧ i = .jump 2))
    {hw : Hw} (hc : hw.cpuFaults = false) {z z' : Execution} {N : Nat}
    {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)}
    (ht : SessGenBInvD outFirst hw t) (hown : t.owed = some p) (htk : p.ticked = true)
    (htail : Thread z C hw 0 { t with owed := none } evs)
    (ih : SessGenCoupleFrom z z' C hw outFirst N { t with owed := none } evs)
    {t2 : TCtl} {evs' : List (Nat × Ev)} (h2 : Thread z' C hw 0 t2 evs')
    (ht2 : SessGenBInvD outFirst hw t2) (hrel : SessGenBRel t t2)
    (hpair1 : ((i, .touch 0 p.cell (hw.touch (z.uarchAt i p.cell) p.ins p.touch)) :: evs).Pairwise
      (fun a b => a.1 < b.1))
    (hpair2 : evs'.Pairwise (fun a b => a.1 < b.1))
    (hmem1 : ∀ q ∈ (i, .touch 0 p.cell (hw.touch (z.uarchAt i p.cell) p.ins p.touch)) :: evs,
      q.1 < N → q ∈ evs')
    (hmem2 : ∀ q ∈ evs',
      q.1 < N → q ∈ (i, .touch 0 p.cell (hw.touch (z.uarchAt i p.cell) p.ins p.touch)) :: evs) :
    ∃ th th2 eh eh', Thread z C hw 0 th eh ∧ Thread z' C hw 0 th2 eh' ∧
      SessGenBInvD outFirst hw th ∧ SessGenBInvD outFirst hw th2 ∧ SessGenBRel th th2 ∧
      (∀ q ∈ eh, N ≤ q.1) ∧ (∀ q ∈ eh', N ≤ q.1) ∧
      (∀ q ∈ (i, .touch 0 p.cell (hw.touch (z.uarchAt i p.cell) p.ins p.touch)) :: evs,
        N ≤ q.1 → q ∈ eh) ∧ (∀ q ∈ evs', N ≤ q.1 → q ∈ eh') ∧
      List.Sublist eh ((i, .touch 0 p.cell (hw.touch (z.uarchAt i p.cell) p.ins p.touch)) :: evs) ∧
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
    have ht1post := sessGenBInvD_touch ht hown htk
    cases h2 with
    | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
        obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩ |
          ⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) := hInstr6 t2.pc ins2 hins2
        · rw [rins2] at hs2
          cases hs2
        · rw [rins2] at hs2
          cases hs2
        · have hph2 : sessGenPhase t2 = 2 := by simp only [sessGenPhase, hown2, hpc2]
          rcases sessGenPhase_touch_pre ht hown htk with ⟨hph1, -⟩ | ⟨hph1, -⟩ |
            ⟨hph1, -⟩ | ⟨hph1, -⟩ | ⟨hph1, -⟩ <;>
            simp only [SessGenBRel, hph1, hph2] at hrel <;>
            exact absurd hrel (by omega)
        · have hph2 : sessGenPhase t2 = 3 := by simp only [sessGenPhase, hown2, hpc2]
          rcases sessGenPhase_touch_pre ht hown htk with ⟨hph1, -⟩ | ⟨hph1, -⟩ |
            ⟨hph1, -⟩ | ⟨hph1, -⟩ | ⟨hph1, -⟩ <;>
            simp only [SessGenBRel, hph1, hph2] at hrel <;>
            exact absurd hrel (by omega)
        · rw [rins2] at hs2
          cases hs2
        · have hph2 : sessGenPhase t2 = 5 := by simp only [sessGenPhase, hown2, hpc2]
          rcases sessGenPhase_touch_pre ht hown htk with ⟨hph1, -⟩ | ⟨hph1, -⟩ |
            ⟨hph1, -⟩ | ⟨hph1, -⟩ | ⟨hph1, -⟩ <;>
            simp only [SessGenBRel, hph1, hph2] at hrel <;>
            exact absurd hrel (by omega)
    | @tick t2 p2 i2 evs2 hown2 htk2 hu2 htail2 =>
        cases hev'
    | @touch t2 p2 i2 evs2 hown2 htk2 htail2 =>
        have hev'' := hev'
        simp only [List.cons.injEq] at hev'
        obtain ⟨-, rfl⟩ := hev'
        rw [hev'']
        have ht2post := sessGenBInvD_touch ht2 hown2 htk2
        rcases sessGenPhase_touch_pair ht hown htk with ⟨hph1, hph1post, -⟩ |
          ⟨hph1, hph1post, -⟩ | ⟨hph1, hph1post, -⟩ | ⟨hph1, hph1post, -⟩ |
          ⟨hph1, hph1post, -⟩
        · rcases sessGenPhase_touch_pair ht2 hown2 htk2 with ⟨hph2, hph2post, -⟩ |
            ⟨hph2, hph2post, -⟩ | ⟨hph2, hph2post, -⟩ | ⟨hph2, hph2post, -⟩ |
            ⟨hph2, hph2post, -⟩
          ·           obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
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
        · rcases sessGenPhase_touch_pair ht2 hown2 htk2 with ⟨hph2, hph2post, -⟩ |
            ⟨hph2, hph2post, -⟩ | ⟨hph2, hph2post, -⟩ | ⟨hph2, hph2post, -⟩ |
            ⟨hph2, hph2post, -⟩
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          ·           obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht1post ht2post (Or.inl (hph1post.trans hph2post.symm))
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
            exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
        · rcases sessGenPhase_touch_pair ht2 hown2 htk2 with ⟨hph2, hph2post, -⟩ |
            ⟨hph2, hph2post, -⟩ | ⟨hph2, hph2post, -⟩ | ⟨hph2, hph2post, -⟩ |
            ⟨hph2, hph2post, -⟩
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          ·           obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht1post ht2post (Or.inl (hph1post.trans hph2post.symm))
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
            exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
        · rcases sessGenPhase_touch_pair ht2 hown2 htk2 with ⟨hph2, hph2post, -⟩ |
            ⟨hph2, hph2post, -⟩ | ⟨hph2, hph2post, -⟩ | ⟨hph2, hph2post, -⟩ |
            ⟨hph2, hph2post, -⟩
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          ·           obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht1post ht2post (Or.inl (hph1post.trans hph2post.symm))
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
            exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
        · rcases sessGenPhase_touch_pair ht2 hown2 htk2 with ⟨hph2, hph2post, -⟩ |
            ⟨hph2, hph2post, -⟩ | ⟨hph2, hph2post, -⟩ | ⟨hph2, hph2post, -⟩ |
            ⟨hph2, hph2post, -⟩
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          ·           obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht1post ht2post (Or.inl (hph1post.trans hph2post.symm))
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
            exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
    | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
        simp only [List.cons.injEq, Prod.mk.injEq] at hev'
        obtain ⟨⟨-, rfl⟩, -⟩ := hev'
        cases hem2
    | @done _ => cases hev'
    | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hev'
    | @stop _ _ _ _ _ _ _ _ => cases hev'
    | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
    | @answer _ _ _ _ _ => cases hev'
    | @crash _ _ _ _ => cases hev'
    | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
  · exact couple_stop_sessGen hiN (Thread.touch hown htk htail) h2 ht ht2 hrel hpair1 hmem2

end Gabbro.Core.Goal.M1.Session4
