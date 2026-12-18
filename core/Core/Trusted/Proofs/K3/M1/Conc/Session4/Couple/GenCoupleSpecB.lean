module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.Couple.GenCoupleDefB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  The transient-run case of the coupling of thread derivations over B for
  the generalised session body (assignment K3-W5 r6, the spec case of
  `thread_couple` in `F1/FamB3/CoupleThreadB`): below the bound, two
  derivations consuming the same transient event advance together (a silent
  step of the second derivation cannot precede a transient run, since the
  run needs nothing owed); at or after the bound they stop.
-/

/-- Transient case of the coupling: consuming a common transient event below
    the bound on both sides, or stopping at the bound. -/
theorem couple_spec_sessGen {C : Code} {outFirst : Bool}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = 4 ∧ i = (if outFirst then .send 0 2 0 0 false none else .ask 0)) ∨
      (pc = 5 ∧ i = .take 1 0) ∨ (pc = 6 ∧ i = .msgPayload 2 1) ∨
      (pc = 7 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 8 ∧ i = .jump 5))
    {hw : Hw} (hc : hw.cpuFaults = false) {z z' : Execution} {N : Nat}
    (hNoRecv : ∀ j c m, z.event j ≠ some (.recv c m))
    (hNoRecv' : ∀ j c m, z'.event j ≠ some (.recv c m))
    {t : TCtl} {i pc n w ds : Nat} {sc : List TChoice} {evs : List (Nat × Ev)} {dm : Nat}
    (ht : SessGenBInvD outFirst hw t) (hown : t.owed = none) (hdom : z.DomainAt 0 i dm)
    (hpcEq : pc = t.pc) (hn : n ≤ hw.specWindow)
    (htr : TransientB z C hw 0 i [] [] n { t with pc := pc }
      (z.uarchAt i (hw.timingCell dm)) w ds sc)
    (htail : Thread z C hw 0 t evs)
    (ih : SessGenCoupleFrom z z' C hw outFirst N t evs)
    {t2 : TCtl} {evs' : List (Nat × Ev)} (h2 : Thread z' C hw 0 t2 evs')
    (ht2 : SessGenBInvD outFirst hw t2) (hrel : SessGenBRel t t2)
    (hpair1 : ((i, .spec 0 pc n (hw.timingCell dm) w sc ds) :: evs).Pairwise
      (fun a b => a.1 < b.1))
    (hpair2 : evs'.Pairwise (fun a b => a.1 < b.1))
    (hmem1 : ∀ q ∈ (i, .spec 0 pc n (hw.timingCell dm) w sc ds) :: evs,
      q.1 < N → q ∈ evs')
    (hmem2 : ∀ q ∈ evs',
      q.1 < N → q ∈ (i, .spec 0 pc n (hw.timingCell dm) w sc ds) :: evs) :
    ∃ th th2 eh eh', Thread z C hw 0 th eh ∧ Thread z' C hw 0 th2 eh' ∧
      SessGenBInvD outFirst hw th ∧ SessGenBInvD outFirst hw th2 ∧ SessGenBRel th th2 ∧
      (∀ q ∈ eh, N ≤ q.1) ∧ (∀ q ∈ eh', N ≤ q.1) ∧
      (∀ q ∈ (i, .spec 0 pc n (hw.timingCell dm) w sc ds) :: evs, N ≤ q.1 → q ∈ eh) ∧
      (∀ q ∈ evs', N ≤ q.1 → q ∈ eh') ∧
      List.Sublist eh ((i, .spec 0 pc n (hw.timingCell dm) w sc ds) :: evs) ∧
      List.Sublist eh' evs' := by
  have hInstr6 : ∀ pc i, C.instr pc = some i →
      (pc = 4 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 4 ∧ i = .ask 0) ∨
      (pc = 5 ∧ i = .take 1 0) ∨ (pc = 6 ∧ i = .msgPayload 2 1) ∨
      (pc = 7 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 8 ∧ i = .jump 5) :=
    fun pc i h => instrCases_sessGen_six hInstr h
  by_cases hiN : i < N
  · obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
      (hmem1 _ List.mem_cons_self hiN) (head_min_of_pairwise hiN hpair1 hmem2)
    have hmem1' := mem_tail_map1 hmem1 hev' hpair1
    have hmem2' := mem_tail_map2 hmem2 hev' hpair2
    cases h2 with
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
              cases htail2 with
              | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                  cases hown3
              | @tick _ _ _ _ _ _ _ _ => cases hev'
              | @touch _ _ _ _ _ _ _ => cases hev'
              | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                  cases hown3
              | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                  cases hown3
              | @done _ => cases hev'
              | @stop _ _ _ _ _ _ _ _ => cases hev'
              | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
              | @answer _ _ _ _ _ => cases hev'
              | @crash _ _ _ _ => cases hev'
              | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
        · subst rins2
          cases hs2 with
          | msgPayload r2 m2 =>
              cases htail2 with
              | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                  cases hown3
              | @tick _ _ _ _ _ _ _ _ => cases hev'
              | @touch _ _ _ _ _ _ _ => cases hev'
              | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                  cases hown3
              | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                  cases hown3
              | @done _ => cases hev'
              | @stop _ _ _ _ _ _ _ _ => cases hev'
              | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
              | @answer _ _ _ _ _ => cases hev'
              | @crash _ _ _ _ => cases hev'
              | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
        · rw [rins2] at hs2
          cases hs2
        · subst rins2
          cases hs2 with
          | jump k2 =>
              cases htail2 with
              | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                  cases hown3
              | @tick _ _ _ _ _ _ _ _ => cases hev'
              | @touch _ _ _ _ _ _ _ => cases hev'
              | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                  cases hown3
              | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                  cases hown3
              | @done _ => cases hev'
              | @stop _ _ _ _ _ _ _ _ => cases hev'
              | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
              | @answer _ _ _ _ _ => cases hev'
              | @crash _ _ _ _ => cases hev'
              | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
    | @tick _ _ _ _ _ _ _ _ => cases hev'
    | @touch _ _ _ _ _ _ _ => cases hev'
    | @spec t2 i2 pc2 n2 w2 ds2 sc2 evs2 dm2 hown2 hdom2 hpcEq2 hn2 htr2 htail2 =>
        have hev'' := hev'
        simp only [List.cons.injEq] at hev'
        obtain ⟨-, rfl⟩ := hev'
        rw [hev'']
        rcases sessGenPhase_none_pre ht hown with ⟨hph1, -⟩ | ⟨hph1, -⟩ | ⟨hph1, -⟩ |
          ⟨hph1, -⟩ | ⟨hph1, -⟩
        · rcases sessGenPhase_none_pre ht2 hown2 with ⟨hph2, -⟩ | ⟨hph2, -⟩ | ⟨hph2, -⟩ |
            ⟨hph2, -⟩ | ⟨hph2, -⟩
          · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht ht2 hrel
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
        · rcases sessGenPhase_none_pre ht2 hown2 with ⟨hph2, -⟩ | ⟨hph2, -⟩ | ⟨hph2, -⟩ |
            ⟨hph2, -⟩ | ⟨hph2, -⟩
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht ht2 hrel
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
            exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
        · rcases sessGenPhase_none_pre ht2 hown2 with ⟨hph2, -⟩ | ⟨hph2, -⟩ | ⟨hph2, -⟩ |
            ⟨hph2, -⟩ | ⟨hph2, -⟩
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht ht2 hrel
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
            exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
        · rcases sessGenPhase_none_pre ht2 hown2 with ⟨hph2, -⟩ | ⟨hph2, -⟩ | ⟨hph2, -⟩ |
            ⟨hph2, -⟩ | ⟨hph2, -⟩
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht ht2 hrel
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
            exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
        · rcases sessGenPhase_none_pre ht2 hown2 with ⟨hph2, -⟩ | ⟨hph2, -⟩ | ⟨hph2, -⟩ |
            ⟨hph2, -⟩ | ⟨hph2, -⟩
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
          · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
              ih htail2 ht ht2 hrel
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
            exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
    | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
        simp only [List.cons.injEq, Prod.mk.injEq] at hev'
        obtain ⟨⟨-, rfl⟩, -⟩ := hev'
        cases hem2
    | @done _ => cases hev'
    | @stop _ _ _ _ _ _ _ _ => cases hev'
    | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
    | @answer _ _ _ _ _ => cases hev'
    | @crash _ _ _ _ => cases hev'
    | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
  · exact couple_stop_sessGen hiN (Thread.spec dm hown hdom hpcEq hn htr htail) h2 ht ht2
      hrel hpair1 hmem2

end Gabbro.Core.Goal.M1.Session4
