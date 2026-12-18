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
  The answer and crash cases of the coupling of thread derivations over B
  for the generalised session body (assignment K3-W5 r6, the answer and
  crash cases of `thread_couple` in `F1/FamB3/CoupleThreadB`): below the
  bound, two derivations consuming the same answer or crash event advance
  together, with the silent-step slack against answers peeked on the second
  derivation; at or after the bound they stop.
-/

/-- Answer case of the coupling: consuming a common answer event below the
    bound on both sides, or stopping at the bound. -/
theorem couple_answer_sessGen {C : Code} {outFirst : Bool}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = 4 ∧ i = (if outFirst then .send 0 2 0 0 false none else .ask 0)) ∨
      (pc = 5 ∧ i = .take 1 0) ∨ (pc = 6 ∧ i = .msgPayload 2 1) ∨
      (pc = 7 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 8 ∧ i = .jump 5))
    {hw : Hw} (hc : hw.cpuFaults = false) {z z' : Execution} {N : Nat}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0) (hDom' : ∀ i d, z'.DomainAt 0 i d → d = 0)
    (hNoRecv : ∀ j c m, z.event j ≠ some (.recv c m))
    (hNoRecv' : ∀ j c m, z'.event j ≠ some (.recv c m))
    {t : TCtl} {i : Nat} {m : Message} {evs : List (Nat × Ev)}
    (ht : SessGenBInvD outFirst hw t)
    (htail : Thread z C hw 0 t evs)
    (ih : SessGenCoupleFrom z z' C hw outFirst N t evs)
    {t2 : TCtl} {evs' : List (Nat × Ev)} (h2 : Thread z' C hw 0 t2 evs')
    (ht2 : SessGenBInvD outFirst hw t2) (hrel : SessGenBRel t t2)
    (hpair1 : ((i, .recv 0 m) :: evs).Pairwise (fun a b => a.1 < b.1))
    (hpair2 : evs'.Pairwise (fun a b => a.1 < b.1))
    (hmem1 : ∀ q ∈ (i, .recv 0 m) :: evs, q.1 < N → q ∈ evs')
    (hmem2 : ∀ q ∈ evs', q.1 < N → q ∈ (i, .recv 0 m) :: evs) :
    ∃ th th2 eh eh', Thread z C hw 0 th eh ∧ Thread z' C hw 0 th2 eh' ∧
      SessGenBInvD outFirst hw th ∧ SessGenBInvD outFirst hw th2 ∧ SessGenBRel th th2 ∧
      (∀ q ∈ eh, N ≤ q.1) ∧ (∀ q ∈ eh', N ≤ q.1) ∧
      (∀ q ∈ (i, .recv 0 m) :: evs, N ≤ q.1 → q ∈ eh) ∧
      (∀ q ∈ evs', N ≤ q.1 → q ∈ eh') ∧
      List.Sublist eh ((i, .recv 0 m) :: evs) ∧ List.Sublist eh' evs' := by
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
              have ht2j := sessGenBInvD_atJoin ht2 C.joinAt
              have hpcj2 : (t2.atJoin C.joinAt).pc = 5 := hpc2
              have ht2s : SessGenBInvD outFirst hw { sessPostTake (t2.atJoin C.joinAt) with
                    owed := some (⟨.take 1 0, (t2.atJoin C.joinAt).view (.take 1 0),
                      (t2.atJoin C.joinAt).touchOf (sessPostTake (t2.atJoin C.joinAt))
                        (.take 1 0), hw.timingCell dm2, w2, false⟩ : Pending) } :=
                sessGenBInvD_silent_take ht2j hpcj2 (hDom' _ dm2 hdm2)
              have hph2pre : sessGenPhase t2 = 5 := by simp only [sessGenPhase, hown2, hpc2]
              have hph2s : sessGenPhase { sessPostTake (t2.atJoin C.joinAt) with
                    owed := some (⟨.take 1 0, (t2.atJoin C.joinAt).view (.take 1 0),
                      (t2.atJoin C.joinAt).touchOf (sessPostTake (t2.atJoin C.joinAt))
                        (.take 1 0), hw.timingCell dm2, w2, false⟩ : Pending) } = 12 := by
                simp only [sessPostTake, sessGenPhase, hpcj2]
              cases htail2 with
              | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                  cases hown3
              | @answer t2s i3 m3 evs3 htail3 =>
                  simp only [List.cons.injEq, Prod.mk.injEq, Ev.recv.injEq] at hev'
                  obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := hev'
                  simp only [SessGenBRel, hph2pre] at hrel
                  rcases hrel with h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
                  · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                      hs1, hs2⟩ :=
                      ih htail3 ht ht2s (Or.inr (Or.inl ⟨h, hph2s⟩))
                        (List.pairwise_cons.mp hpair1).2
                        (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                    exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
                  · exact absurd h (by omega)
                  · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                      hs1, hs2⟩ :=
                      ih htail3 ht ht2s (Or.inl (h.trans hph2s.symm))
                        (List.pairwise_cons.mp hpair1).2
                        (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                    exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
                  · exact absurd h (by omega)
                  · exact absurd h (by omega)
                  · exact absurd h (by omega)
                  · exact absurd h (by omega)
              | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                  cases hown3
              | @tick _ _ _ _ _ _ _ _ => cases hev'
              | @touch _ _ _ _ _ _ _ => cases hev'
              | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                  cases hown3
              | @done _ => cases hev'
              | @stop _ _ _ _ _ _ _ _ => cases hev'
              | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
              | @crash _ _ _ _ => cases hev'
              | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
        · subst rins2
          cases hs2 with
          | msgPayload r2 m2 =>
              have ht2j := sessGenBInvD_atJoin ht2 C.joinAt
              have hpcj2 : (t2.atJoin C.joinAt).pc = 6 := hpc2
              have ht2s : SessGenBInvD outFirst hw { sessPostMsgPayload (t2.atJoin C.joinAt)
                    with owed := some (⟨.msgPayload 2 1,
                      (t2.atJoin C.joinAt).view (.msgPayload 2 1),
                      (t2.atJoin C.joinAt).touchOf (sessPostMsgPayload (t2.atJoin C.joinAt))
                        (.msgPayload 2 1), hw.timingCell dm2, w2, false⟩ : Pending) } :=
                sessGenBInvD_silent_msgPayload ht2j hpcj2 (hDom' _ dm2 hdm2)
              have hph2pre : sessGenPhase t2 = 6 := by simp only [sessGenPhase, hown2, hpc2]
              have hph2s : sessGenPhase { sessPostMsgPayload (t2.atJoin C.joinAt) with
                    owed := some (⟨.msgPayload 2 1,
                      (t2.atJoin C.joinAt).view (.msgPayload 2 1),
                      (t2.atJoin C.joinAt).touchOf (sessPostMsgPayload (t2.atJoin C.joinAt))
                        (.msgPayload 2 1), hw.timingCell dm2, w2, false⟩ : Pending) } = 14 := by
                simp only [sessPostMsgPayload, TCtl.next, TCtl.put, sessGenPhase, hpcj2]
              cases htail2 with
              | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                  cases hown3
              | @answer t2s i3 m3 evs3 htail3 =>
                  simp only [List.cons.injEq, Prod.mk.injEq, Ev.recv.injEq] at hev'
                  obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := hev'
                  simp only [SessGenBRel, hph2pre] at hrel
                  rcases hrel with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
                  · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                      hs1, hs2⟩ :=
                      ih htail3 ht ht2s (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hph2s⟩))))
                        (List.pairwise_cons.mp hpair1).2
                        (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                    exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
                  · exact absurd h (by omega)
                  · exact absurd h (by omega)
                  · exact absurd h (by omega)
                  · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                      hs1, hs2⟩ :=
                      ih htail3 ht ht2s (Or.inl (h.trans hph2s.symm))
                        (List.pairwise_cons.mp hpair1).2
                        (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                    exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
                  · exact absurd h (by omega)
                  · exact absurd h (by omega)
              | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                  cases hown3
              | @tick _ _ _ _ _ _ _ _ => cases hev'
              | @touch _ _ _ _ _ _ _ => cases hev'
              | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                  cases hown3
              | @done _ => cases hev'
              | @stop _ _ _ _ _ _ _ _ => cases hev'
              | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
              | @crash _ _ _ _ => cases hev'
              | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
        · rw [rins2] at hs2
          cases hs2
        · subst rins2
          cases hs2 with
          | jump k2 =>
              have ht2j := sessGenBInvD_atJoin ht2 C.joinAt
              have hpcj2 : (t2.atJoin C.joinAt).pc = 8 := hpc2
              have ht2s : SessGenBInvD outFirst hw { { (t2.atJoin C.joinAt) with pc := 5 } with
                    owed := some (⟨.jump 5, (t2.atJoin C.joinAt).view (.jump 5),
                      (t2.atJoin C.joinAt).touchOf { (t2.atJoin C.joinAt) with pc := 5 }
                        (.jump 5), hw.timingCell dm2, w2, false⟩ : Pending) } :=
                sessGenBInvD_silent_jump ht2j hpcj2 (hDom' _ dm2 hdm2)
              have hph2pre : sessGenPhase t2 = 8 := by simp only [sessGenPhase, hown2, hpc2]
              have hph2s : sessGenPhase { { (t2.atJoin C.joinAt) with pc := 5 } with
                    owed := some (⟨.jump 5, (t2.atJoin C.joinAt).view (.jump 5),
                      (t2.atJoin C.joinAt).touchOf { (t2.atJoin C.joinAt) with pc := 5 }
                        (.jump 5), hw.timingCell dm2, w2, false⟩ : Pending) } = 18 := by
                simp only [sessGenPhase]
              cases htail2 with
              | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                  cases hown3
              | @answer t2s i3 m3 evs3 htail3 =>
                  simp only [List.cons.injEq, Prod.mk.injEq, Ev.recv.injEq] at hev'
                  obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := hev'
                  simp only [SessGenBRel, hph2pre] at hrel
                  rcases hrel with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
                  · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                      hs1, hs2⟩ :=
                      ih htail3 ht ht2s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                        ⟨h, hph2s⟩))))))
                        (List.pairwise_cons.mp hpair1).2
                        (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                    exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
                  · exact absurd h (by omega)
                  · exact absurd h (by omega)
                  · exact absurd h (by omega)
                  · exact absurd h (by omega)
                  · exact absurd h (by omega)
                  · obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                      hs1, hs2⟩ :=
                      ih htail3 ht ht2s (Or.inl (h.trans hph2s.symm))
                        (List.pairwise_cons.mp hpair1).2
                        (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                    exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
              | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                  cases hown3
              | @tick _ _ _ _ _ _ _ _ => cases hev'
              | @touch _ _ _ _ _ _ _ => cases hev'
              | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                  cases hown3
              | @done _ => cases hev'
              | @stop _ _ _ _ _ _ _ _ => cases hev'
              | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
              | @crash _ _ _ _ => cases hev'
              | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
    | @tick _ _ _ _ _ _ _ _ => cases hev'
    | @touch _ _ _ _ _ _ _ => cases hev'
    | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hev'
    | @answer t2 i2 m2 evs2 htail2 =>
        simp only [List.cons.injEq, Prod.mk.injEq, Ev.recv.injEq] at hev'
        obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := hev'
        obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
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
    | @crash _ _ _ _ => cases hev'
    | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
  · exact couple_stop_sessGen hiN (Thread.answer htail) h2 ht ht2 hrel hpair1 hmem2

/-- Crash case of the coupling: consuming a common crash event below the
    bound on both sides restarts both derivations from the entry control;
    at or after the bound they stop. -/
theorem couple_crash_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
  (F : SessGenFacts outFirst M txt) {hw : Hw} (hc : hw.cpuFaults = false)
  {z z' : Execution} {N : Nat}
  (hNoRecv : ∀ j c m, z.event j ≠ some (.recv c m))
  (hNoRecv' : ∀ j c m, z'.event j ≠ some (.recv c m))
  {i : Nat} (hiN : i < N) {evs : List (Nat × Ev)}
  (htail : Thread z (M.code txt) hw 0 (TCtl.init (M.code txt) 0) evs)
  (ih : SessGenCoupleFrom z z' (M.code txt) hw outFirst N (TCtl.init (M.code txt) 0) evs)
  {t2 : TCtl} {evs' : List (Nat × Ev)} (h2 : Thread z' (M.code txt) hw 0 t2 evs')
  (hpair1 : ((i, .crash) :: evs).Pairwise (fun a b => a.1 < b.1))
  (hpair2 : evs'.Pairwise (fun a b => a.1 < b.1))
  (hmem1 : ∀ q ∈ (i, .crash) :: evs, q.1 < N → q ∈ evs')
  (hmem2 : ∀ q ∈ evs', q.1 < N → q ∈ (i, .crash) :: evs) :
  ∃ th th2 eh eh', Thread z (M.code txt) hw 0 th eh ∧
    Thread z' (M.code txt) hw 0 th2 eh' ∧
    SessGenBInvD outFirst hw th ∧ SessGenBInvD outFirst hw th2 ∧ SessGenBRel th th2 ∧
    (∀ q ∈ eh, N ≤ q.1) ∧ (∀ q ∈ eh', N ≤ q.1) ∧
    (∀ q ∈ (i, .crash) :: evs, N ≤ q.1 → q ∈ eh) ∧
    (∀ q ∈ evs', N ≤ q.1 → q ∈ eh') ∧
    List.Sublist eh ((i, .crash) :: evs) ∧ List.Sublist eh' evs' := by
  have hInstr6 : ∀ pc i, (M.code txt).instr pc = some i →
      (pc = 4 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 4 ∧ i = .ask 0) ∨
      (pc = 5 ∧ i = .take 1 0) ∨ (pc = 6 ∧ i = .msgPayload 2 1) ∨
      (pc = 7 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 8 ∧ i = .jump 5) :=
    fun pc i h => instrCases_sessGen_six F.instrCases h
  have htinit : SessGenBInvD outFirst hw (TCtl.init (M.code txt) 0) :=
    sessGenBInvD_init F hw 0
  obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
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
            | @crash t2s i3 evs3 htail3 =>
                simp only [List.cons.injEq, Prod.mk.injEq] at hev'
                obtain ⟨⟨rfl, -⟩, rfl⟩ := hev'
                obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                  hs1, hs2⟩ :=
                  ih htail3 htinit htinit (Or.inl rfl)
                    (List.pairwise_cons.mp hpair1).2
                    (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
            | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                cases hown3
            | @tick _ _ _ _ _ _ _ _ => cases hev'
            | @touch _ _ _ _ _ _ _ => cases hev'
            | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                cases hown3
            | @done _ => cases hev'
            | @stop _ _ _ _ _ _ _ _ => cases hev'
            | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
            | @answer _ _ _ _ _ => cases hev'
            | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
      · subst rins2
        cases hs2 with
        | msgPayload r2 m2 =>
            cases htail2 with
            | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                cases hown3
            | @crash t2s i3 evs3 htail3 =>
                simp only [List.cons.injEq, Prod.mk.injEq] at hev'
                obtain ⟨⟨rfl, -⟩, rfl⟩ := hev'
                obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                  hs1, hs2⟩ :=
                  ih htail3 htinit htinit (Or.inl rfl)
                    (List.pairwise_cons.mp hpair1).2
                    (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
            | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                cases hown3
            | @tick _ _ _ _ _ _ _ _ => cases hev'
            | @touch _ _ _ _ _ _ _ => cases hev'
            | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                cases hown3
            | @done _ => cases hev'
            | @stop _ _ _ _ _ _ _ _ => cases hev'
            | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
            | @answer _ _ _ _ _ => cases hev'
            | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
      · rw [rins2] at hs2
        cases hs2
      · subst rins2
        cases hs2 with
        | jump k2 =>
            cases htail2 with
            | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                cases hown3
            | @crash t2s i3 evs3 htail3 =>
                simp only [List.cons.injEq, Prod.mk.injEq] at hev'
                obtain ⟨⟨rfl, -⟩, rfl⟩ := hev'
                obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2,
                  hs1, hs2⟩ :=
                  ih htail3 htinit htinit (Or.inl rfl)
                    (List.pairwise_cons.mp hpair1).2
                    (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
                exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
            | @emit t2s t2s' ins3 i3 e3 evs3 dm3 w3 hown3 hins3 hem3 hdm3 htail3 =>
                cases hown3
            | @tick _ _ _ _ _ _ _ _ => cases hev'
            | @touch _ _ _ _ _ _ _ => cases hev'
            | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                cases hown3
            | @done _ => cases hev'
            | @stop _ _ _ _ _ _ _ _ => cases hev'
            | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
            | @answer _ _ _ _ _ => cases hev'
            | @glitch _ _ _ _ _ _ _ _ _ => cases hev'
  | @tick _ _ _ _ _ _ _ _ => cases hev'
  | @touch _ _ _ _ _ _ _ => cases hev'
  | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hev'
  | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
      simp only [List.cons.injEq, Prod.mk.injEq] at hev'
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hev'
      cases hem2
  | @crash t2 i2 evs2 htail2 =>
      simp only [List.cons.injEq, Prod.mk.injEq] at hev'
      obtain ⟨⟨rfl, -⟩, rfl⟩ := hev'
      obtain ⟨th, th2, eh, eh', h1, h2', hB1, hB2, hr', hb1, hb2, hm1, hm2, hs1, hs2⟩ :=
        ih htail2 htinit htinit (Or.inl rfl)
          (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2 hmem1' hmem2'
      exact couple_lift_sessGen hiN h1 h2' hB1 hB2 hr' hb1 hb2 hm1 hm2 hs1 hs2
  | @done _ => cases hev'
  | @stop _ _ _ _ _ _ _ _ => cases hev'
  | @stopCrash _ _ _ _ _ _ _ _ _ _ _ => cases hev'
  | @answer _ _ _ _ _ => cases hev'
  | @glitch _ _ _ _ _ _ _ _ _ => cases hev'

end Gabbro.Core.Goal.M1.Session4
