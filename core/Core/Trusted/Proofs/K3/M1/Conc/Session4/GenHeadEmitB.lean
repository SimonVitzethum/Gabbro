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
  The emit forms of the next event of a coupled thread of the generalised
  session body over B (`thread_head_ask_sessGen` and siblings, the emit case
  of `GenHeadFormB`'s `thread_head_form` in `F1/FamB3`): an ask at the head
  stands at phase `1` with the ask first; the head send at phase `1` with
  the send first; the loop send at phase `4`.
-/

/-- An ask is the next event of a coupled thread only at the head address
    with the ask first. -/
theorem thread_head_ask_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {hw : Hw} (hc : hw.cpuFaults = false)
    {z : Execution}
    (hNoRecv : ∀ j c m, z.event j ≠ some (.recv c m))
    {N : Nat} {t : TCtl} {eh : List (Nat × Ev)}
    (hth : Thread z (M.code txt) hw 0 t eh) (ht : SessGenBInvD outFirst hw t)
    (hpair : eh.Pairwise (fun p q => p.1 < q.1)) (hmin : ∀ p ∈ eh, N ≤ p.1)
    (hmem : (N, .ask 0 0) ∈ eh) :
    sessGenPhase t = 1 ∧ outFirst = false := by
  obtain ⟨rest, heh⟩ := pairwise_head_eq hpair hmem hmin
  subst heh
  cases hth with
  | @silent t t' ins evs dm w hown hins hs hdm htail =>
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
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
      · subst rins
        cases hs with
        | msgPayload r m =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
  | @emit t t' ins i e evs dm w hown hins hem hdm htail =>
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
        F.instrCases t.pc ins hins
      · subst rins
        cases hem with
        | ask qq =>
            refine ⟨by simp only [sessGenPhase, hown, hpc1], ?_⟩
            by_cases ho : outFirst = true
            · subst ho
              have h1 : (M.code txt).instr 1 = some (.ask 0) := by
                rw [← hpc1]
                exact hins
              have h2 : (M.code txt).instr 1 = some (.send 0 2 0 0 false none) :=
                F.instrFirst
              have hcontra := h1.symm.trans h2
              simp only [Option.some.injEq] at hcontra
              cases hcontra
            · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
              exact hf
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        cases hem

/-- A head send (payload `0`) is the next event of a coupled thread only at
    the head address with the send first. -/
theorem thread_head_sendHead_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {hw : Hw} (hc : hw.cpuFaults = false)
    {z : Execution}
    (hNoRecv : ∀ j c m, z.event j ≠ some (.recv c m))
    {N : Nat} {t : TCtl} {eh : List (Nat × Ev)}
    (hth : Thread z (M.code txt) hw 0 t eh) (ht : SessGenBInvD outFirst hw t)
    (hpair : eh.Pairwise (fun p q => p.1 < q.1)) (hmin : ∀ p ∈ eh, N ≤ p.1)
    (hmem : (N, .send 0 ⟨0, 0, 0⟩ 0 false none) ∈ eh) :
    sessGenPhase t = 1 ∧ outFirst = true := by
  obtain ⟨rest, heh⟩ := pairwise_head_eq hpair hmem hmin
  subst heh
  cases hth with
  | @silent t t' ins evs dm w hown hins hs hdm htail =>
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
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
      · subst rins
        cases hs with
        | msgPayload r m =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
  | @emit t t' ins i e evs dm w hown hins hem hdm htail =>
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
        F.instrCases t.pc ins hins
      · subst rins
        cases hem with
        | send q p label channel released auth ai hAuth =>
            refine ⟨by simp only [sessGenPhase, hown, hpc1], ?_⟩
            by_cases ho : outFirst = true
            · exact ho
            · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
              subst hf
              have h1 : (M.code txt).instr 1 = some (.send 0 2 0 0 false none) := by
                rw [← hpc1]
                exact hins
              have h2 : (M.code txt).instr 1 = some (.ask 0) := F.instrFirst
              have hcontra := h1.symm.trans h2
              simp only [Option.some.injEq] at hcontra
              cases hcontra
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        cases hem

/-- A loop send (payload `0`) is the next event of a coupled thread only at
    phase `4`. -/
theorem thread_head_sendLoop_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {hw : Hw} (hc : hw.cpuFaults = false)
    {z : Execution}
    (hNoRecv : ∀ j c m, z.event j ≠ some (.recv c m))
    {N : Nat} {t : TCtl} {eh : List (Nat × Ev)}
    (hth : Thread z (M.code txt) hw 0 t eh) (ht : SessGenBInvD outFirst hw t)
    (hpair : eh.Pairwise (fun p q => p.1 < q.1)) (hmin : ∀ p ∈ eh, N ≤ p.1)
    (hmem : (N, .send 0 ⟨0, 0, 0⟩ 0 false none) ∈ eh) :
    sessGenPhase t = 4 ∨ sessGenPhase t = 1 ∧ outFirst = true := by
  obtain ⟨rest, heh⟩ := pairwise_head_eq hpair hmem hmin
  subst heh
  cases hth with
  | @silent t t' ins evs dm w hown hins hs hdm htail =>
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
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
      · subst rins
        cases hs with
        | msgPayload r m =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
  | @emit t t' ins i e evs dm w hown hins hem hdm htail =>
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
        F.instrCases t.pc ins hins
      · subst rins
        cases hem with
        | send q p label channel released auth ai hAuth =>
            refine Or.inr ⟨by simp only [sessGenPhase, hown, hpc1], ?_⟩
            by_cases ho : outFirst = true
            · exact ho
            · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
              subst hf
              have h1 : (M.code txt).instr 1 = some (.send 0 2 0 0 false none) := by
                rw [← hpc1]
                exact hins
              have h2 : (M.code txt).instr 1 = some (.ask 0) := F.instrFirst
              have hcontra := h1.symm.trans h2
              simp only [Option.some.injEq] at hcontra
              cases hcontra
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        cases hem
      · subst rins
        cases hem with
        | send q p label channel released auth ai hAuth =>
            exact Or.inl (by simp only [sessGenPhase, hown, hpc1])
      · rw [rins] at hem
        cases hem

end Gabbro.Core.Goal.M1.Session4
