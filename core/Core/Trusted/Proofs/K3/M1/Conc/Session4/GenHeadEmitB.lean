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
  session body over B (`thread_head_ask_sessGen` and siblings): an ask at
  the head stands at phase `1` with the ask first; the head send at phase
  `1` with the send first; the loop send at phase `4` (or the head send).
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
  have htreg : ∀ r, t.reg r = 0 := sessGenBInvD_reg_zero ht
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
      · subst rins
        cases hs with
        | msgPayload r m =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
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
  | @emit t t' ins i e evs dm w hown hins hem hdm htail =>
      have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 := htreg 0
      have hreg2 : (t.atJoin (M.code txt).joinAt).reg 2 = 0 := htreg 2
      have hlab0 : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := ht.1.2.2.1 0
      have hlab2 : (t.atJoin (M.code txt).joinAt).lab 2 = 0 := ht.1.2.2.1 2
      have hctlLab : (t.atJoin (M.code txt).joinAt).ctlLab = 0 := by
        have hctl : t.ctl = [] := ht.1.2.2.2.2.1
        simp only [TCtl.ctlLab, TCtl.atJoin, hctl, List.filter_nil, List.foldl_nil]
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
        F.instrCases t.pc ins hins
      · subst rins
        refine ⟨by simp only [sessGenPhase, hown, hpc1], ?_⟩
        by_cases ho : outFirst = true
        · subst ho
          have hem' : Emits z hw (fun ins' => hw.dur ins' w (t.view ins')) 0 N
              (t.atJoin (M.code txt).joinAt) (.send 0 2 0 0 false none) (.ask 0 0) t' :=
            hem
          cases hem'
        · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
          exact hf
      · rw [rins, show ((.ask 0 0 : Ev) = .ask 0 ((t.atJoin (M.code txt).joinAt).reg 0)) from by
          simp only [hreg0]] at hem
        cases hem
      · rw [rins, show ((.ask 0 0 : Ev) = .ask 0 ((t.atJoin (M.code txt).joinAt).reg 0)) from by
          simp only [hreg0]] at hem
        cases hem
      · rw [rins, show ((.ask 0 0 : Ev) = .ask 0 ((t.atJoin (M.code txt).joinAt).reg 0)) from by
          simp only [hreg0]] at hem
        cases hem
      · rw [rins, show ((.ask 0 0 : Ev) = .ask 0 ((t.atJoin (M.code txt).joinAt).reg 0)) from by
          simp only [hreg0]] at hem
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
  have htreg : ∀ r, t.reg r = 0 := sessGenBInvD_reg_zero ht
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
      · subst rins
        cases hs with
        | msgPayload r m =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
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
  | @emit t t' ins i e evs dm w hown hins hem hdm htail =>
      have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 := htreg 0
      have hreg2 : (t.atJoin (M.code txt).joinAt).reg 2 = 0 := htreg 2
      have hlab0 : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := ht.1.2.2.1 0
      have hlab2 : (t.atJoin (M.code txt).joinAt).lab 2 = 0 := ht.1.2.2.1 2
      have hctlLab : (t.atJoin (M.code txt).joinAt).ctlLab = 0 := by
        have hctl : t.ctl = [] := ht.1.2.2.2.2.1
        simp only [TCtl.ctlLab, TCtl.atJoin, hctl, List.filter_nil, List.foldl_nil]
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
        F.instrCases t.pc ins hins
      · subst rins
        refine ⟨by simp only [sessGenPhase, hown, hpc1], ?_⟩
        by_cases ho : outFirst = true
        · exact ho
        · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
          subst hf
          have hem' : Emits z hw (fun ins' => hw.dur ins' w (t.view ins')) 0 N
              (t.atJoin (M.code txt).joinAt) (.ask 0) (.send 0 ⟨0, 0, 0⟩ 0 false none) t' :=
            hem
          cases hem'
      · rw [rins, show ((.send 0 ⟨0, 0, 0⟩ 0 false none : Ev) =
          .send 0 ⟨(t.atJoin (M.code txt).joinAt).reg 0,
            joinLabel (joinLabel (joinLabel 0 ((t.atJoin (M.code txt).joinAt).lab 0))
              (if false && (t.atJoin (M.code txt).joinAt).rel 2
                then 0 else (t.atJoin (M.code txt).joinAt).lab 2))
              (t.atJoin (M.code txt).joinAt).ctlLab,
            (t.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none) from by
          simp only [hreg0, hreg2, hlab0, hlab2, hctlLab, Bool.false_and, ↓reduceIte,
            joinLabel, Nat.or_zero, Nat.zero_or, Bool.false_eq_true]] at hem
        cases hem
      · rw [rins, show ((.send 0 ⟨0, 0, 0⟩ 0 false none : Ev) =
          .send 0 ⟨(t.atJoin (M.code txt).joinAt).reg 0,
            joinLabel (joinLabel (joinLabel 0 ((t.atJoin (M.code txt).joinAt).lab 0))
              (if false && (t.atJoin (M.code txt).joinAt).rel 2
                then 0 else (t.atJoin (M.code txt).joinAt).lab 2))
              (t.atJoin (M.code txt).joinAt).ctlLab,
            (t.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none) from by
          simp only [hreg0, hreg2, hlab0, hlab2, hctlLab, Bool.false_and, ↓reduceIte,
            joinLabel, Nat.or_zero, Nat.zero_or, Bool.false_eq_true]] at hem
        cases hem
      · rw [rins, show ((.send 0 ⟨0, 0, 0⟩ 0 false none : Ev) =
          .send 0 ⟨(t.atJoin (M.code txt).joinAt).reg 0,
            joinLabel (joinLabel (joinLabel 0 ((t.atJoin (M.code txt).joinAt).lab 0))
              (if false && (t.atJoin (M.code txt).joinAt).rel 2
                then 0 else (t.atJoin (M.code txt).joinAt).lab 2))
              (t.atJoin (M.code txt).joinAt).ctlLab,
            (t.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none) from by
          simp only [hreg0, hreg2, hlab0, hlab2, hctlLab, Bool.false_and, ↓reduceIte,
            joinLabel, Nat.or_zero, Nat.zero_or, Bool.false_eq_true]] at hem
        cases hem with
        | send q p label channel released auth ai hAuth =>
            have hph : sessGenPhase t = 4 := by simp only [sessGenPhase, hown, hpc1]
            exact False.elim ((by omega : ¬ sessGenPhase t = 1) hph)
      · rw [rins, show ((.send 0 ⟨0, 0, 0⟩ 0 false none : Ev) =
          .send 0 ⟨(t.atJoin (M.code txt).joinAt).reg 0,
            joinLabel (joinLabel (joinLabel 0 ((t.atJoin (M.code txt).joinAt).lab 0))
              (if false && (t.atJoin (M.code txt).joinAt).rel 2
                then 0 else (t.atJoin (M.code txt).joinAt).lab 2))
              (t.atJoin (M.code txt).joinAt).ctlLab,
            (t.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none) from by
          simp only [hreg0, hreg2, hlab0, hlab2, hctlLab, Bool.false_and, ↓reduceIte,
            joinLabel, Nat.or_zero, Nat.zero_or, Bool.false_eq_true]] at hem
        cases hem

/-- A loop send (payload `0`) is the next event of a coupled thread only at
    phase `4`, or at the head with the send first. -/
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
  have htreg : ∀ r, t.reg r = 0 := sessGenBInvD_reg_zero ht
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
      · subst rins
        cases hs with
        | msgPayload r m =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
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
  | @emit t t' ins i e evs dm w hown hins hem hdm htail =>
      have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 := htreg 0
      have hreg2 : (t.atJoin (M.code txt).joinAt).reg 2 = 0 := htreg 2
      have hlab0 : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := ht.1.2.2.1 0
      have hlab2 : (t.atJoin (M.code txt).joinAt).lab 2 = 0 := ht.1.2.2.1 2
      have hctlLab : (t.atJoin (M.code txt).joinAt).ctlLab = 0 := by
        have hctl : t.ctl = [] := ht.1.2.2.2.2.1
        simp only [TCtl.ctlLab, TCtl.atJoin, hctl, List.filter_nil, List.foldl_nil]
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
        F.instrCases t.pc ins hins
      · subst rins
        refine Or.inr ⟨by simp only [sessGenPhase, hown, hpc1], ?_⟩
        by_cases ho : outFirst = true
        · exact ho
        · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
          subst hf
          have hem' : Emits z hw (fun ins' => hw.dur ins' w (t.view ins')) 0 N
              (t.atJoin (M.code txt).joinAt) (.ask 0) (.send 0 ⟨0, 0, 0⟩ 0 false none) t' :=
            hem
          cases hem'
      · rw [rins, show ((.send 0 ⟨0, 0, 0⟩ 0 false none : Ev) =
          .send 0 ⟨(t.atJoin (M.code txt).joinAt).reg 0,
            joinLabel (joinLabel (joinLabel 0 ((t.atJoin (M.code txt).joinAt).lab 0))
              (if false && (t.atJoin (M.code txt).joinAt).rel 2
                then 0 else (t.atJoin (M.code txt).joinAt).lab 2))
              (t.atJoin (M.code txt).joinAt).ctlLab,
            (t.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none) from by
          simp only [hreg0, hreg2, hlab0, hlab2, hctlLab, Bool.false_and, ↓reduceIte,
            joinLabel, Nat.or_zero, Nat.zero_or, Bool.false_eq_true]] at hem
        cases hem
      · rw [rins, show ((.send 0 ⟨0, 0, 0⟩ 0 false none : Ev) =
          .send 0 ⟨(t.atJoin (M.code txt).joinAt).reg 0,
            joinLabel (joinLabel (joinLabel 0 ((t.atJoin (M.code txt).joinAt).lab 0))
              (if false && (t.atJoin (M.code txt).joinAt).rel 2
                then 0 else (t.atJoin (M.code txt).joinAt).lab 2))
              (t.atJoin (M.code txt).joinAt).ctlLab,
            (t.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none) from by
          simp only [hreg0, hreg2, hlab0, hlab2, hctlLab, Bool.false_and, ↓reduceIte,
            joinLabel, Nat.or_zero, Nat.zero_or, Bool.false_eq_true]] at hem
        cases hem
      · subst rins
        exact Or.inl (by simp only [sessGenPhase, hown, hpc1])
      · rw [rins, show ((.send 0 ⟨0, 0, 0⟩ 0 false none : Ev) =
          .send 0 ⟨(t.atJoin (M.code txt).joinAt).reg 0,
            joinLabel (joinLabel (joinLabel 0 ((t.atJoin (M.code txt).joinAt).lab 0))
              (if false && (t.atJoin (M.code txt).joinAt).rel 2
                then 0 else (t.atJoin (M.code txt).joinAt).lab 2))
              (t.atJoin (M.code txt).joinAt).ctlLab,
            (t.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none) from by
          simp only [hreg0, hreg2, hlab0, hlab2, hctlLab, Bool.false_and, ↓reduceIte,
            joinLabel, Nat.or_zero, Nat.zero_or, Bool.false_eq_true]] at hem
        cases hem

end Gabbro.Core.Goal.M1.Session4
