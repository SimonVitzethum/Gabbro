module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsSeg
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsGuarantees

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The phase bound does not increase along a nondraw step at `p_ends`.
-/

/-- A nondraw step of machine A does not increase the phase bound. -/
theorem endsB_le_of_step_nondraw {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u v : CSys} {e : Option CEv} (hu : InvEnds u)
    (hpc2new : (u.ctl 0).pc = pEndsD.length → newestReceived u.ref 0 0 = none)
    (hstep : CStepOrWait (elaborateText p_ends) (Decl.ofText p_ends) hw u e v)
    (hrnd : randomDraw (Decl.ofText p_ends) e = none)
    (hby : ¬ Choice.byHardware (e, v)) :
    endsB v ≤ endsB u := by
  have hclass : InvEnds v ∧
      (∀ (r : Option Step) (vv : Bool) (d cell w : Nat) (rd : Bool),
        e = some (.act 0 r vv d cell w rd) →
          newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧ u.ref.ended 0 = false ∧
            ((v.ctl 0).reg 2 = (u.ctl 0).reg 2 ∨ (u.ctl 0).pc = pEndsD.length + 2) ∧
            ((v.ctl 0).msg 1 = (u.ctl 0).msg 1 ∨ (u.ctl 0).pc = pEndsD.length + 1 ∨ (u.ctl 0).pc = pEndsD.length + 5)) ∧
      (∀ (m : Msg), e = some (.env (.recv 0 m)) → v.ctl = u.ctl ∧ v.ref.ended 0 = u.ref.ended 0 ∧
          (m.qid = 0 → newestReceived v.ref 0 0 = some m) ∧
          (m.qid ≠ 0 → newestReceived v.ref 0 0 = newestReceived u.ref 0 0)) ∧
      (∀ (l : Loc), e = some (.env (.writeBack l)) → v.ctl = u.ctl ∧
          v.ref.ended 0 = u.ref.ended 0 ∧ newestReceived v.ref 0 0 = newestReceived u.ref 0 0) ∧
      (∀ (c : Ctx) (pc n cell w : Nat) (sc : List TChoice) (ds : Nat),
          e = some (.spec c pc n cell w sc ds) → v.ctl = u.ctl ∧ v.ref.ended 0 = u.ref.ended 0 ∧
            newestReceived v.ref 0 0 = newestReceived u.ref 0 0) ∧
      (∀ (cell w : Nat), e = some (.noise cell w) → v.ctl = u.ctl ∧
          v.ref.ended 0 = u.ref.ended 0 ∧
            newestReceived v.ref 0 0 = newestReceived u.ref 0 0) := by
    rcases hstep with hCStep | ⟨hve1, hve2⟩
    · exact ends_class hf hc hu hCStep
    · subst hve1
      subst hve2
      refine ⟨hu, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd hcon
        cases hcon
      · intro m hcon
        cases hcon
      · intro l hcon
        cases hcon
      · intro c pc n cell w sc ds hcon
        cases hcon
      · intro cell w hcon
        cases hcon
  have hphase0 := hu.2.2.2.2.2
  rcases hstep with hCStep | ⟨hve1, hve2⟩
  · cases e with
    | none =>
      cases hCStep
    | some ev =>
      cases ev with
      | act c r vv d' cell w rd =>
        have hc0 : c = 0 := by
          cases hCStep with
          | act _ _ hstarted _ _ _ =>
            exact started_eq_zero_core hu.1 hstarted
        subst hc0
        have hfacts := ends_act_facts hu hCStep
        have hclause := hclass.2.1 _ _ _ _ _ _ rfl
        have hphase0 := hu.2.2.2.2.2
        rcases hphase0 with ⟨hpc, -, -, hendPred, -⟩ | ⟨hpc, -, -, hendPred, -⟩ |
          ⟨hpc, -, -, hendPred, -⟩ | ⟨hpc, hend2, hmsg2, hendPred, -⟩ |
          ⟨hpc, -, -, hendPred, -⟩ | ⟨hpc, -, -, hendPred, -⟩ |
          ⟨hpc, -, -, hendPred, -⟩ | ⟨hpc, -, -, hendPred, -⟩ |
          ⟨hpc, -, -, hendPred, -⟩
        · -- ask
          have hpcSucc := (hfacts.2.1 hpc).1
          have hnsucc := hclause.1
          have hendSucc :=
            ends_act_ended hu hCStep
              (by rw [hpc]; omega)
          have hn0 : newestReceived u.ref 0 0 = none :=
            hpc2new hpc
          have hBeq : endsB v = 1 / 2 := by
            simp only [endsB, hendSucc, hendPred, hpcSucc, hnsucc, hn0,
              ↓reduceIte, Bool.false_eq_true, show ¬(pEndsD.length + 1 = pEndsD.length) by omega]
          have hBeqPred : endsB u = 1 / 2 := by
            simp only [endsB, hendPred, hpc, ↓reduceIte, Bool.false_eq_true]
          rw [hBeq, hBeqPred]
        · -- take
          have hpcSucc := hfacts.2.2.1 hpc
          have hmsgSucc :=
            hfacts.2.2.2.2.2.2.2.2.2 (Or.inl hpc)
          have hendSucc :=
            ends_act_ended hu hCStep
              (by rw [hpc]; omega)
          cases hnew : newestReceived u.ref 0 0 with
          | none =>
            have hBeq : endsB v = 0 := by
              simp only [endsB, hendSucc, hendPred, hpcSucc, hmsgSucc, hnew,
                Option.elim_none, ↓reduceIte, Bool.false_eq_true,
                show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
                show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega]
            have hBeqPred : endsB u = 1 / 2 := by
              simp only [endsB, hendPred, hpc, hnew, ↓reduceIte, Bool.false_eq_true,
                show ¬(pEndsD.length + 1 = pEndsD.length) by omega]
            rw [hBeq, hBeqPred]
            norm_num
          | some m =>
            by_cases hp0 : m.payload = 0
            · have hBeq : endsB v = 0 := by
                simp only [endsB, hendSucc, hendPred, hpcSucc, hmsgSucc, hnew,
                  Option.elim_some, hp0, ↓reduceIte, Bool.false_eq_true,
                  show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
                  show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega]
              have hBeqPred : endsB u = 0 := by
                simp only [endsB, hendPred, hpc, hnew, hp0, ↓reduceIte,
                  Bool.false_eq_true, show ¬(pEndsD.length + 1 = pEndsD.length) by omega]
              rw [hBeq, hBeqPred]
            · have hBeq : endsB v = 1 := by
                simp only [endsB, hendSucc, hendPred, hpcSucc, hmsgSucc, hnew,
                  Option.elim_some, hp0, ↓reduceIte, Bool.false_eq_true,
                  show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
                  show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega]
              have hBeqPred : endsB u = 1 := by
                simp only [endsB, hendPred, hpc, hnew, hp0, ↓reduceIte,
                  Bool.false_eq_true, show ¬(pEndsD.length + 1 = pEndsD.length) by omega]
              rw [hBeq, hBeqPred]
        · -- message payload
          have hpcSucc := hfacts.2.2.2.1 hpc
          have hmsgEq : (v.ctl 0).msg 1 = (u.ctl 0).msg 1 := by
            rcases hclause.2.2.2 with h | hpc37
            · exact h
            · cases hpc37 with
              | inl h37 => exact absurd (hpc.symm.trans h37) (by omega)
              | inr h37 => exact absurd (hpc.symm.trans h37) (by omega)
          have hregSucc : (v.ctl 0).reg 2 =
              ((v.ctl 0).msg 1).elim 0 Msg.payload := by
            have hphase1 := hclass.1.2.2.2.2.2
            rcases hphase1 with ⟨hpcE, -, -, -, -⟩ | ⟨hpcE, -, -, -, -⟩ |
              ⟨hpcE, -, -, -, -⟩ | ⟨hpcE, hregE, -, -, -⟩ | ⟨hpcE, -, -, -, -⟩ |
              ⟨hpcE, -, -, -, -⟩ | ⟨hpcE, -, -, -, -⟩ | ⟨hpcE, -, -, -, -⟩ |
              ⟨hpcE, -, -, -, -⟩
            · exact absurd (hpcE.symm.trans hpcSucc) (by omega)
            · exact absurd (hpcE.symm.trans hpcSucc) (by omega)
            · exact absurd (hpcE.symm.trans hpcSucc) (by omega)
            · exact hregE
            · exact absurd (hpcE.symm.trans hpcSucc) (by omega)
            · exact absurd (hpcE.symm.trans hpcSucc) (by omega)
            · exact absurd (hpcE.symm.trans hpcSucc) (by omega)
            · exact absurd (hpcE.symm.trans hpcSucc) (by omega)
            · exact absurd (hpcE.symm.trans hpcSucc) (by omega)
          have hendSucc :=
            ends_act_ended hu hCStep
              (by rw [hpc]; omega)
          cases hmsg1 : (u.ctl 0).msg 1 with
          | none =>
            simp only [endsB, hendSucc, hendPred, hpc, hpcSucc, hregSucc, hmsgEq, hmsg1,
              ↓reduceIte, Bool.false_eq_true,
              show ¬((5 : Nat) = 2) by omega, show ¬((5 : Nat) = 3) by omega,
              show ¬((5 : Nat) = 4) by omega,
              show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
              show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega]
            exact le_rfl
          | some m =>
            by_cases hp0 : m.payload = 0
            · simp only [endsB, hendSucc, hendPred, hpc, hpcSucc, hregSucc, hmsgEq, hmsg1, hp0,
                ↓reduceIte, Bool.false_eq_true,
                show ¬((5 : Nat) = 2) by omega, show ¬((5 : Nat) = 3) by omega,
                show ¬((5 : Nat) = 4) by omega,
              show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
              show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega]
              exact le_rfl
            · simp only [endsB, hendSucc, hendPred, hpc, hpcSucc, hregSucc, hmsgEq, hmsg1, hp0,
                ↓reduceIte, Bool.false_eq_true,
                show ¬((5 : Nat) = 2) by omega, show ¬((5 : Nat) = 3) by omega,
                show ¬((5 : Nat) = 4) by omega,
              show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
              show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega]
              exact le_rfl
        · -- branch
          have hendSucc :=
            ends_act_ended hu hCStep
              (by rw [hpc]; omega)
          have hregEq : (v.ctl 0).reg 2 =
              (u.ctl 0).reg 2 := by
            rcases hclause.2.2.1 with h | h
            · exact h
            · omega
          by_cases hreg0 : (u.ctl 0).reg 2 = 0
          · have hpcSucc := (hfacts.2.2.2.2.1 hpc).1 hreg0
            simp only [endsB, hendSucc, hendPred, hpc, hpcSucc, hreg0, hregEq,
              ↓reduceIte, Bool.false_eq_true,
              show ¬((6 : Nat) = 2) by omega, show ¬((6 : Nat) = 3) by omega,
              show ¬((6 : Nat) = 4) by omega, show ¬((6 : Nat) = 5) by omega,
              show ¬((5 : Nat) = 2) by omega, show ¬((5 : Nat) = 3) by omega,
              show ¬((5 : Nat) = 4) by omega]
            exact le_rfl
          · have hpcSucc := (hfacts.2.2.2.2.1 hpc).2 hreg0
            simp only [endsB, hendSucc, hendPred, hpc, hpcSucc, hreg0, hregEq,
              ↓reduceIte, Bool.false_eq_true,
              show ¬((7 : Nat) = 2) by omega, show ¬((7 : Nat) = 3) by omega,
              show ¬((7 : Nat) = 4) by omega, show ¬((7 : Nat) = 5) by omega,
              show ¬(pEndsD.length + 1 = pEndsD.length) by omega,
              show ¬((5 : Nat) = 2) by omega, show ¬((5 : Nat) = 3) by omega,
              show ¬((5 : Nat) = 4) by omega]
            exact le_rfl
        · -- stop
          have hendSuccT : v.ref.ended 0 = true := by
            cases hCStep with
            | act hfin2 hout2 hstarted2 hended2 hinstr2 hexec2 =>
              rw [hpc, ends_instr_elab] at hinstr2
              simp only [show ¬(pEndsD.length + 4 = pEndsD.length) by omega,
                show ¬(pEndsD.length + 4 = pEndsD.length + 1) by omega,
                show ¬(pEndsD.length + 4 = pEndsD.length + 2) by omega,
                show ¬(pEndsD.length + 4 = pEndsD.length + 3) by omega,
                ↓reduceIte, Option.some.injEq] at hinstr2
              subst hinstr2
              cases hexec2
              show upd u.ref.ended 0 true 0 = true
              exact updAtSelf _ _ _
          have hBeq : endsB v = 0 := by
            simp only [endsB, hendSuccT, ↓reduceIte]
          rw [hBeq]
          exact endsB_nonneg
        · -- loop take `7 → 8`
          have hBeq : endsB v = 1 := by
            have hpcSucc := hfacts.2.2.2.2.2.2.1 hpc
            have hendSucc :=
              ends_act_ended hu hCStep
                (by rw [hpc]; omega)
            simp only [endsB, hendSucc, hendPred, hpcSucc, ↓reduceIte,
              Bool.false_eq_true, show ¬(pEndsD.length + 6 = pEndsD.length) by omega,
              show ¬(pEndsD.length + 6 = pEndsD.length + 1) by omega,
              show ¬(pEndsD.length + 6 = pEndsD.length + 2) by omega,
              show ¬(pEndsD.length + 6 = pEndsD.length + 3) by omega,
              show ¬(pEndsD.length + 6 = pEndsD.length + 4) by omega]
          have hBeqPred : endsB u = 1 := by
            simp only [endsB, hendPred, hpc, ↓reduceIte, Bool.false_eq_true,
              show ¬(pEndsD.length + 5 = pEndsD.length) by omega,
              show ¬(pEndsD.length + 5 = pEndsD.length + 1) by omega,
              show ¬(pEndsD.length + 5 = pEndsD.length + 2) by omega,
              show ¬(pEndsD.length + 5 = pEndsD.length + 3) by omega,
              show ¬(pEndsD.length + 5 = pEndsD.length + 4) by omega]
          rw [hBeqPred, hBeq]
        · -- send `8 → 9`
          have hBeq : endsB v = 1 := by
            have hpcSucc := hfacts.2.2.2.2.2.2.2.1 hpc
            have hendSucc :=
              ends_act_ended hu hCStep
                (by rw [hpc]; omega)
            simp only [endsB, hendSucc, hendPred, hpcSucc, ↓reduceIte,
              Bool.false_eq_true, show ¬(pEndsD.length + 7 = pEndsD.length) by omega,
              show ¬(pEndsD.length + 7 = pEndsD.length + 1) by omega,
              show ¬(pEndsD.length + 7 = pEndsD.length + 2) by omega,
              show ¬(pEndsD.length + 7 = pEndsD.length + 3) by omega,
              show ¬(pEndsD.length + 7 = pEndsD.length + 4) by omega]
          have hBeqPred : endsB u = 1 := by
            simp only [endsB, hendPred, hpc, ↓reduceIte, Bool.false_eq_true,
              show ¬(pEndsD.length + 6 = pEndsD.length) by omega,
              show ¬(pEndsD.length + 6 = pEndsD.length + 1) by omega,
              show ¬(pEndsD.length + 6 = pEndsD.length + 2) by omega,
              show ¬(pEndsD.length + 6 = pEndsD.length + 3) by omega,
              show ¬(pEndsD.length + 6 = pEndsD.length + 4) by omega]
          rw [hBeqPred, hBeq]
        · -- jump `13 → 11`
          have hBeq : endsB v = 1 := by
            have hpcSucc := hfacts.2.2.2.2.2.2.2.2.1 hpc
            have hendSucc :=
              ends_act_ended hu hCStep
                (by rw [hpc]; omega)
            simp only [endsB, hendSucc, hendPred, hpcSucc, ↓reduceIte,
              Bool.false_eq_true, show ¬(pEndsD.length + 5 = pEndsD.length) by omega,
              show ¬(pEndsD.length + 5 = pEndsD.length + 1) by omega,
              show ¬(pEndsD.length + 5 = pEndsD.length + 2) by omega,
              show ¬(pEndsD.length + 5 = pEndsD.length + 3) by omega,
              show ¬(pEndsD.length + 5 = pEndsD.length + 4) by omega]
          have hBeqPred : endsB u = 1 := by
            simp only [endsB, hendPred, hpc, ↓reduceIte, Bool.false_eq_true,
              show ¬(pEndsD.length + 7 = pEndsD.length) by omega,
              show ¬(pEndsD.length + 7 = pEndsD.length + 1) by omega,
              show ¬(pEndsD.length + 7 = pEndsD.length + 2) by omega,
              show ¬(pEndsD.length + 7 = pEndsD.length + 3) by omega,
              show ¬(pEndsD.length + 7 = pEndsD.length + 4) by omega]
          rw [hBeqPred, hBeq]
        · -- ended at the stop: no acting step
          cases hCStep with
          | act _ _ _ hended _ _ =>
            rw [hendPred] at hended
            cases hended
      | env r =>
        cases r with
        | recv c m =>
          cases hCStep with
          | env hout =>
            have hstarted : u.ref.started c = true := hout.1
            have hc0 : c = 0 := started_eq_zero_core hu.1 hstarted
            subst hc0
            have hclause := hclass.2.2.1 m rfl
            have hq : m.qid ≠ 0 := by
              intro hq0
              have hrnd2 : randomDraw (Decl.ofText p_ends)
                  (some (.env (.recv 0 m))) = some (0, m, [1, 1]) := by
                simp only [randomDraw, hq0, ends_decl_random_cases, ↓reduceIte,
                  show ¬(([1, 1] : List Nat) = []) from List.cons_ne_nil 1 [1]]
              rw [hrnd2] at hrnd
              cases hrnd
            have hpcEq := congrArg (fun f => (f 0).pc) hclause.1
            have hmsgEq := congrArg (fun f => (f 0).msg 1) hclause.1
            have hregEq := congrArg (fun f => (f 0).reg 2) hclause.1
            simp only [endsB, hclause.2.1, hpcEq, hmsgEq, hregEq, hclause.2.2.2 hq]
            exact le_rfl
        | crash =>
          exact absurd (rfl : Choice.byHardware (some (.env .crash), v) = true) hby
        | writeBack l =>
          cases hCStep with
          | env hout =>
            have hclause := hclass.2.2.2.1 l rfl
            have hpcEq := congrArg (fun f => (f 0).pc) hclause.1
            have hmsgEq := congrArg (fun f => (f 0).msg 1) hclause.1
            have hregEq := congrArg (fun f => (f 0).reg 2) hclause.1
            simp only [endsB, hclause.2.1, hpcEq, hmsgEq, hregEq, hclause.2.2]
            exact le_rfl
        | fault l v =>
          cases hCStep with
          | env hout =>
            have hf2 : hw.faults = true := hout.1
            rw [hf] at hf2
            cases hf2
        | access c cap ev au dur =>
          cases hCStep with
          | env hout =>
            have h1 : (Decl.ofText p_ends).outside c = true := hout.1
            rw [ends_decl_outside] at h1
            cases h1
        | alloc c base size label kind purpose dur layout exec shp =>
          cases hCStep with
          | env hout =>
            have h1 : (Decl.ofText p_ends).outside c = true := hout.1
            rw [ends_decl_outside] at h1
            cases h1
        | grant c d' cap au =>
          cases hCStep with
          | env hout =>
            have h1 : (Decl.ofText p_ends).outside c = true := hout.1
            rw [ends_decl_outside] at h1
            cases h1
        | share c d' cap =>
          cases hCStep with
          | env hout =>
            have h1 : (Decl.ofText p_ends).outside c = true := hout.1
            rw [ends_decl_outside] at h1
            cases h1
        | _ =>
          cases hCStep with
          | env hout =>
            simp only [OutsideStep] at hout <;> first
              | (rw [ends_decl_outside] at hout; first | cases hout.1 | cases hout)
              | (obtain ⟨c, ev, hm, -⟩ := hout.2
                 have hpend : u.ref.devPending = [] := hu.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                 rw [hpend] at hm
                 cases hm)
      | spec c pc n cell w sc ds =>
        cases hCStep with
        | spec hfin hout hstarted hended hpcEq hwin htrans =>
          have hc0 : c = 0 := started_eq_zero_core hu.1 hstarted
          subst hc0
          have hclause := hclass.2.2.2.2.1 0 pc n
            (hw.timingCell (u.ref.dom 0)) w sc ds rfl
          have hpcEq2 := congrArg (fun f => (f 0).pc) hclause.1
          have hmsgEq := congrArg (fun f => (f 0).msg 1) hclause.1
          have hregEq := congrArg (fun f => (f 0).reg 2) hclause.1
          simp only [endsB, hclause.2.1, hpcEq2, hmsgEq, hregEq, hclause.2.2]
          exact le_rfl
      | noise cell w =>
        have hclause := hclass.2.2.2.2.2 cell w rfl
        have hpcEq := congrArg (fun f => (f 0).pc) hclause.1
        have hmsgEq := congrArg (fun f => (f 0).msg 1) hclause.1
        have hregEq := congrArg (fun f => (f 0).reg 2) hclause.1
        simp only [endsB, hclause.2.1, hpcEq, hmsgEq, hregEq, hclause.2.2]
        exact le_rfl
      | glitch c pc r' v cap =>
        cases hCStep with
        | glitch hfin hcpu hout hstarted hended =>
          rw [hc] at hcpu
          cases hcpu
  rw [hve2]

end Gabbro.Core.Goal.M1
