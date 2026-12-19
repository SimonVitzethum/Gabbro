module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.PotentialEndsB
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw
public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.ProbTerm
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The supermartingale step of `p_ends` over B (assignment K3-W8, continuation
  r4): at a reached chain the potential `endsVal` does not rise in expectation.
  Without a draw the new event is no answer to question `0`, so the ended, loop
  and answer states persist and the potential only falls. At the fair draw the
  values `0` and `1` average to the pre-draw `1/2`; if an answer already stands
  in the execution, `OncePerAsk` with at most one ask excludes a second draw.
-/

/-- The potential step: no rise without a draw, and the draw averages to at most
    the potential. -/
theorem endsVal_step_none {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_ends h) {A : AdversaryB}
    (hvalid : A.ValidF true (M.execsB p_ends h) (M.decl p_ends) (M.initDom p_ends))
    (honce : A.OncePerAskF true (M.decl p_ends) (M.initDom p_ends)) :
    ∀ hh, ReachedBF true (M.decl p_ends) (M.initDom p_ends) A hh →
      rndB (M.decl p_ends) (M.initDom p_ends) hh (A hh) = none →
        endsVal (lastExec (M.initDom p_ends) (beforeHwB (hh ++ [A hh]))) ≤
          endsVal (lastExec (M.initDom p_ends) (beforeHwB hh)) := by
  classical
  have hrand0 : (M.decl p_ends).random 0 = [1, 1] := pEnds_random.1
  have hyE : ∀ {hh : List Execution}, ReachedBF true (M.decl p_ends) (M.initDom p_ends) A hh →
      M.execsB p_ends h (lastExec (M.initDom p_ends) (beforeHwB hh)) ∧
      (∀ i, (lastExec (M.initDom p_ends) (beforeHwB hh)).event i ≠ some .crash) := by
    intro hh hr
    by_cases hne : beforeHwB hh = []
    · have hyEq : lastExec (M.initDom p_ends) (beforeHwB hh) =
          Execution.ofList [] (M.initDom p_ends) none := by
        rw [hne]
        rfl
      rw [hyEq]
      refine ⟨pEnds_execsB_empty hE hrows, fun i hi => ?_⟩
      cases hi
    · have hmem1 : lastExec (M.initDom p_ends) (beforeHwB hh) ∈ beforeHwB hh :=
        lastExec_mem hne
      have hmem : lastExec (M.initDom p_ends) (beforeHwB hh) ∈ hh :=
        List.takeWhile_subset _ hmem1
      exact ⟨reached_mem_execs hvalid hr hmem, mem_beforeHwB_crashfree hmem1⟩
  intro hh hr
  obtain ⟨hyE', hycf'⟩ := hyE hr
  have htr : ∀ {z : Execution} {y0 : Execution} {P : Ev → Prop},
      (∀ i, i < y0.size → z.event i = y0.event i) →
      (∀ i, z.event i ≠ none → i ≤ y0.size) →
      (∃ i, ∃ e, z.event i = some e ∧ P e) →
      (∃ i, ∃ e, y0.event i = some e ∧ P e) ∨ (∃ e, z.event y0.size = some e ∧ P e) := by
    intro z y0 P hpre hzbound hz
    obtain ⟨i, e, hi, hP⟩ := hz
    have hi2 : i ≤ y0.size := hzbound i (by rw [hi]; exact Option.some_ne_none e)
    by_cases hlt : i < y0.size
    · exact Or.inl ⟨i, e, by rw [← hpre i hlt]; exact hi, hP⟩
    · have hieq : i = y0.size := by omega
      subst hieq
      exact Or.inr ⟨e, hi, hP⟩
  have hlast : ∀ (l : List Execution) (z : Execution),
      lastExec (M.initDom p_ends) (l ++ [z]) = z := by
    intro l z
    simp only [lastExec, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.getD_some]
  intro hrnd
  obtain ⟨hExtF, hSizeF, hEF⟩ := hvalid hh 0 hr (by rw [Gabbro.Core.Goal.M1.ProbFresh.rndBF_true, hrnd]; exact drawable_none 0)
  have hzsize : (A hh).size = (lastExec (M.initDom p_ends) hh).size + 1 := by
    have h2 : (fillB (M.initDom p_ends) hh (A hh) 0).size = (A hh).size := by
      unfold fillB
      cases hne2 : newEvent (M.initDom p_ends) hh (A hh) with
      | none => rfl
      | some e =>
        cases e <;> rfl
    have h2' : (fillBF true (M.initDom p_ends) hh (A hh) 0).size = (A hh).size := by
      rw [Gabbro.Core.Goal.M1.ProbFresh.fillBF_true]
      exact h2
    omega
  have hzpreF : ∀ i, i ≠ (lastExec (M.initDom p_ends) hh).size →
      (A hh).event i = (fillBF true (M.initDom p_ends) hh (A hh) 0).event i := by
    intro i hi
    rw [Gabbro.Core.Goal.M1.ProbFresh.fillBF_true]
    unfold fillB
    cases hne : newEvent (M.initDom p_ends) hh (A hh) with
    | none => rfl
    | some e =>
      cases e with
      | recv c m =>
        simp only [hzsize, Nat.add_sub_cancel_right, hi, ↓reduceIte]
      | _ => rfl
  have hzpre : ∀ i, i < (lastExec (M.initDom p_ends) hh).size →
      (A hh).event i = (lastExec (M.initDom p_ends) hh).event i := by
    intro i hi
    rw [hzpreF i (by omega)]
    exact hExtF.2.2.1 i hi
  have hzbound : ∀ i, (A hh).event i ≠ none → i ≤ (lastExec (M.initDom p_ends) hh).size := by
    intro i hi
    by_contra hgt
    push_neg at hgt
    have hlt : i < (fillBF true (M.initDom p_ends) hh (A hh) 0).size :=
      (hEF.1.1.domain i).mp (by
        rw [← hzpreF i (by omega)]
        cases h2 : (A hh).event i with
        | none => exact absurd h2 hi
        | some e => rfl)
    omega
  have hnewEv : newEvent (M.initDom p_ends) hh (A hh) =
      (A hh).event (lastExec (M.initDom p_ends) hh).size := by
    unfold newEvent
    rw [hzsize]
    simp only [Nat.lt_succ_self, Nat.add_sub_cancel_right, ↓reduceIte]
  have hneRecv0 : ∀ m, (A hh).event (lastExec (M.initDom p_ends) hh).size ≠
      some (.recv 0 m) ∨ m.qid ≠ 0 := by
    intro m
    by_cases hq : m.qid = 0
    · refine Or.inl ?_
      intro hev
      have hrnd2 : rndB (M.decl p_ends) (M.initDom p_ends) hh (A hh) =
          some ((M.decl p_ends).random 0) := by
        unfold rndB
        rw [hnewEv, hev]
        show (if (M.decl p_ends).random m.qid = [] then none
          else some ((M.decl p_ends).random m.qid)) = some ((M.decl p_ends).random 0)
        rw [hq, if_neg (show ¬ ((M.decl p_ends).random 0 = []) from by
          rw [hrand0]
          exact List.cons_ne_nil _ _)]
      rw [hrand0] at hrnd2
      rw [hrnd] at hrnd2
      cases hrnd2
    · exact Or.inr hq
  rcases beforeHwB_append_cases hh (A hh) with hleft | ⟨hbh, happ⟩
  · exact le_of_eq (by rw [hleft])
  · have hΦ : endsVal (lastExec (M.initDom p_ends) (beforeHwB (hh ++ [A hh]))) =
        endsVal (A hh) := by
      rw [happ, hlast]
    have hΦ0 : endsVal (lastExec (M.initDom p_ends) (beforeHwB hh)) =
        endsVal (lastExec (M.initDom p_ends) hh) := by rw [hbh]
    rw [hΦ, hΦ0]
    rw [hbh] at hyE'
    have hy0E : M.execsB p_ends h (lastExec (M.initDom p_ends) hh) := hyE'
    have htrEnd : (∃ i, (lastExec (M.initDom p_ends) hh).event i = some (.endCtx 0)) →
        ∃ i, (A hh).event i = some (.endCtx 0) := by
      intro hend
      obtain ⟨i, hi⟩ := hend
      have hlt : i < (lastExec (M.initDom p_ends) hh).size :=
        (hy0E.1.1.domain i).mp (by rw [hi]; exact Option.isSome_some)
      exact ⟨i, by rw [hzpre i hlt]; exact hi⟩
    have htrBad : endsBadRecv (A hh) →
        endsBadRecv (lastExec (M.initDom p_ends) hh) ∨
        ∃ m, (A hh).event (lastExec (M.initDom p_ends) hh).size = some (.recv 0 m) ∧
          m.qid = 0 ∧ m.payload ≠ 0 := by
      intro hbadz
      obtain ⟨j, m, hj, hqid, hpay⟩ := hbadz
      rcases htr (P := fun e => ∃ m', e = .recv 0 m' ∧ m'.qid = 0 ∧ m'.payload ≠ 0) hzpre hzbound ⟨j,
        .recv 0 m, hj, m, rfl, hqid, hpay⟩ with h1 | ⟨e, he, m2, he2, hqid2, hpay2⟩
      · obtain ⟨i, e2, hi2, m3, he3, hqid3, hpay3⟩ := h1
        rw [he3] at hi2
        exact Or.inl ⟨i, m3, hi2, hqid3, hpay3⟩
      · rw [he2] at he
        exact Or.inr ⟨m2, he, hqid2, hpay2⟩
    have htrRecv : (∃ j m, (A hh).event j = some (.recv 0 m) ∧ m.qid = 0) →
        (∃ j m, (lastExec (M.initDom p_ends) hh).event j = some (.recv 0 m) ∧ m.qid = 0) ∨
        ∃ m, (A hh).event (lastExec (M.initDom p_ends) hh).size = some (.recv 0 m) ∧
          m.qid = 0 := by
      intro hrecvz
      obtain ⟨j, m, hj, hqid⟩ := hrecvz
      rcases htr (P := fun e => ∃ m', e = .recv 0 m' ∧ m'.qid = 0) hzpre hzbound ⟨j, .recv 0 m, hj, m, rfl,
        hqid⟩ with h1 | ⟨e, he, m2, he2, hqid2⟩
      · obtain ⟨i, e2, hi2, m3, he3, hqid3⟩ := h1
        rw [he3] at hi2
        exact Or.inl ⟨i, m3, hi2, hqid3⟩
      · rw [he2] at he
        exact Or.inr ⟨m2, he, hqid2⟩
    by_cases hend : ∃ i, (lastExec (M.initDom p_ends) hh).event i = some (.endCtx 0)
    · rw [endsVal_of_ended (x := lastExec (M.initDom p_ends) hh) hend,
        endsVal_of_ended (x := A hh) (htrEnd hend)]
    · by_cases hbad : endsBadRecv (lastExec (M.initDom p_ends) hh)
      · rw [endsVal_of_bad hend hbad]
        exact endsVal_le_one _
      · by_cases hrecv : ∃ j m, (lastExec (M.initDom p_ends) hh).event j =
            some (.recv 0 m) ∧ m.qid = 0
        · rw [endsVal_of_recv0 hend hbad hrecv]
          by_cases hendz : ∃ i, (A hh).event i = some (.endCtx 0)
          · rw [endsVal_of_ended hendz]
          · by_cases hbadz : endsBadRecv (A hh)
            · exfalso
              rcases htrBad hbadz with hb1 | ⟨m, he, hqid2, -⟩
              · exact hbad hb1
              · rcases hneRecv0 m with hne | hne
                · exact absurd he hne
                · exact hne hqid2
            · rw [endsVal_of_recv0 hendz hbadz (by
                obtain ⟨j, m, hj, hqid⟩ := hrecv
                have hjlt : j < (lastExec (M.initDom p_ends) hh).size :=
                  (hy0E.1.1.domain j).mp (by rw [hj]; exact Option.isSome_some)
                exact ⟨j, m, by rw [hzpre j hjlt]; exact hj, hqid⟩)]
        · rw [endsVal_of_none hend hbad hrecv]
          by_cases hendz : ∃ i, (A hh).event i = some (.endCtx 0)
          · rw [endsVal_of_ended hendz]
            norm_num
          · by_cases hbadz : endsBadRecv (A hh)
            · exfalso
              rcases htrBad hbadz with hb1 | ⟨m, he, hqid2, -⟩
              · exact hbad hb1
              · rcases hneRecv0 m with hne | hne
                · exact absurd he hne
                · exact hne hqid2
            · by_cases hrecvz : ∃ j m, (A hh).event j = some (.recv 0 m) ∧ m.qid = 0
              · exfalso
                rcases htrRecv hrecvz with hr1 | ⟨m, he, hqid2⟩
                · exact hrecv hr1
                · rcases hneRecv0 m with hne | hne
                  · exact absurd he hne
                  · exact hne hqid2
              · rw [endsVal_of_none hendz hbadz hrecvz]

end Gabbro.Core.Goal.M1.ProbB
