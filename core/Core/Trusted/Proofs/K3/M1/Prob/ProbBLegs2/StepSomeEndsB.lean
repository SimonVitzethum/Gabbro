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
theorem endsVal_step_some {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_ends h) {A : AdversaryB}
    (hvalid : A.ValidF true (M.execsB p_ends h) (M.decl p_ends) (M.initDom p_ends))
    (honce : A.OncePerAskF true (M.decl p_ends) (M.initDom p_ends)) :
    ∀ hh, ReachedBF true (M.decl p_ends) (M.initDom p_ends) A hh →
      ∀ ws, rndB (M.decl p_ends) (M.initDom p_ends) hh (A hh) = some ws →
        ((List.range ws.length).map fun d =>
          ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
            endsVal (lastExec (M.initDom p_ends)
              (beforeHwB (hh ++ [fillB (M.initDom p_ends) hh (A hh) d])))).sum ≤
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
  intro ws hrndws
  have hnew : ∃ c m, newEvent (M.initDom p_ends) hh (A hh) = some (.recv c m) ∧
      (M.decl p_ends).random m.qid = ws ∧ (M.decl p_ends).random m.qid ≠ [] := by
    unfold rndB at hrndws
    cases hne : newEvent (M.initDom p_ends) hh (A hh) with
    | none => rw [hne] at hrndws; cases hrndws
    | some e =>
      cases e with
      | recv c m =>
        by_cases hr0 : (M.decl p_ends).random m.qid = []
        · simp only [hne, hr0, ↓reduceIte] at hrndws
          cases hrndws
        · refine ⟨c, m, rfl, ?_, hr0⟩
          simp only [hne, if_neg hr0] at hrndws
          exact Option.some.inj hrndws
      | _ =>
        rw [hne] at hrndws
        cases hrndws
  obtain ⟨c, m, hne, hrand, hrne⟩ := hnew
  have hqid0 : m.qid = 0 := by
    by_contra hq
    exact hrne (pEnds_random.2 m.qid hq)
  have hws : ws = [1, 1] := by
    rw [← hrand, hqid0]
    exact pEnds_random.1
  have hfill : ∀ d, d ≤ 1 →
      ((lastExec (M.initDom p_ends) hh).Extends (fillB (M.initDom p_ends) hh (A hh) d) ∧
        (fillB (M.initDom p_ends) hh (A hh) d).size =
          (lastExec (M.initDom p_ends) hh).size + 1 ∧
        M.execsB p_ends h (fillB (M.initDom p_ends) hh (A hh) d)) := by
    intro d hd
    have hdlen : d < ws.length := by rw [hws]; simp only [List.length_cons, List.length_nil]; omega
    have hget : 0 < ws.getD d 0 := by
      rw [hws]
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact Nat.one_pos
      · exact Nat.one_pos
    obtain ⟨hExtF, hSizeF, hEF⟩ := hvalid hh d hr (by rw [Gabbro.Core.Goal.M1.ProbFresh.rndBF_true, hrndws]; exact drawable_some hdlen hget)
    exact ⟨hExtF, hSizeF, hEF⟩
  have hzsizeA : (A hh).size = (lastExec (M.initDom p_ends) hh).size + 1 := by
    have h1 := (hfill 0 (by omega)).2.1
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
  have hfillEv : ∀ d, (fillB (M.initDom p_ends) hh (A hh) d).event
      (lastExec (M.initDom p_ends) hh).size = some (.recv c {m with payload := d}) := by
    intro d
    have hlastidx : (A hh).size - 1 = (lastExec (M.initDom p_ends) hh).size := by omega
    simp only [fillB, hne, hlastidx, ↓reduceIte]
  have hc0 : c = 0 := by
    have hform := (pEnds_b_class hE hrows (hfill 0 (by omega)).2.2).1
      (lastExec (M.initDom p_ends) hh).size _ (hfillEv 0)
    rcases hform with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m2, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩
    · cases heq
    · cases heq
    · cases heq
    · simp only [Option.some.injEq, Ev.recv.injEq] at heq
      exact heq.1
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
  have hgoodiff : ∀ d1 d2, (∀ i, (fillB (M.initDom p_ends) hh (A hh) d1).event i ≠
        some .crash ∧ ∀ l v, (fillB (M.initDom p_ends) hh (A hh) d1).event i ≠
          some (.fault l v)) →
      ∀ i, (fillB (M.initDom p_ends) hh (A hh) d2).event i ≠ some .crash ∧
        ∀ l v, (fillB (M.initDom p_ends) hh (A hh) d2).event i ≠ some (.fault l v) := by
    intro d1 d2 hg2 i
    have heqEv : ∀ d, ∀ i, i ≠ (lastExec (M.initDom p_ends) hh).size →
        (fillB (M.initDom p_ends) hh (A hh) d).event i = (A hh).event i := by
      intro d i hi
      unfold fillB
      rw [hne]
      have hlastidx2 : (A hh).size - 1 = (lastExec (M.initDom p_ends) hh).size := by omega
      simp only [hlastidx2, hi, ↓reduceIte]
    by_cases hi2 : i = (lastExec (M.initDom p_ends) hh).size
    · subst hi2
      rw [hfillEv d2]
      exact ⟨fun hc => by simp only [Option.some.injEq, reduceCtorEq] at hc,
        fun l v hc => by simp only [Option.some.injEq, reduceCtorEq] at hc⟩
    · have h1 := hg2 i
      rw [heqEv d1 i hi2] at h1
      rw [heqEv d2 i hi2]
      exact h1
  by_cases hright : ∃ d, beforeHwB (hh ++ [fillB (M.initDom p_ends) hh (A hh) d]) =
      hh ++ [fillB (M.initDom p_ends) hh (A hh) d]
  · obtain ⟨d0, hd0⟩ := hright
    have hbh : beforeHwB hh = hh := by
      rcases beforeHwB_append_cases hh (fillB (M.initDom p_ends) hh (A hh) d0) with h1 | ⟨h1, -⟩
      · exfalso
        rw [hd0] at h1
        have hlen1 := congrArg List.length h1
        simp only [List.length_append, List.length_singleton] at hlen1
        have hle : (beforeHwB hh).length ≤ hh.length := length_takeWhile_le_ends hh
        omega
      · exact h1
    have hgood0 : ∀ i, (fillB (M.initDom p_ends) hh (A hh) d0).event i ≠ some .crash ∧
        ∀ l v, (fillB (M.initDom p_ends) hh (A hh) d0).event i ≠ some (.fault l v) := by
      have hmem : fillB (M.initDom p_ends) hh (A hh) d0 ∈
          List.takeWhile (fun x => decide (∀ i, x.event i ≠ some .crash ∧
            ∀ l v, x.event i ≠ some (.fault l v))) (hh ++ [fillB (M.initDom p_ends) hh (A hh) d0]) := by
        have h2 : (hh ++ [fillB (M.initDom p_ends) hh (A hh) d0]).takeWhile
            (fun x => decide (∀ i, x.event i ≠ some .crash ∧
              ∀ l v, x.event i ≠ some (.fault l v))) =
            hh ++ [fillB (M.initDom p_ends) hh (A hh) d0] := hd0
        exact h2.symm ▸ List.mem_append_right _ List.mem_cons_self
      have hdec := pos_of_mem_takeWhile_ends hmem
      exact decide_eq_true_eq.mp hdec
    have hgoodAll : ∀ d, d ≤ 1 → ∀ i,
        (fillB (M.initDom p_ends) hh (A hh) d).event i ≠ some .crash ∧
        ∀ l v, (fillB (M.initDom p_ends) hh (A hh) d).event i ≠ some (.fault l v) :=
      fun d hd => hgoodiff d0 d hgood0
    have happAll : ∀ d, d ≤ 1 →
        beforeHwB (hh ++ [fillB (M.initDom p_ends) hh (A hh) d]) =
          hh ++ [fillB (M.initDom p_ends) hh (A hh) d] := by
      intro d hd
      show (hh ++ [fillB (M.initDom p_ends) hh (A hh) d]).takeWhile _ = _
      rw [takeWhile_eq_self_ends]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have hx2 : x ∈ beforeHwB hh := by
          rw [hbh]
          exact hx
        have hx2' : x ∈ hh.takeWhile (fun x => decide (∀ i, x.event i ≠ some .crash ∧
            ∀ l v, x.event i ≠ some (.fault l v))) := hx2
        show decide (∀ i, x.event i ≠ some .crash ∧
          ∀ l v, x.event i ≠ some (.fault l v)) = true
        exact pos_of_mem_takeWhile_ends (p := fun x => decide (∀ i, x.event i ≠ some .crash ∧
          ∀ l v, x.event i ≠ some (.fault l v))) (a := x) (l := hh) hx2'
      · simp only [List.mem_singleton] at hx
        subst hx
        exact decide_eq_true_eq.mpr (hgoodAll d hd)
    have hy0E : M.execsB p_ends h (lastExec (M.initDom p_ends) hh) := by
      by_cases hne : hh = []
      · subst hne
        exact pEnds_execsB_empty hE hrows
      · have hmem : lastExec (M.initDom p_ends) hh ∈ hh := lastExec_mem hne
        exact reached_mem_execs hvalid hr hmem
    have hycf0 : ∀ i, (lastExec (M.initDom p_ends) hh).event i ≠ some .crash := by
      by_cases hne : hh = []
      · subst hne
        intro i hi
        cases hi
      · have hmem1 : lastExec (M.initDom p_ends) hh ∈ beforeHwB hh := by
          rw [hbh]
          exact lastExec_mem hne
        exact mem_beforeHwB_crashfree hmem1
    have htrd : ∀ {d : Nat}, d ≤ 1 → ∀ {P : Ev → Prop},
        (∀ i, i < (lastExec (M.initDom p_ends) hh).size →
          (fillB (M.initDom p_ends) hh (A hh) d).event i =
            (lastExec (M.initDom p_ends) hh).event i) →
        (∀ i, (fillB (M.initDom p_ends) hh (A hh) d).event i ≠ none →
          i ≤ (lastExec (M.initDom p_ends) hh).size) →
        (∃ i, ∃ e, (fillB (M.initDom p_ends) hh (A hh) d).event i = some e ∧ P e) →
        (∃ i, ∃ e, (lastExec (M.initDom p_ends) hh).event i = some e ∧ P e) ∨
        (∃ e, (fillB (M.initDom p_ends) hh (A hh) d).event
          (lastExec (M.initDom p_ends) hh).size = some e ∧ P e) :=
      by
        intro d hd P hpre hzbound hz
        exact htr hpre hzbound hz
    have hΦd : ∀ d, d ≤ 1 →
        endsVal (lastExec (M.initDom p_ends)
          (beforeHwB (hh ++ [fillB (M.initDom p_ends) hh (A hh) d]))) =
          endsVal (fillB (M.initDom p_ends) hh (A hh) d) := by
      intro d hd
      rw [happAll d hd, hlast]
    have hΦhh : endsVal (lastExec (M.initDom p_ends) (beforeHwB hh)) =
        endsVal (lastExec (M.initDom p_ends) hh) := by rw [hbh]
    have hsumForm : ((List.range ws.length).map fun d =>
        ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
          endsVal (lastExec (M.initDom p_ends)
            (beforeHwB (hh ++ [fillB (M.initDom p_ends) hh (A hh) d])))) =
        ((List.range ws.length).map fun d =>
          ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
            endsVal (fillB (M.initDom p_ends) hh (A hh) d)) := by
      refine List.map_congr_left ?_
      intro d hdmem
      have hd : d ≤ 1 := by
        have hlt : d < ws.length := List.mem_range.mp hdmem
        rw [hws] at hlt
        simp only [List.length_cons, List.length_nil] at hlt
        omega
      rw [hΦd d hd]
    rw [hsumForm, hΦhh]
    by_cases hend : ∃ i, (lastExec (M.initDom p_ends) hh).event i = some (.endCtx 0)
    · have hΦ0 : ∀ d, d ≤ 1 →
          endsVal (fillB (M.initDom p_ends) hh (A hh) d) = 0 := by
        intro d hd
        obtain ⟨hExtF, hSizeF, hEF⟩ := hfill d hd
        refine endsVal_of_ended ?_
        obtain ⟨i, hi⟩ := hend
        have hlt : i < (lastExec (M.initDom p_ends) hh).size :=
          (hy0E.1.1.domain i).mp (by rw [hi]; exact Option.isSome_some)
        exact ⟨i, by rw [hExtF.2.2.1 i hlt]; exact hi⟩
      rw [endsVal_of_ended hend]
      exact le_of_eq (sum_map_eq_zero_aux _ _ (fun d hdmem => by
        have hd : d ≤ 1 := by
          have hlt : d < ws.length := List.mem_range.mp hdmem
          rw [hws] at hlt
          simp only [List.length_cons, List.length_nil] at hlt
          omega
        rw [hΦ0 d hd, mul_zero]))
    · by_cases hbad : endsBadRecv (lastExec (M.initDom p_ends) hh)
      · have hΦ1 : ∀ d, d ≤ 1 →
            endsVal (fillB (M.initDom p_ends) hh (A hh) d) = 1 := by
          intro d hd
          obtain ⟨hExtF, hSizeF, hEF⟩ := hfill d hd
          refine endsVal_of_bad ?_ ?_
          · rintro ⟨i, hi⟩
            have hlt : i < (fillB (M.initDom p_ends) hh (A hh) d).size :=
              (hEF.1.1.domain i).mp (by rw [hi]; exact Option.isSome_some)
            have hpre : ∀ j, j < (lastExec (M.initDom p_ends) hh).size →
                (fillB (M.initDom p_ends) hh (A hh) d).event j =
                  (lastExec (M.initDom p_ends) hh).event j := hExtF.2.2.1
            have hzbound : ∀ j, (fillB (M.initDom p_ends) hh (A hh) d).event j ≠ none →
                j ≤ (lastExec (M.initDom p_ends) hh).size := by
              intro j hj
              by_contra hgt
              push_neg at hgt
              have hlt2 : j < (fillB (M.initDom p_ends) hh (A hh) d).size :=
                (hEF.1.1.domain j).mp (Option.isSome_iff_ne_none.mpr hj)
              omega
            rcases htrd (P := fun e => e = .endCtx 0) hd hpre hzbound
              ⟨i, .endCtx 0, hi, rfl⟩ with h1 | ⟨e, he, hP⟩
            · obtain ⟨i, e, hi2, heq⟩ := h1
              subst heq
              exact hend ⟨i, hi2⟩
            · rw [hfillEv d] at he
              cases he
              cases hP
          · obtain ⟨j, m, hj, hqid, hpay⟩ := hbad
            have hjlt : j < (lastExec (M.initDom p_ends) hh).size :=
              (hy0E.1.1.domain j).mp (by rw [hj]; exact Option.isSome_some)
            exact ⟨j, m, by rw [hExtF.2.2.1 j hjlt]; exact hj, hqid, hpay⟩
        rw [endsVal_of_bad hend hbad]
        have hsumEq : ((List.range ws.length).map fun d =>
            ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
              endsVal (fillB (M.initDom p_ends) hh (A hh) d)).sum = 1 := by
          have h1 : ∀ d ∈ List.range ws.length,
              endsVal (fillB (M.initDom p_ends) hh (A hh) d) = 1 := by
            intro d hdmem
            have hd : d ≤ 1 := by
              have hlt : d < ws.length := List.mem_range.mp hdmem
              rw [hws] at hlt
              simp only [List.length_cons, List.length_nil] at hlt
              omega
            exact hΦ1 d hd
          calc ((List.range ws.length).map fun d =>
                ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
                  endsVal (fillB (M.initDom p_ends) hh (A hh) d)).sum
              = ((List.range ws.length).map fun d =>
                  ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * 1).sum :=
                congrArg List.sum (List.map_congr_left (fun d hdmem => by rw [h1 d hdmem]))
            _ = 1 := by rw [hws]; exact sum_weighted_eq (ws := [1, 1]) (by norm_num) (1 : ℚ)
        rw [hsumEq]
      · by_cases hrecv : ∃ j m, (lastExec (M.initDom p_ends) hh).event j =
            some (.recv 0 m) ∧ m.qid = 0
        · exfalso
          have hrecvCount : 1 ≤ (lastExec (M.initDom p_ends) hh).countEv
              (fun e => match e with | .recv c' m' => c' == 0 && m'.qid == 0 | _ => false) := by
            obtain ⟨j, m, hj, hqid⟩ := hrecv
            have hjlt : j < (lastExec (M.initDom p_ends) hh).size :=
              (hy0E.1.1.domain j).mp (by rw [hj]; exact Option.isSome_some)
            have hmemF : j ∈ (List.range (lastExec (M.initDom p_ends) hh).size).filter
                (fun i => ((lastExec (M.initDom p_ends) hh).event i).any
                  (fun e => match e with | .recv c' m' => c' == 0 && m'.qid == 0 | _ => false)) := by
              refine List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, ?_⟩
              rw [hj]
              simp only [Option.any_some, hqid]
              decide
            exact List.length_pos_of_mem hmemF
          have haskCount : (lastExec (M.initDom p_ends) hh).countEv
              (fun e => match e with | .ask c' q => c' == 0 && q == 0 | _ => false) ≤ 1 :=
            (pEnds_b_class hE hrows hy0E).2.2 hycf0
          have hltOnce := honce hh 0 m hr (by rw [hc0] at hne; exact hne) (by
            rw [hqid0, hrand0]
            exact List.cons_ne_nil _ _)
          rw [hqid0] at hltOnce
          have hltOnce' : (lastExec (M.initDom p_ends) hh).countEv
              (fun e => match e with | .recv c' m' => c' == 0 && m'.qid == 0 | _ => false) <
              (lastExec (M.initDom p_ends) hh).countEv
                (fun e => match e with | .ask c' q => c' == 0 && q == 0 | _ => false) := hltOnce
          omega
        · have hΦ00 : endsVal (fillB (M.initDom p_ends) hh (A hh) 0) = 0 := by
            obtain ⟨hExtF0, -, hEF0⟩ := hfill 0 (by omega)
            have hpre0 : ∀ j, j < (lastExec (M.initDom p_ends) hh).size →
                (fillB (M.initDom p_ends) hh (A hh) 0).event j =
                  (lastExec (M.initDom p_ends) hh).event j := hExtF0.2.2.1
            have hzbound0 : ∀ j, (fillB (M.initDom p_ends) hh (A hh) 0).event j ≠ none →
                j ≤ (lastExec (M.initDom p_ends) hh).size := by
              intro j hj
              by_contra hgt
              push_neg at hgt
              have hlt2 : j < (fillB (M.initDom p_ends) hh (A hh) 0).size :=
                (hEF0.1.1.domain j).mp (Option.isSome_iff_ne_none.mpr hj)
              have hsz0 : (fillB (M.initDom p_ends) hh (A hh) 0).size =
                  (lastExec (M.initDom p_ends) hh).size + 1 := (hfill 0 (by omega)).2.1
              omega
            refine endsVal_of_recv0 ?_ ?_ ?_
            · rintro ⟨i, hi⟩
              rcases htrd (P := fun e => e = .endCtx 0) (by omega) hpre0 hzbound0 ⟨i, .endCtx 0, hi,
                rfl⟩ with h1 | ⟨e, he, hP⟩
              · obtain ⟨i, e, hi2, heq⟩ := h1
                subst heq
                exact hend ⟨i, hi2⟩
              · rw [hfillEv 0] at he
                cases he
                cases hP
            · rintro ⟨j, m2, hj, hqid2, hpay2⟩
              rcases htrd (P := fun e => ∃ m',
                  e = .recv 0 m' ∧ m'.qid = 0 ∧ m'.payload ≠ 0) (by omega) hpre0
                  hzbound0 ⟨j, .recv 0 m2, hj, m2, rfl, hqid2, hpay2⟩
                  with h1 | ⟨e, he, m3, he3, hqid3, hpay3⟩
              · obtain ⟨i, e2, hi2, m4, he4, hqid4, hpay4⟩ := h1
                rw [he4] at hi2
                exact hbad ⟨i, m4, hi2, hqid4, hpay4⟩
              · rw [he3, hfillEv 0] at he
                simp only [Option.some.injEq, Ev.recv.injEq] at he
                obtain ⟨-, rfl⟩ := he
                change (0 : ℕ) ≠ 0 at hpay3
                exact absurd rfl hpay3
            · exact ⟨(lastExec (M.initDom p_ends) hh).size, {m with payload := 0},
                by rw [hfillEv 0, hc0], hqid0⟩
          have hΦ11 : endsVal (fillB (M.initDom p_ends) hh (A hh) 1) = 1 := by
            obtain ⟨hExtF1, -, hEF1⟩ := hfill 1 (by omega)
            have hpre1 : ∀ j, j < (lastExec (M.initDom p_ends) hh).size →
                (fillB (M.initDom p_ends) hh (A hh) 1).event j =
                  (lastExec (M.initDom p_ends) hh).event j := hExtF1.2.2.1
            have hzbound1 : ∀ j, (fillB (M.initDom p_ends) hh (A hh) 1).event j ≠ none →
                j ≤ (lastExec (M.initDom p_ends) hh).size := by
              intro j hj
              by_contra hgt
              push_neg at hgt
              have hlt2 : j < (fillB (M.initDom p_ends) hh (A hh) 1).size :=
                (hEF1.1.1.domain j).mp (Option.isSome_iff_ne_none.mpr hj)
              have hsz1 : (fillB (M.initDom p_ends) hh (A hh) 1).size =
                  (lastExec (M.initDom p_ends) hh).size + 1 := (hfill 1 (by omega)).2.1
              omega
            refine endsVal_of_bad ?_ ?_
            · rintro ⟨i, hi⟩
              rcases htrd (P := fun e => e = .endCtx 0) (by omega) hpre1 hzbound1 ⟨i, .endCtx 0, hi,
                rfl⟩ with h1 | ⟨e, he, hP⟩
              · obtain ⟨i, e, hi2, heq⟩ := h1
                subst heq
                exact hend ⟨i, hi2⟩
              · rw [hfillEv 1] at he
                cases he
                cases hP
            · exact ⟨(lastExec (M.initDom p_ends) hh).size, {m with payload := 1},
                by rw [hfillEv 1, hc0], hqid0, by show (1 : ℕ) ≠ 0; exact one_ne_zero⟩
          rw [endsVal_of_none hend hbad hrecv, hws]
          have hget : ∀ d, d < 2 → ([1, 1].getD d 0 : ℚ) = 1 := by
            intro d hd
            have hd01 : d = 0 ∨ d = 1 := by omega
            rcases hd01 with rfl | rfl
            · rfl
            · rfl
          have hr2 : List.range ([1, 1].length) = [0, 1] := rfl
          simp only [hr2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            hΦ00, hΦ11, hget 0 (by omega), hget 1 (by omega)]
          norm_num
  · have hΦconst : ∀ d, endsVal (lastExec (M.initDom p_ends)
        (beforeHwB (hh ++ [fillB (M.initDom p_ends) hh (A hh) d]))) =
        endsVal (lastExec (M.initDom p_ends) (beforeHwB hh)) := by
      intro d
      rcases beforeHwB_append_cases hh (fillB (M.initDom p_ends) hh (A hh) d) with h1 | ⟨h1, h2⟩
      · rw [h1]
      · exact absurd ⟨d, h2⟩ hright
    simp only [hΦconst]
    rw [hws]
    exact le_of_eq (sum_weighted_eq (ws := [1, 1]) (by norm_num) _)


end Gabbro.Core.Goal.M1.ProbB
