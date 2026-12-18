module

public import Core.Trusted.Proofs.K3.SR.SegS
public import Core.Trusted.Proofs.K3.S.GoalSAssembly

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S
open Gabbro.Core.IdealRun

/-!
  The S refinement leg for `M0` at `p0`: every run of the image of `p0`, grouped by the segment
  lemma into ideal units — the moves before a call as a unit counted `0`, then the echoed unit
  of the output call, the jump and the next moves counted `1`, each ending `Done` at the call
  address `6` — with single environment steps between units and a crash releasing a suspended
  beginning. The image of `p0` therefore refines its ideal run, and `S.SGoal` for `M0` follows
  by `k3_sgoal_of_refines`.
-/

/-- Every path of the image of `p0` from a `p0Inv` state without outside steps groups into
    ideal units and environment steps. -/
theorem s_group_auxS {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) :
    ∀ (N : Nat) (ls : List (Option ((implS (M0.simage p0) os hw).Label))) {s t : S.SState},
      ls.length = N → p0Inv s → sNoOutsideS ls →
      IdealRun.Path (implS (M0.simage p0) os hw) (fun _ _ => True) s ls t →
      ∃ obs, IdealRun.IRun (implS (M0.simage p0) os hw)
        (fun c => ¬ IdealRun.Done (implS (M0.simage p0) os hw) c t) [] s obs t ∧
        obs = ls.filter (implS (M0.simage p0) os hw).shown ∧ p0Inv t := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
      intro ls s t hlen hs hout hpath
      have ihmain : ∀ (ls' : List (Option ((implS (M0.simage p0) os hw).Label)))
          {s' t' : S.SState}, ls'.length < N → p0Inv s' → sNoOutsideS ls' →
          IdealRun.Path (implS (M0.simage p0) os hw) (fun _ _ => True) s' ls' t' →
          ∃ obs, IdealRun.IRun (implS (M0.simage p0) os hw)
            (fun c => ¬ IdealRun.Done (implS (M0.simage p0) os hw) c t') [] s' obs t' ∧
            obs = ls'.filter (implS (M0.simage p0) os hw).shown ∧ p0Inv t' :=
        fun ls' _ _ hlt hs' hout' hp' => ihN ls'.length hlt ls' rfl hs' hout' hp'
      rcases IdealRun.Path.inv hpath with ⟨hls0, hst⟩ |
        ⟨l', u, ms, hls, hstep, -, hpathrest⟩
      · refine ⟨[], ?_, ?_, ?_⟩
        · rw [← hst]
          exact IdealRun.IRun.nil (M := implS (M0.simage p0) os hw) s (fun c hc => absurd hc List.not_mem_nil)
        · simp only [hls0, List.filter_nil]
        · rw [← hst]
          exact hs
      · subst hls
        obtain ⟨e, rfl, hS⟩ := hstep
        obtain ⟨hu, hform⟩ := s_step_cases_s hos hhw hs hS
        have hmem : some (e, S.touchedWords (M0.simage p0) os s e) ∈
            (some (e, S.touchedWords (M0.simage p0) os s e) :: ms) :=
          List.mem_cons_self
        have hout_head := hout e _ hmem
        have hout_tail : sNoOutsideS ms :=
          fun e' ws' hm' => hout e' ws' (List.mem_cons_of_mem _ hm')
        have hlenlt : ms.length < N := by
          have h3 : ((some (e, S.touchedWords (M0.simage p0) os s e) :
              Option (labS os hw)) :: ms).length = ms.length + 1 :=
            List.length_cons
          omega
        have hlen1 : ([some (e, S.touchedWords (M0.simage p0) os s e)] :
            List (Option (labS os hw))).length + ms.length = N := by
          have h2 : ([some (e, S.touchedWords (M0.simage p0) os s e)] :
              List (Option (labS os hw))).length = 1 := rfl
          have h3 : ((some (e, S.touchedWords (M0.simage p0) os s e) :
              Option (labS os hw)) :: ms).length = ms.length + 1 :=
            List.length_cons
          omega
        rcases hform with ⟨d, imm, r, rfl, hcode⟩ | ⟨rfl, hcode⟩ |
          ⟨ncall, args, rr, ps, rfl, hn1, hps, ha0, ha1, ha2, ha4⟩ |
          ⟨sc, obsS, rfl⟩ | ⟨src, v, rfl⟩ | rfl | ⟨w, rfl⟩ |
          ⟨party, a, vv, rfl⟩ | ⟨party, a, rfl⟩
        · obtain ⟨t', ht', hripsucc⟩ := mov_succ_ripS hS hcode
          have hv : (implS (M0.simage p0) os hw).visible
              (some (SEv.exec 0 r, S.touchedWords (M0.simage p0) os s (SEv.exec 0 r))) = false :=
            visibleB_exec_movS (k := 0) hcode
          have hup0 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
              (unitPredS (M0.simage p0) os hw 0) s
              ([some (SEv.exec 0 r, S.touchedWords (M0.simage p0) os s (SEv.exec 0 r))]
                  : List (Option (labS os hw))) u 0 := by
            have hc : (if (implS (M0.simage p0) os hw).visible
                (some (SEv.exec 0 r, S.touchedWords (M0.simage p0) os s (SEv.exec 0 r))) &&
                !(implS (M0.simage p0) os hw).midCan s
                  (some (SEv.exec 0 r, S.touchedWords (M0.simage p0) os s (SEv.exec 0 r))) 0
                then 1 else 0) = 0 := by
              rw [hv]
              rfl
            have hup2 := unitPath_append_ncS (IdealRun.UnitPath.nil s) ⟨_, rfl, hS⟩
              (Or.inl ⟨rfl, rfl⟩) hc
            exact hup2
          by_cases hr5 : r = 5
          · have hunit : IdealRun.IsUnit (implS (M0.simage p0) os hw) 0 s
                ([some (SEv.exec 0 r, S.touchedWords (M0.simage p0) os s (SEv.exec 0 r))]
                    : List (Option (labS os hw))) u :=
              ⟨List.cons_ne_nil _ _, ⟨0, hup0, Nat.zero_le 1⟩,
                doneS_rip6 hos hhw hu ht' (by omega)⟩
            obtain ⟨obs', hrun', hobs', hinv'⟩ := ihmain ms hlenlt hu hout_tail hpathrest
            refine ⟨_, IdealRun.IRun.cons (IdealRun.IStep.unit hunit)
              (fun c _ hc => by cases hc) hrun', ?_, hinv'⟩
            rw [hobs']
            exact (List.filter_append _ _).symm
          · obtain ⟨obs', hrun', hobs', hinv'⟩ := s_seg_auxS hos hhw ihmain ms hup0
              (Nat.zero_le 1) (by simp only [List.length_cons, List.length_nil]; omega)
              hu ⟨t', ht', by omega⟩ hout_tail
              hlen1 hpathrest
            exact ⟨obs', hrun', hobs', hinv'⟩
        · obtain ⟨t', ht', hripsucc⟩ := jmp_succ_ripS hS hcode
          have hv : (implS (M0.simage p0) os hw).visible
              (some (SEv.exec 0 7, S.touchedWords (M0.simage p0) os s (SEv.exec 0 7))) = false :=
            visibleB_exec_jmpS (k := 0) hcode
          have hup0 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
              (unitPredS (M0.simage p0) os hw 0) s
              ([some (SEv.exec 0 7, S.touchedWords (M0.simage p0) os s (SEv.exec 0 7))]
                  : List (Option (labS os hw))) u 0 := by
            have hc : (if (implS (M0.simage p0) os hw).visible
                (some (SEv.exec 0 7, S.touchedWords (M0.simage p0) os s (SEv.exec 0 7))) &&
                !(implS (M0.simage p0) os hw).midCan s
                  (some (SEv.exec 0 7, S.touchedWords (M0.simage p0) os s (SEv.exec 0 7))) 0
                then 1 else 0) = 0 := by
              rw [hv]
              rfl
            have hup2 := unitPath_append_ncS (IdealRun.UnitPath.nil s) ⟨_, rfl, hS⟩
              (Or.inl ⟨rfl, rfl⟩) hc
            exact hup2
          obtain ⟨obs', hrun', hobs', hinv'⟩ := s_seg_auxS hos hhw ihmain ms hup0
            (Nat.zero_le 1) (by simp only [List.length_cons, List.length_nil]; omega)
            hu ⟨t', ht', by omega⟩ hout_tail
            hlen1 hpathrest
          exact ⟨obs', hrun', hobs', hinv'⟩
        · obtain ⟨t', ht', hripsucc⟩ := call_succ_ripS hs hS
          have hup0 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
              (unitPredS (M0.simage p0) os hw 0) s
              ([some (SEv.call 0 ncall args rr ps,
                S.touchedWords (M0.simage p0) os s (SEv.call 0 ncall args rr ps))] : List (Option (labS os hw))) u 1 :=
            unitPath_append_stepS (IdealRun.UnitPath.nil (M := implS (M0.simage p0) os hw) s) ⟨_, rfl, hS⟩ (Or.inl ⟨rfl, rfl⟩)
          obtain ⟨obs', hrun', hobs', hinv'⟩ := s_seg_auxS hos hhw ihmain ms hup0
            (le_refl 1) (by simp only [List.length_cons, List.length_nil]; omega)
            hu ⟨t', ht', by omega⟩ hout_tail
            hlen1 hpathrest
          exact ⟨obs', hrun', hobs', hinv'⟩
        · obtain ⟨obs', hrun', hobs', hinv'⟩ := ihmain ms hlenlt hu hout_tail hpathrest
          refine ⟨_, IdealRun.IRun.cons (IdealRun.IStep.env ⟨_, rfl, hS⟩ rfl)
            (fun c _ hc => by cases hc) hrun', ?_, hinv'⟩
          rw [hobs']
          exact (List.filter_append _ _).symm
        · obtain ⟨obs', hrun', hobs', hinv'⟩ := ihmain ms hlenlt hu hout_tail hpathrest
          refine ⟨_, IdealRun.IRun.cons (IdealRun.IStep.env ⟨_, rfl, hS⟩ rfl)
            (fun c _ hc => by cases hc) hrun', ?_, hinv'⟩
          rw [hobs']
          exact (List.filter_append _ _).symm
        · obtain ⟨obs', hrun', hobs', hinv'⟩ := ihmain ms hlenlt hu hout_tail hpathrest
          refine ⟨_, IdealRun.IRun.cons (IdealRun.IStep.env ⟨_, rfl, hS⟩ rfl)
            (fun c _ hc => by cases hc) hrun', ?_, hinv'⟩
          rw [hobs']
          exact (List.filter_append _ _).symm
        · obtain ⟨obs', hrun', hobs', hinv'⟩ := ihmain ms hlenlt hu hout_tail hpathrest
          refine ⟨_, IdealRun.IRun.cons (IdealRun.IStep.env ⟨_, rfl, hS⟩ rfl)
            (fun c _ hc => by cases hc) hrun', ?_, hinv'⟩
          rw [hobs']
          exact (List.filter_append _ _).symm
        · exact absurd rfl (hout_head.1 party a vv)
        · exact absurd rfl (hout_head.2 party a)

/-- The S leg at `p0`: the image of `p0` refines its ideal run under every host keeping its
    contract and every hardware its selected rows. -/
theorem k3_s_refinesIdeal {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) : S.RefinesIdealS (M0.simage p0) os hw := by
  refine ⟨k3_s_lawful os hw, fun tr s hrun hkeep => ?_⟩
  have hpath := srun_pathS hrun
  have hout := sNoOutsideS_of_run (os := os) hkeep
  obtain ⟨obs, hirun, hobs, -⟩ :=
    s_group_auxS hos hhw _ _ rfl (p0_inv_start os) hout hpath
  refine ⟨s, obs, hirun, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Perm.refl _⟩
  · rw [hobs]
    exact IdealRun.Hoist.refl _

/-- The S goal of `M0`. -/
theorem k3_sgoal : S.SGoal M0.srules M0.sdeclOf M0.scontract
    (fun p => M0.accepts p = true) M0.hwOkS :=
  k3_sgoal_of_refines (fun os hw hos hhw => k3_s_refinesIdeal hos hhw)

end Gabbro.Core.Goal
