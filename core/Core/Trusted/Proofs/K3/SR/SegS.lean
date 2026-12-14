module

public import Core.Trusted.Proofs.K3.SR.StepsS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S
open Gabbro.Core.IdealRun

/-!
  The segment lemma for the S refinement leg: a unit of thread `0` in progress (the moves before
  the first output call, counted `0`, or the output call with the jump and the moves after it,
  counted `1`) is continued step by step — moves and the jump append, transient runs and peeks
  and probes stand in the unit, quot/rem/key/env/zero samples and evictions stand in the unit
  while it is open (middle steps), a move at address `5` lands at the call address `6`, which
  is `Done`, and closes the unit, a crash ends the segment as a suspended beginning followed by
  the crash, and the end of the run inside the segment likewise. The continuation after a closed
  unit or a crash is the main induction hypothesis (`ihmain`) for shorter runs.
-/

/-- Continuing a unit in progress on S for the image of `p0` groups the rest of the run. -/
theorem s_seg_auxS {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {N : Nat}
    (ihmain : ∀ (ls' : List (Option ((implS (M0.simage p0) os hw).Label))) {s' t' : S.SState},
      ls'.length < N → p0Inv s' → sNoOutsideS ls' →
      IdealRun.Path (implS (M0.simage p0) os hw) (fun _ _ => True) s' ls' t' →
      ∃ obs, IdealRun.IRun (implS (M0.simage p0) os hw)
        (fun c => ¬ IdealRun.Done (implS (M0.simage p0) os hw) c t') [] s' obs t' ∧
        obs = ls'.filter (implS (M0.simage p0) os hw).shown ∧ p0Inv t') :
    ∀ (ls : List (Option ((implS (M0.simage p0) os hw).Label))) {s0 s t : S.SState}
      {acc : List (Option ((implS (M0.simage p0) os hw).Label))} {n : Nat},
      IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
        (unitPredS (M0.simage p0) os hw 0) s0 acc s n → n ≤ 1 → 0 < acc.length →
      p0Inv s → (∃ t0, s.threads 0 = some t0 ∧ t0.rip ≠ 6) → sNoOutsideS ls →
      acc.length + ls.length = N →
      IdealRun.Path (implS (M0.simage p0) os hw) (fun _ _ => True) s ls t →
      ∃ obs, IdealRun.IRun (implS (M0.simage p0) os hw)
        (fun c => ¬ IdealRun.Done (implS (M0.simage p0) os hw) c t) [] s0 obs t ∧
        obs = (acc ++ ls).filter (implS (M0.simage p0) os hw).shown ∧ p0Inv t := by
  intro ls
  induction ls with
  | nil =>
      intro s0 s t acc n hup hn hpos hs hripne hout hlen hpath
      have hacc_ne : acc ≠ [] := by
        intro hnil
        subst hnil
        simp only [List.length_nil] at hpos
        omega
      rcases IdealRun.Path.inv hpath with ⟨-, rfl⟩ | ⟨l', u', ms, hls, -, -, -⟩
      · have hnotdone : ¬ IdealRun.Done (implS (M0.simage p0) os hw) 0 s :=
          not_doneS_of_open (openUnitS_of_ne6S hs hripne)
        have htail : IdealRun.IRun (implS (M0.simage p0) os hw)
            (fun c => ¬ IdealRun.Done (implS (M0.simage p0) os hw) c s) [0] s [] s := by
          refine IdealRun.IRun.nil (M := implS (M0.simage p0) os hw) s ?_
          intro c hc
          have hc0 : c = 0 := List.mem_singleton.mp hc
          subst hc0
          show ¬ IdealRun.Done (implS (M0.simage p0) os hw) 0 s
          exact hnotdone
        refine ⟨_, IdealRun.IRun.part ⟨n, hup, hn⟩ hacc_ne (by intro hc; cases hc) htail,
          ?_, hs⟩
        simp only [List.append_nil, List.filter_append, List.filter_nil]
      · cases hls
  | cons l ls ih =>
      intro s0 s t acc n hup hn hpos hs hripne hout hlen hpath
      have hacc_ne : acc ≠ [] := by
        intro hnil
        subst hnil
        simp only [List.length_nil] at hpos
        omega
      rcases IdealRun.Path.inv hpath with ⟨h1, -⟩ | ⟨l', u, ms, hls, hstep, -, hpathrest⟩
      · cases h1
      · injection hls with hl1 hls2
        subst hl1
        subst hls2
        obtain ⟨e, rfl, hS⟩ := hstep
        obtain ⟨hu, hform⟩ := s_step_cases_s hos hhw hs hS
        have hmem : some (e, S.touchedWords (M0.simage p0) os s e) ∈
            (some (e, S.touchedWords (M0.simage p0) os s e) :: ls) :=
          List.mem_cons_self
        have hout_head := hout e _ hmem
        have hout_tail : sNoOutsideS ls :=
          fun e' ws' hm' => hout e' ws' (List.mem_cons_of_mem _ hm')
        have heq_list : (acc ++ ([some (e, S.touchedWords (M0.simage p0) os s e)] : List (Option (labS os hw)))) ++ ls =
            acc ++ ((some (e, S.touchedWords (M0.simage p0) os s e) : Option (labS os hw)) :: ls) := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hlen1 : ∀ x : Option (labS os hw), (acc ++ [x]).length + ls.length = N := by
          intro x
          have h2 : (acc ++ [x]).length = acc.length + 1 := by
            rw [List.length_append, List.length_cons, List.length_nil]
          have h3 : ((some (e, S.touchedWords (M0.simage p0) os s e) :
              Option (labS os hw)) :: ls).length = ls.length + 1 :=
            List.length_cons
          omega
        rcases hform with ⟨d, imm, r, rfl, hcode⟩ | ⟨rfl, hcode⟩ |
          ⟨ncall, args, rr, ps, rfl, hn1, hps, ha0, ha1, ha2, ha4⟩ |
          ⟨sc, obsS, rfl⟩ | ⟨src, v, rfl⟩ | rfl | ⟨w, rfl⟩ |
          ⟨party, a, vv, rfl⟩ | ⟨party, a, rfl⟩
        · -- a move appends; a move at 5 lands at 6 and closes the unit
          obtain ⟨t', ht', hripsucc⟩ := mov_succ_ripS hS hcode
          have hv : (implS (M0.simage p0) os hw).visible
              (some (SEv.exec 0 r, S.touchedWords (M0.simage p0) os s (SEv.exec 0 r))) = false :=
            visibleB_exec_movS (k := 0) hcode
          have hup1 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
              (unitPredS (M0.simage p0) os hw 0) s0
              (acc ++ ([some (SEv.exec 0 r, S.touchedWords (M0.simage p0) os s (SEv.exec 0 r))]
                  : List (Option (labS os hw)))) u n := by
            have hc : (if (implS (M0.simage p0) os hw).visible
                (some (SEv.exec 0 r, S.touchedWords (M0.simage p0) os s (SEv.exec 0 r))) &&
                !(implS (M0.simage p0) os hw).midCan s
                  (some (SEv.exec 0 r, S.touchedWords (M0.simage p0) os s (SEv.exec 0 r))) 0
                then 1 else 0) = 0 := by
              rw [hv]
              rfl
            have hup2 := unitPath_append_stepS hup ⟨_, rfl, hS⟩ (Or.inl ⟨rfl, rfl⟩)
            have hup1 := hc ▸ hup2
            exact hup1
          by_cases hr5 : r = 5
          · have hunit : IdealRun.IsUnit (implS (M0.simage p0) os hw) 0 s0
                (acc ++ ([some (SEv.exec 0 r,
                  S.touchedWords (M0.simage p0) os s (SEv.exec 0 r))] : List (Option (labS os hw)))) u :=
              ⟨by
                intro hnil
                have h2 := (List.append_eq_nil.mp hnil).2
                cases h2,
                ⟨n, hup1, hn⟩, doneS_rip6 hos hhw hu ht' (by omega)⟩
            have hlenlt : ls.length < N := by
              have hlen2 := hlen
              simp only [List.length_cons] at hlen2
              omega
            obtain ⟨obs', hrun', hobs', hinv'⟩ := ihmain ls hlenlt hu hout_tail hpathrest
            refine ⟨_, IdealRun.IRun.cons (IdealRun.IStep.unit hunit)
              (fun c _ hc => by cases hc) hrun', ?_, hinv'⟩
            rw [← heq_list, List.filter_append, List.filter_append, hobs', List.append_assoc]
          · obtain ⟨obs', hrun', hobs', hinv'⟩ := ih hup1 hn
              (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              hu ⟨t', ht', by omega⟩ hout_tail
              (hlen1 _) hpathrest
            exact ⟨obs', hrun',
              (hobs'.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown) heq_list)), hinv'⟩
        · -- the jump appends
          obtain ⟨t', ht', hripsucc⟩ := jmp_succ_ripS hS hcode
          have hv : (implS (M0.simage p0) os hw).visible
              (some (SEv.exec 0 7, S.touchedWords (M0.simage p0) os s (SEv.exec 0 7))) = false :=
            visibleB_exec_jmpS (k := 0) hcode
          have hup1 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
              (unitPredS (M0.simage p0) os hw 0) s0
              (acc ++ ([some (SEv.exec 0 7, S.touchedWords (M0.simage p0) os s (SEv.exec 0 7))]
                  : List (Option (labS os hw)))) u n := by
            have hc : (if (implS (M0.simage p0) os hw).visible
                (some (SEv.exec 0 7, S.touchedWords (M0.simage p0) os s (SEv.exec 0 7))) &&
                !(implS (M0.simage p0) os hw).midCan s
                  (some (SEv.exec 0 7, S.touchedWords (M0.simage p0) os s (SEv.exec 0 7))) 0
                then 1 else 0) = 0 := by
              rw [hv]
              rfl
            have hup2 := unitPath_append_stepS hup ⟨_, rfl, hS⟩ (Or.inl ⟨rfl, rfl⟩)
            have hup1 := hc ▸ hup2
            exact hup1
          obtain ⟨obs', hrun', hobs', hinv'⟩ := ih hup1 hn
            (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
            hu ⟨t', ht', by omega⟩ hout_tail
            (hlen1 _) hpathrest
          exact ⟨obs', hrun', (hobs'.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown) heq_list)), hinv'⟩
        · -- a call stands at 6, but the segment is away from 6
          obtain ⟨t0, ht0, hrip0⟩ := call_rip6S hS
          obtain ⟨t1, ht1, hrip1⟩ := hripne
          have htt : t0 = t1 := Option.some.inj (ht0.symm.trans ht1)
          subst htt
          exact absurd hrip0 hrip1
        · -- a transient run of thread 0 stands in the unit as a probe
          have hup1 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
              (unitPredS (M0.simage p0) os hw 0) s0
              (acc ++ ([some (SEv.spec 0 sc obsS,
                S.touchedWords (M0.simage p0) os s (SEv.spec 0 sc obsS))] : List (Option (labS os hw)))) u n := by
            have hc : (if (implS (M0.simage p0) os hw).visible
                (some (SEv.spec 0 sc obsS,
                  S.touchedWords (M0.simage p0) os s (SEv.spec 0 sc obsS))) &&
                !(implS (M0.simage p0) os hw).midCan s
                  (some (SEv.spec 0 sc obsS,
                    S.touchedWords (M0.simage p0) os s (SEv.spec 0 sc obsS))) 0
                then 1 else 0) = 0 := rfl
            have hup2 := unitPath_append_stepS hup ⟨_, rfl, hS⟩ (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)
            have hup1 := hc ▸ hup2
            exact hup1
          obtain ⟨t1, ht1, hrip1⟩ := hripne
          have hth : u.threads = s.threads := spec_threadsS hS
          obtain ⟨obs', hrun', hobs', hinv'⟩ := ih hup1 hn
            (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
            hu ⟨t1, by rw [hth]; exact ht1, hrip1⟩ hout_tail
            (hlen1 _) hpathrest
          exact ⟨obs', hrun', (hobs'.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown) heq_list)), hinv'⟩
        · -- a sample stands in the unit: peek, probe, or middle step while the unit is open
          obtain ⟨hu_eq, hsrc⟩ := sampled_cases_s hs hS
          have hu_eq' : s = u := hu_eq.symm
          subst hu_eq'
          rcases hsrc with ⟨i, rfl⟩ | ⟨a, rfl⟩ | ⟨j, r, rfl, hj0⟩ | ⟨a, st, rfl⟩ |
            ⟨v0, rfl⟩ | rfl | rfl | rfl | ⟨j, rfl, hj0⟩
          · have hup1 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
                (unitPredS (M0.simage p0) os hw 0) s0
                (acc ++ ([some (SEv.sampled (.stale i) v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled (.stale i) v))]
                      : List (Option (labS os hw)))) s n := by
              have hc : (if (implS (M0.simage p0) os hw).visible
                  (some (SEv.sampled (.stale i) v,
                    S.touchedWords (M0.simage p0) os s (SEv.sampled (.stale i) v))) &&
                  !(implS (M0.simage p0) os hw).midCan s
                    (some (SEv.sampled (.stale i) v,
                      S.touchedWords (M0.simage p0) os s (SEv.sampled (.stale i) v))) 0
                  then 1 else 0) = 0 := rfl
              have hup2 := unitPath_append_stepS hup ⟨_, rfl, hS⟩
                (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
              have hup1 := hc ▸ hup2
              exact hup1
            obtain ⟨obs', hrun', hobs', hinv'⟩ := ih hup1 hn
              (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              hs hripne hout_tail
              (hlen1 _) hpathrest
            exact ⟨obs', hrun',
              (hobs'.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown) heq_list)), hinv'⟩
          · have hup1 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
                (unitPredS (M0.simage p0) os hw 0) s0
                (acc ++ ([some (SEv.sampled (.mem a) v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled (.mem a) v))] : List (Option (labS os hw)))) s n := by
              have hc : (if (implS (M0.simage p0) os hw).visible
                  (some (SEv.sampled (.mem a) v,
                    S.touchedWords (M0.simage p0) os s (SEv.sampled (.mem a) v))) &&
                  !(implS (M0.simage p0) os hw).midCan s
                    (some (SEv.sampled (.mem a) v,
                      S.touchedWords (M0.simage p0) os s (SEv.sampled (.mem a) v))) 0
                  then 1 else 0) = 0 := rfl
              have hup2 := unitPath_append_stepS hup ⟨_, rfl, hS⟩
                (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
              have hup1 := hc ▸ hup2
              exact hup1
            obtain ⟨obs', hrun', hobs', hinv'⟩ := ih hup1 hn
              (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              hs hripne hout_tail
              (hlen1 _) hpathrest
            exact ⟨obs', hrun',
              (hobs'.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown) heq_list)), hinv'⟩
          · subst hj0
            have hup1 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
                (unitPredS (M0.simage p0) os hw 0) s0
                (acc ++ ([some (SEv.sampled (.reg 0 r) v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled (.reg 0 r) v))]
                      : List (Option (labS os hw)))) s n := by
              have hc : (if (implS (M0.simage p0) os hw).visible
                  (some (SEv.sampled (.reg 0 r) v,
                    S.touchedWords (M0.simage p0) os s (SEv.sampled (.reg 0 r) v))) &&
                  !(implS (M0.simage p0) os hw).midCan s
                    (some (SEv.sampled (.reg 0 r) v,
                      S.touchedWords (M0.simage p0) os s (SEv.sampled (.reg 0 r) v))) 0
                  then 1 else 0) = 0 := rfl
              have hup2 := unitPath_append_stepS hup ⟨_, rfl, hS⟩ (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)
              have hup1 := hc ▸ hup2
              exact hup1
            obtain ⟨obs', hrun', hobs', hinv'⟩ := ih hup1 hn
              (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              hs hripne hout_tail
              (hlen1 _) hpathrest
            exact ⟨obs', hrun',
              (hobs'.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown) heq_list)), hinv'⟩
          · have hmid : (implS (M0.simage p0) os hw).midCan s
                (some (SEv.sampled (.key a st) v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled (.key a st) v))) 0 = true := by
              classical
              exact decide_eq_true (openUnitS_of_ne6S hs hripne)
            have hup1 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
                (unitPredS (M0.simage p0) os hw 0) s0
                (acc ++ ([some (SEv.sampled (.key a st) v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled (.key a st) v))]
                      : List (Option (labS os hw)))) s n := by
              have hc : (if (implS (M0.simage p0) os hw).visible
                  (some (SEv.sampled (.key a st) v,
                    S.touchedWords (M0.simage p0) os s (SEv.sampled (.key a st) v))) &&
                  !(implS (M0.simage p0) os hw).midCan s
                    (some (SEv.sampled (.key a st) v,
                      S.touchedWords (M0.simage p0) os s (SEv.sampled (.key a st) v))) 0
                  then 1 else 0) = 0 := by
                rw [hmid]
                rfl
              have hup2 := unitPath_append_stepS hup ⟨_, rfl, hS⟩
                (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩)
              have hup1 := hc ▸ hup2
              exact hup1
            obtain ⟨obs', hrun', hobs', hinv'⟩ := ih hup1 hn
              (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              hs hripne hout_tail
              (hlen1 _) hpathrest
            exact ⟨obs', hrun',
              (hobs'.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown) heq_list)), hinv'⟩
          · have hmid : (implS (M0.simage p0) os hw).midCan s
                (some (SEv.sampled (.env v0) v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled (.env v0) v))) 0 = true := by
              classical
              exact decide_eq_true (openUnitS_of_ne6S hs hripne)
            have hup1 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
                (unitPredS (M0.simage p0) os hw 0) s0
                (acc ++ ([some (SEv.sampled (.env v0) v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled (.env v0) v))]
                      : List (Option (labS os hw)))) s n := by
              have hc : (if (implS (M0.simage p0) os hw).visible
                  (some (SEv.sampled (.env v0) v,
                    S.touchedWords (M0.simage p0) os s (SEv.sampled (.env v0) v))) &&
                  !(implS (M0.simage p0) os hw).midCan s
                    (some (SEv.sampled (.env v0) v,
                      S.touchedWords (M0.simage p0) os s (SEv.sampled (.env v0) v))) 0
                  then 1 else 0) = 0 := by
                rw [hmid]
                rfl
              have hup2 := unitPath_append_stepS hup ⟨_, rfl, hS⟩
                (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩)
              have hup1 := hc ▸ hup2
              exact hup1
            obtain ⟨obs', hrun', hobs', hinv'⟩ := ih hup1 hn
              (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              hs hripne hout_tail
              (hlen1 _) hpathrest
            exact ⟨obs', hrun',
              (hobs'.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown) heq_list)), hinv'⟩
          · have hmid : (implS (M0.simage p0) os hw).midCan s
                (some (SEv.sampled Src.zero v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled Src.zero v))) 0 = true := by
              classical
              exact decide_eq_true (openUnitS_of_ne6S hs hripne)
            have hup1 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
                (unitPredS (M0.simage p0) os hw 0) s0
                (acc ++ ([some (SEv.sampled Src.zero v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled Src.zero v))] : List (Option (labS os hw)))) s n := by
              have hc : (if (implS (M0.simage p0) os hw).visible
                  (some (SEv.sampled Src.zero v,
                    S.touchedWords (M0.simage p0) os s (SEv.sampled Src.zero v))) &&
                  !(implS (M0.simage p0) os hw).midCan s
                    (some (SEv.sampled Src.zero v,
                      S.touchedWords (M0.simage p0) os s (SEv.sampled Src.zero v))) 0
                  then 1 else 0) = 0 := by
                rw [hmid]
                rfl
              have hup2 := unitPath_append_stepS hup ⟨_, rfl, hS⟩
                (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩)
              have hup1 := hc ▸ hup2
              exact hup1
            obtain ⟨obs', hrun', hobs', hinv'⟩ := ih hup1 hn
              (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              hs hripne hout_tail
              (hlen1 _) hpathrest
            exact ⟨obs', hrun',
              (hobs'.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown) heq_list)), hinv'⟩
          · have hmid : (implS (M0.simage p0) os hw).midCan s
                (some (SEv.sampled Src.quot v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled Src.quot v))) 0 = true := by
              classical
              exact decide_eq_true (openUnitS_of_ne6S hs hripne)
            have hup1 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
                (unitPredS (M0.simage p0) os hw 0) s0
                (acc ++ ([some (SEv.sampled Src.quot v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled Src.quot v))] : List (Option (labS os hw)))) s n := by
              have hc : (if (implS (M0.simage p0) os hw).visible
                  (some (SEv.sampled Src.quot v,
                    S.touchedWords (M0.simage p0) os s (SEv.sampled Src.quot v))) &&
                  !(implS (M0.simage p0) os hw).midCan s
                    (some (SEv.sampled Src.quot v,
                      S.touchedWords (M0.simage p0) os s (SEv.sampled Src.quot v))) 0
                  then 1 else 0) = 0 := by
                rw [hmid]
                rfl
              have hup2 := unitPath_append_stepS hup ⟨_, rfl, hS⟩
                (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩)
              have hup1 := hc ▸ hup2
              exact hup1
            obtain ⟨obs', hrun', hobs', hinv'⟩ := ih hup1 hn
              (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              hs hripne hout_tail
              (hlen1 _) hpathrest
            exact ⟨obs', hrun',
              (hobs'.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown) heq_list)), hinv'⟩
          · have hmid : (implS (M0.simage p0) os hw).midCan s
                (some (SEv.sampled Src.rem v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled Src.rem v))) 0 = true := by
              classical
              exact decide_eq_true (openUnitS_of_ne6S hs hripne)
            have hup1 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
                (unitPredS (M0.simage p0) os hw 0) s0
                (acc ++ ([some (SEv.sampled Src.rem v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled Src.rem v))] : List (Option (labS os hw)))) s n := by
              have hc : (if (implS (M0.simage p0) os hw).visible
                  (some (SEv.sampled Src.rem v,
                    S.touchedWords (M0.simage p0) os s (SEv.sampled Src.rem v))) &&
                  !(implS (M0.simage p0) os hw).midCan s
                    (some (SEv.sampled Src.rem v,
                      S.touchedWords (M0.simage p0) os s (SEv.sampled Src.rem v))) 0
                  then 1 else 0) = 0 := by
                rw [hmid]
                rfl
              have hup2 := unitPath_append_stepS hup ⟨_, rfl, hS⟩
                (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩)
              have hup1 := hc ▸ hup2
              exact hup1
            obtain ⟨obs', hrun', hobs', hinv'⟩ := ih hup1 hn
              (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              hs hripne hout_tail
              (hlen1 _) hpathrest
            exact ⟨obs', hrun',
              (hobs'.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown) heq_list)), hinv'⟩
          · subst hj0
            have hup1 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
                (unitPredS (M0.simage p0) os hw 0) s0
                (acc ++ ([some (SEv.sampled (.flags 0) v,
                  S.touchedWords (M0.simage p0) os s (SEv.sampled (.flags 0) v))]
                      : List (Option (labS os hw)))) s n := by
              have hc : (if (implS (M0.simage p0) os hw).visible
                  (some (SEv.sampled (.flags 0) v,
                    S.touchedWords (M0.simage p0) os s (SEv.sampled (.flags 0) v))) &&
                  !(implS (M0.simage p0) os hw).midCan s
                    (some (SEv.sampled (.flags 0) v,
                      S.touchedWords (M0.simage p0) os s (SEv.sampled (.flags 0) v))) 0
                  then 1 else 0) = 0 := rfl
              have hup2 := unitPath_append_stepS hup ⟨_, rfl, hS⟩ (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)
              have hup1 := hc ▸ hup2
              exact hup1
            obtain ⟨obs', hrun', hobs', hinv'⟩ := ih hup1 hn
              (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              hs hripne hout_tail
              (hlen1 _) hpathrest
            exact ⟨obs', hrun',
              (hobs'.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown) heq_list)), hinv'⟩
        · -- a crash: suspended beginning, then the crash releases
          have hlenlt : ls.length < N := by
            have h3 : ((some (SEv.crash, S.touchedWords (M0.simage p0) os s SEv.crash) :
                Option (labS os hw)) :: ls).length = ls.length + 1 :=
              List.length_cons
            omega
          obtain ⟨obs', hrun', hobs', hinv'⟩ := ihmain ls hlenlt hu hout_tail hpathrest
          have hcrash : IdealRun.IRun (implS (M0.simage p0) os hw)
              (fun c => ¬ IdealRun.Done (implS (M0.simage p0) os hw) c t) [0] s
              ((([some (SEv.crash, S.touchedWords (M0.simage p0) os s SEv.crash)] : List (Option (labS os hw))).filter
                (implS (M0.simage p0) os hw).shown) ++ obs') t :=
            IdealRun.IRun.cons (IdealRun.IStep.env ⟨_, rfl, hS⟩ rfl)
              (fun c hc => by cases hc) hrun'
          refine ⟨_, IdealRun.IRun.part ⟨n, hup, hn⟩ hacc_ne (by intro hc; cases hc) hcrash,
            ?_, hinv'⟩
          have e1 : (acc.filter (implS (M0.simage p0) os hw).shown ++
                (([some (SEv.crash, S.touchedWords (M0.simage p0) os s SEv.crash)] :
                  List (Option (labS os hw))).filter
                  (implS (M0.simage p0) os hw).shown ++ obs')) =
              (((acc ++ ([some (SEv.crash,
                  S.touchedWords (M0.simage p0) os s SEv.crash)] :
                  List (Option (labS os hw)))) ++ ls).filter
                (implS (M0.simage p0) os hw).shown) := by
            rw [hobs', List.filter_append, List.filter_append, List.append_assoc]
          exact e1.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown)
            heq_list)
        · -- an eviction stands in the open unit as a middle step
          have hmid : (implS (M0.simage p0) os hw).midCan s
              (some (SEv.evict w, S.touchedWords (M0.simage p0) os s (SEv.evict w))) 0 = true := by
            classical
            exact decide_eq_true (openUnitS_of_ne6S hs hripne)
          have hup1 : IdealRun.UnitPath (implS (M0.simage p0) os hw) 0
              (unitPredS (M0.simage p0) os hw 0) s0
              (acc ++ ([some (SEv.evict w, S.touchedWords (M0.simage p0) os s (SEv.evict w))]
                  : List (Option (labS os hw)))) u n := by
            have hc : (if (implS (M0.simage p0) os hw).visible
                (some (SEv.evict w, S.touchedWords (M0.simage p0) os s (SEv.evict w))) &&
                !(implS (M0.simage p0) os hw).midCan s
                  (some (SEv.evict w, S.touchedWords (M0.simage p0) os s (SEv.evict w))) 0
                then 1 else 0) = 0 := by
              rw [hmid]
              rfl
            have hup2 := unitPath_append_stepS hup ⟨_, rfl, hS⟩
              (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩)
            have hup1 := hc ▸ hup2
            exact hup1
          obtain ⟨t1, ht1, hrip1⟩ := hripne
          have hth : u.threads = s.threads := evict_threadsS hS
          obtain ⟨obs', hrun', hobs', hinv'⟩ := ih hup1 hn
            (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
            hu ⟨t1, by rw [hth]; exact ht1, hrip1⟩ hout_tail
            (hlen1 _) hpathrest
          exact ⟨obs', hrun', (hobs'.trans (congrArg (List.filter (implS (M0.simage p0) os hw).shown) heq_list)), hinv'⟩
        · exact absurd rfl (hout_head.1 party a vv)
        · exact absurd rfl (hout_head.2 party a)

end Gabbro.Core.Goal
