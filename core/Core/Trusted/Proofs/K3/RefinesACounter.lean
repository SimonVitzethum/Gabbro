module

public import Core.Trusted.Proofs.K3.RefinesASegments

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The A leg of `RefinesIdeal` fails for `M0` at `p0`: the run `send, noise at the timing cell
  of context `0`, jump` of machine A at `p0` under fault-free, crash-free hardware whose outside
  touches that cell cannot be grouped into ideal units. A unit of context `0` containing the
  send and its jump cannot contain the noise step between them (the noise is neither a step of
  the context nor an error, probe, peek or middle step), beginning a unit at the send suspends
  context `0` and the noise does not release it, and taking the noise first shows it before the
  send. The ideal run that takes the whole unit first ends with timing cell `0` holding the
  noise value `1`, the actual run with the jump's touch `0`, so the two ends are not equivalent.
-/

/-- An environment step from an invariant state whose label occurs in an observation containing
    only the sending and the chosen noise label is that noise label, and it is shown. -/
theorem env_noise_label {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) {l : Option (CEv × Bool)} {v : CSys}
    {obs : List (Option (CEv × Bool))}
    (hstep : (impl M0 p0 h).step u l v) (hactor : (impl M0 p0 h).actor u l = none)
    (hlobs : (impl M0 p0 h).shown l = true → l ∈ obs)
    (hmem : ∀ x ∈ obs, x = some sendLabel ∨ x = some (noiseLabel 0 1)) :
    (impl M0 p0 h).shown l = true ∧ l = some (noiseLabel 0 1) := by
  obtain ⟨-, hform, -, -, -, -, -⟩ := implStep_p0_class hf hc hu hstep
  rcases hform with rfl | rfl | ⟨m, rfl⟩ | rfl | ⟨x, rfl⟩ | ⟨pc, n, sc, ds, rfl⟩ |
    ⟨cell, w, rfl⟩
  · cases (impl_actor_send (h := h) (u := u)).symm.trans hactor
  · cases (impl_actor_jump (h := h) (u := u)).symm.trans hactor
  · refine ⟨impl_shown_recv, ?_⟩
    rcases hmem _ (hlobs impl_shown_recv) with hm | hm
    · simp only [sendLabel] at hm
      injection hm with hm1
      have hfst := congrArg Prod.fst hm1
      cases hfst
    · simp only [noiseLabel] at hm
      injection hm with hm1
      have hfst := congrArg Prod.fst hm1
      cases hfst
  · refine ⟨impl_shown_crash, ?_⟩
    rcases hmem _ (hlobs impl_shown_crash) with hm | hm
    · simp only [sendLabel] at hm
      injection hm with hm1
      have hfst := congrArg Prod.fst hm1
      cases hfst
    · simp only [noiseLabel] at hm
      injection hm with hm1
      have hfst := congrArg Prod.fst hm1
      cases hfst
  · refine ⟨impl_shown_writeBack, ?_⟩
    rcases hmem _ (hlobs impl_shown_writeBack) with hm | hm
    · simp only [sendLabel] at hm
      injection hm with hm1
      have hfst := congrArg Prod.fst hm1
      cases hfst
    · simp only [noiseLabel] at hm
      injection hm with hm1
      have hfst := congrArg Prod.fst hm1
      cases hfst
  · refine ⟨impl_shown_spec, ?_⟩
    rcases hmem _ (hlobs impl_shown_spec) with hm | hm
    · simp only [sendLabel] at hm
      injection hm with hm1
      have hfst := congrArg Prod.fst hm1
      cases hfst
    · simp only [noiseLabel] at hm
      injection hm with hm1
      have hfst := congrArg Prod.fst hm1
      cases hfst
  · refine ⟨impl_shown_noise, ?_⟩
    rcases hmem _ (hlobs impl_shown_noise) with hm | hm
    · simp only [sendLabel] at hm
      injection hm with hm1
      have hfst := congrArg Prod.fst hm1
      cases hfst
    · simp only [noiseLabel] at hm
      injection hm with hm1
      have hfst := congrArg Prod.fst hm1
      injection hfst with hcell hw
      subst hcell
      subst hw
      rfl

/-- The A leg of `RefinesIdeal` does not hold for `M0` at `p0`. -/
theorem counter_not_refines {h : Hw} (hrows : M0.rowsHold p0 h) (hcrash : h.crashes = false)
    (htc : h.timingCell = fun _ => 0) (hot : ∀ a, h.outsideTouches a = true)
    (htch : h.touch = fun _ _ _ => 0) :
    ¬ RefinesIdeal (impl M0 p0 h) (M0.init p0) := by
  obtain ⟨hf, hc⟩ := p0_rowsHold_faultfree hrows
  have hpc0 : ((M0.init p0).ctl 0).pc = 0 := by
    show (Ctl.init (M0.code p0) 0).pc = 0
    simp only [Ctl.init, p0_code_entry]
  obtain ⟨s1, hstep1, hpc1, hinv1, -⟩ := send_step_exists hf hc p0Inv_init hpc0
  obtain ⟨s2, hstep2, hs2eq, hinv2⟩ :=
    noise_step_exists hf hc hinv1 (cell := 0) (w := 1) (hot 0)
  have hpc2 : (s2.ctl 0).pc = 1 := hs2eq ▸ hpc1
  obtain ⟨s3, hstep3, hpc3, hinv3, hs3uarch⟩ := jump_step_exists hf hc hinv2 hpc2
  have hpath : Path (impl M0 p0 h) (fun _ _ => True) (M0.init p0)
      [some sendLabel, some (noiseLabel 0 1), some jumpLabel] s3 :=
    .cons hstep1 True.intro (.cons hstep2 True.intro (.cons hstep3 True.intro (.nil s3)))
  have hs3uarch0 : s3.uarch 0 = 0 := by
    simp only [hs3uarch, htc, htch, updAtSelf]
  have hfilterLs : ([some sendLabel] : List (Option (impl M0 p0 h).Label)).filter
      (impl M0 p0 h).visible = [some sendLabel] := by
    simp only [List.filter_cons, impl_visible_send, ↓reduceIte, List.filter_nil]
  have hfilterLn : ([some (noiseLabel 0 1)] : List (Option (impl M0 p0 h).Label)).filter
      (impl M0 p0 h).visible = [some (noiseLabel 0 1)] := by
    simp only [List.filter_cons, impl_visible_noise, ↓reduceIte, List.filter_nil]
  have hshownLs : ([some sendLabel] : List (Option (impl M0 p0 h).Label)).filter
      (impl M0 p0 h).shown = [some sendLabel] := by
    simp only [List.filter_cons, impl_shown_send, ↓reduceIte, List.filter_nil]
  have hshownLn : ([some (noiseLabel 0 1)] : List (Option (impl M0 p0 h).Label)).filter
      (impl M0 p0 h).shown = [some (noiseLabel 0 1)] := by
    simp only [List.filter_cons, impl_shown_noise, ↓reduceIte, List.filter_nil]
  have hshownLsLj : ([some sendLabel, some jumpLabel] :
        List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown =
      [some sendLabel] := by
    simp only [List.filter_cons, impl_shown_send, impl_shown_jump, ↓reduceIte, List.filter_nil]
  intro href
  obtain ⟨t', obs, hrun, hequiv, hhoist⟩ := href.2 _ _ hpath
  have hfilt : (([some sendLabel, some (noiseLabel 0 1), some jumpLabel] :
        List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown).filter
      (impl M0 p0 h).visible =
      [some sendLabel, some (noiseLabel 0 1)] := by
    simp only [List.filter_cons, impl_shown_send, impl_shown_noise, impl_shown_jump,
      impl_visible_send, impl_visible_noise, ↓reduceIte, List.filter_nil]
  have hvis : obs.filter (impl M0 p0 h).visible =
      [some sendLabel, some (noiseLabel 0 1)] :=
    (Hoist.visible hhoist).trans hfilt
  have hlen2 : (obs.filter (impl M0 p0 h).visible).length = 2 :=
    congrArg List.length hvis
  have hmem : ∀ l ∈ obs, l = some sendLabel ∨ l = some (noiseLabel 0 1) := by
    intro l hl
    have hl2 : l ∈ ([some sendLabel, some (noiseLabel 0 1), some jumpLabel] :
        List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown :=
      (hoist_perm hhoist).mem_iff.mp hl
    have hfilt2 : ([some sendLabel, some (noiseLabel 0 1), some jumpLabel] :
        List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown =
        [some sendLabel, some (noiseLabel 0 1)] := by
      simp only [List.filter_cons, impl_shown_send, impl_shown_noise, impl_shown_jump,
        ↓reduceIte, List.filter_nil]
    rw [hfilt2] at hl2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
    exact hl2
  have hdone3 : Done (impl M0 p0 h) 0 s3 := done_p0 hf hc hinv3 hpc3
  have hdone' : Done (impl M0 p0 h) 0 t' := by
    have hlaw := IdealRun.impl_lawful (M := M0) (p := p0) (h := h)
    exact hlaw.2.2.2.1 0 (hlaw.2.1 hequiv) hdone3
  have huarch : t'.uarch 0 = s3.uarch 0 := congrFun hequiv.1.2.2.1 0
  have hLnObs : some (noiseLabel 0 1) ∈ obs := by
    have h1 : some (noiseLabel 0 1) ∈ obs.filter (impl M0 p0 h).visible := by
      rw [hvis]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    exact (List.mem_filter.mp h1).1
  cases hrun with
  | nil s hn =>
    simp only [List.filter_nil, List.length_nil] at hlen2
    cases hlen2
  | cons hs hk rest =>
    rename_i k u o os
    cases hs with
    | env hstepE hactorE =>
      obtain ⟨hshownL, hlEq⟩ := env_noise_label hf hc p0Inv_init hstepE hactorE
        (fun hs => List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_self, hs⟩)) hmem
      subst hlEq
      rw [hshownLn] at hvis
      simp only [List.filter_append, hfilterLn] at hvis
      injection hvis with h1 _
      simp only [sendLabel, noiseLabel] at h1
      injection h1 with h1a
      have hfst := congrArg Prod.fst h1a
      cases hfst
    | unit hunit =>
      rename_i c ls
      obtain ⟨hpathu, hne, hvc, hdoneU⟩ := hunit
      have hc0 : c = 0 := seg_c0 hf hc hpathu hne p0Inv_init
      subst hc0
      have hvc1 : (ls.filter (impl M0 p0 h).visible).length ≤ 1 := by
        obtain ⟨n, hnv, hnle⟩ := hvc
        rw [visCount_filter hnv] at hnle
        exact hnle
      have hmemSeg : ∀ l ∈ ls.filter (impl M0 p0 h).shown,
          l = some sendLabel ∨ l = some (noiseLabel 0 1) :=
        fun l hl => hmem l (List.mem_append_left _ hl)
      rcases seg_cases hf hc hpathu p0Inv_init hpc0 hne hvc1 hmemSeg with
        ⟨hls, hpcu, hu2⟩ | ⟨hls, hpcu, hu2⟩
      · exact not_done_p0 hf hc hu2 hpcu hdoneU
      · subst hls
        cases rest with
        | nil s hn =>
          rw [hshownLsLj] at hlen2
          simp only [List.filter_append, hfilterLs, List.length_append, List.length_cons,
            List.length_nil, List.filter_nil] at hlen2
          omega
        | cons hs2 hk2 rest2 =>
          rename_i k2 u2 o2 os2
          cases hs2 with
          | env hstepE2 hactorE2 =>
            obtain ⟨hshownL, hlEq⟩ := env_noise_label hf hc hu2 hstepE2 hactorE2
              (fun hs => List.mem_append_left _
                (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_self, hs⟩))) hmem
            subst hlEq
            rw [hshownLsLj, hshownLn] at hlen2
            cases rest2 with
            | nil s hn =>
              have hu2eq : u2 = ⟨u.ref, u.ctl, upd u.uarch 0 1, u.timeline⟩ :=
                (implStep_p0_class hf hc hu2 hstepE2).2.2.2.2.1 0 1 rfl
              have hu2val : u2.uarch 0 = 1 := by
                rw [hu2eq]
                exact updAtSelf _ _ _
              rw [hu2val, hs3uarch0] at huarch
              cases huarch
            | cons hs3 hk3 rest3 =>
              rename_i k3 u3 o3 os3
              have hsucc := (implStep_p0_class hf hc hu2 hstepE2).2.2.2.2.1 0 1 rfl
              have hpcu2 : (u2.ctl 0).pc = 0 := by
                rw [hsucc]
                exact hpcu
              have hu2inv : P0Inv u2 := (implStep_p0_class hf hc hu2 hstepE2).1
              cases hs3 with
              | env hstepE3 hactorE3 =>
                obtain ⟨hshownL3, hlEq3⟩ := env_noise_label hf hc hu2inv hstepE3 hactorE3
                  (fun hs => List.mem_append_left _
                    (List.mem_append_right _
                      (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_self, hs⟩))))
                  hmem
                subst hlEq3
                rw [hshownLn] at hlen2
                simp only [List.filter_append, hfilterLs, hfilterLn, List.length_append,
                  List.length_cons, List.length_nil] at hlen2
                omega
              | unit hunit3 =>
                rename_i c3 ls3
                obtain ⟨hpath3, hne3, hvc3, hdoneU3⟩ := hunit3
                have hc03 : c3 = 0 := seg_c0 hf hc hpath3 hne3 hu2inv
                subst hc03
                have hvc13 : (ls3.filter (impl M0 p0 h).visible).length ≤ 1 := by
                  obtain ⟨n, hnv, hnle⟩ := hvc3
                  rw [visCount_filter hnv] at hnle
                  exact hnle
                have hmemSeg3 : ∀ l ∈ ls3.filter (impl M0 p0 h).shown,
                    l = some sendLabel ∨ l = some (noiseLabel 0 1) :=
                  fun l hl => hmem l (List.mem_append_left _
                    (List.mem_append_right _ (List.mem_append_right _ hl)))
                rcases seg_cases hf hc hpath3 hu2inv hpcu2 hne3 hvc13 hmemSeg3 with
                  ⟨hls3, hpcu3, hu3⟩ | ⟨hls3, hpcu3, hu3⟩
                · exact not_done_p0 hf hc hu3 hpcu3 hdoneU3
                · subst hls3
                  rw [hshownLsLj] at hlen2
                  simp only [List.filter_append, hfilterLs, hfilterLn, List.length_append,
                    List.length_cons, List.length_nil] at hlen2
                  omega
            | part hp3 hvc3 hne3 hc3 rest3 =>
              rename_i c3 u3 ls3 os3
              have hc03 : c3 = 0 := seg_c0 hf hc hp3 hne3 hu2inv
              subst hc03
              have hvc13 : (ls3.filter (impl M0 p0 h).visible).length ≤ 1 := by
                obtain ⟨n, hnv, hnle⟩ := hvc3
                rw [visCount_filter hnv] at hnle
                exact hnle
              have hmemSeg3 : ∀ l ∈ ls3.filter (impl M0 p0 h).shown,
                  l = some sendLabel ∨ l = some (noiseLabel 0 1) :=
                fun l hl => hmem l (List.mem_append_left _
                  (List.mem_append_right _ (List.mem_append_right _ hl)))
              have hsucc := (implStep_p0_class hf hc hu2 hstepE2).2.2.2.2.1 0 1 rfl
              have hpcu2 : (u2.ctl 0).pc = 0 := by
                rw [hsucc]
                exact hpcu
              have hu2inv : P0Inv u2 := (implStep_p0_class hf hc hu2 hstepE2).1
              rcases seg_cases hf hc hp3 hu2inv hpcu2 hne3 hvc13 hmemSeg3 with
                ⟨hls3, hpcu3, hu3⟩ | ⟨hls3, hpcu3, hu3⟩
              · subst hls3
                rw [hshownLs] at hlen2
                simp only [List.filter_append, hfilterLs, hfilterLn, List.length_append,
                  List.length_cons, List.length_nil] at hlen2
                omega
              · subst hls3
                rw [hshownLsLj] at hlen2
                simp only [List.filter_append, hfilterLs, hfilterLn, List.length_append,
                  List.length_cons, List.length_nil] at hlen2
                omega
          | unit hunit2 =>
            rename_i c2 ls2
            obtain ⟨hpath2, hne2, hvc2, hdoneU2⟩ := hunit2
            have hc02 : c2 = 0 := seg_c0 hf hc hpath2 hne2 hu2
            subst hc02
            have hvc12 : (ls2.filter (impl M0 p0 h).visible).length ≤ 1 := by
              obtain ⟨n, hnv, hnle⟩ := hvc2
              rw [visCount_filter hnv] at hnle
              exact hnle
            have hmemSeg2 : ∀ l ∈ ls2.filter (impl M0 p0 h).shown,
                l = some sendLabel ∨ l = some (noiseLabel 0 1) :=
              fun l hl => hmem l (List.mem_append_left _
                (List.mem_append_right _ hl))
            rcases seg_cases hf hc hpath2 hu2 hpcu hne2 hvc12 hmemSeg2 with
              ⟨hls2, hpcu2, hu3⟩ | ⟨hls2, hpcu2, hu3⟩
            · exact not_done_p0 hf hc hu3 hpcu2 hdoneU2
            · subst hls2
              rw [hshownLsLj, hshownLsLj] at hlen2
              simp only [List.filter_append, hfilterLs, List.length_append,
                List.length_cons, List.length_nil] at hlen2
              have hlenOs2 : (os2.filter (impl M0 p0 h).visible).length = 0 := by omega
              have hLnOs2 : some (noiseLabel 0 1) ∈ os2 := by
                have h1 : some (noiseLabel 0 1) ∈ obs := hLnObs
                rw [hshownLsLj, hshownLsLj] at h1
                simp only [List.mem_append, List.mem_cons, List.mem_singleton] at h1
                rcases h1 with h1 | h1 | h1
                · simp only [sendLabel, noiseLabel] at h1
                  injection h1 with h1a
                  have hfst := congrArg Prod.fst h1a
                  cases hfst
                · simp only [sendLabel, noiseLabel] at h1
                  injection h1 with h1a
                  have hfst := congrArg Prod.fst h1a
                  cases hfst
                · exact h1
              have hmem3 : some (noiseLabel 0 1) ∈ os2.filter (impl M0 p0 h).visible :=
                List.mem_filter.mpr ⟨hLnOs2, impl_visible_noise⟩
              have hpos := List.length_pos_of_mem hmem3
              omega
        | part hp2 hvc2 hne2 hc2 rest2 =>
          rename_i c2 u2 ls2 os2
          have hc02 : c2 = 0 := seg_c0 hf hc hp2 hne2 hu2
          subst hc02
          have hvc12 : (ls2.filter (impl M0 p0 h).visible).length ≤ 1 := by
            obtain ⟨n, hnv, hnle⟩ := hvc2
            rw [visCount_filter hnv] at hnle
            exact hnle
          have hmemSeg2 : ∀ l ∈ ls2.filter (impl M0 p0 h).shown,
              l = some sendLabel ∨ l = some (noiseLabel 0 1) :=
            fun l hl => hmem l (List.mem_append_left _
              (List.mem_append_right _ hl))
          rcases seg_cases hf hc hp2 hu2 hpcu hne2 hvc12 hmemSeg2 with
            ⟨hls2, hpcu2, hu3⟩ | ⟨hls2, hpcu2, hu3⟩
          · subst hls2
            rw [hshownLsLj, hshownLs] at hlen2
            simp only [List.filter_append, hfilterLs, List.length_append,
              List.length_cons, List.length_nil] at hlen2
            have hlenOs2 : (os2.filter (impl M0 p0 h).visible).length = 0 := by omega
            have hLnOs2 : some (noiseLabel 0 1) ∈ os2 := by
              have h1 : some (noiseLabel 0 1) ∈ obs := hLnObs
              rw [hshownLsLj, hshownLs] at h1
              simp only [List.mem_append, List.mem_cons, List.mem_singleton] at h1
              rcases h1 with h1 | h1 | h1
              · simp only [sendLabel, noiseLabel] at h1
                injection h1 with h1a
                have hfst := congrArg Prod.fst h1a
                cases hfst
              · simp only [sendLabel, noiseLabel] at h1
                injection h1 with h1a
                have hfst := congrArg Prod.fst h1a
                cases hfst
              · exact h1
            have hmem3 : some (noiseLabel 0 1) ∈ os2.filter (impl M0 p0 h).visible :=
              List.mem_filter.mpr ⟨hLnOs2, impl_visible_noise⟩
            have hpos := List.length_pos_of_mem hmem3
            omega
          · subst hls2
            rw [hshownLsLj, hshownLsLj] at hlen2
            simp only [List.filter_append, hfilterLs, List.length_append,
              List.length_cons, List.length_nil] at hlen2
            have hlenOs2 : (os2.filter (impl M0 p0 h).visible).length = 0 := by omega
            have hLnOs2 : some (noiseLabel 0 1) ∈ os2 := by
              have h1 : some (noiseLabel 0 1) ∈ obs := hLnObs
              rw [hshownLsLj, hshownLsLj] at h1
              simp only [List.mem_append, List.mem_cons, List.mem_singleton] at h1
              rcases h1 with h1 | h1 | h1
              · simp only [sendLabel, noiseLabel] at h1
                injection h1 with h1a
                have hfst := congrArg Prod.fst h1a
                cases hfst
              · simp only [sendLabel, noiseLabel] at h1
                injection h1 with h1a
                have hfst := congrArg Prod.fst h1a
                cases hfst
              · exact h1
            have hmem3 : some (noiseLabel 0 1) ∈ os2.filter (impl M0 p0 h).visible :=
              List.mem_filter.mpr ⟨hLnOs2, impl_visible_noise⟩
            have hpos := List.length_pos_of_mem hmem3
            omega
  | part hp hvc hne hcnot rest =>
    rename_i c u ls os
    have hc0 : c = 0 := seg_c0 hf hc hp hne p0Inv_init
    subst hc0
    have hvc1 : (ls.filter (impl M0 p0 h).visible).length ≤ 1 := by
      obtain ⟨n, hnv, hnle⟩ := hvc
      rw [visCount_filter hnv] at hnle
      exact hnle
    have hmemSeg : ∀ l ∈ ls.filter (impl M0 p0 h).shown,
        l = some sendLabel ∨ l = some (noiseLabel 0 1) :=
      fun l hl => hmem l (List.mem_append_left _ hl)
    rcases seg_cases hf hc hp p0Inv_init hpc0 hne hvc1 hmemSeg with
      ⟨hls, hpcu, hu2⟩ | ⟨hls, hpcu, hu2⟩ <;>
      exact susp_zero_false hf hc rest List.mem_cons_self hu2
        (fun l hl => hmem l (List.mem_append_right _ hl)) hdone'

/-- The A leg of `RefinesIdeal` in `GabbroGoal` does not hold for `M0` at `p0`: there is
    hardware satisfying the rows of `p0` for which `impl M0 p0 h` does not refine its ideal. -/
theorem k3_refinesIdealA_counter :
    ∃ h, M0.rowsHold p0 h ∧ ¬ RefinesIdeal (impl M0 p0 h) (M0.init p0) := by
  obtain ⟨h, hrows, hcrash, htc, hot, htch⟩ := p0_counter_hw
  exact ⟨h, hrows, counter_not_refines hrows hcrash htc hot htch⟩

/-- The universal A leg of `GabbroGoal` does not hold for `M0`. -/
theorem k3_refinesIdealA_false :
    ¬ ∀ p h, M0.accepts p → M0.rowsHold p h →
      RefinesIdeal (impl M0 p h) (M0.init p) := by
  intro hall
  obtain ⟨h, hrows, hcrash, htc, hot, htch⟩ := p0_counter_hw
  exact counter_not_refines hrows hcrash htc hot htch (hall p0 h m0_accepts_p0 hrows)

end Gabbro.Core.Goal
