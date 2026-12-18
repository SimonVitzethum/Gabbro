module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn4.PmDone
public import Core.Trusted.Proofs.K3.M1.F1.FamB.RefinesAPos

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The preempt unit of context `0` at `p_preempt` (assignment K3-W6b): the
  preempt at address `4` and the overwriting `const 0` at address `5` form
  one unit. After the preempt, context `2` is ended, so only environment
  steps intervene; they are collected into a foreign run over the suspended
  context `0`, the `const` closes the unit by `IRun.split` (the preempt is
  visible and forces context `2` out, the silent `const` touches nothing),
  a crash or the end of the run leaves the beginning segment by `IRun.part`.
  The suspended list is arbitrary over the single context `2` (empty at the
  top level, `[2]` inside the split sending unit of context `2`).
-/

/-- The segmented preempt unit of context `0`, from the state after the
    preempt step, over an arbitrary suspended list contained in `{2}`. -/
theorem pm_seg_preempt_aux {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
    (ihmain : ∀ (ls' : List (Option (impl M p_preempt h).Label)) {s' tend : CSys},
      ls'.length < N → PmInv s' →
      Path (impl M p_preempt h) (fun _ _ => True) s' ls' tend →
      ∃ t' obs, IRun (impl M p_preempt h) (fun c => ¬ Done (impl M p_preempt h) c t')
          [] s' obs t' ∧ (impl M p_preempt h).equiv t' tend ∧
        Hoist (impl M p_preempt h) obs (ls'.filter (impl M p_preempt h).shown) ∧
        PmInv t') :
    ∀ (ls : List (Option (impl M p_preempt h).Label)) {susp : List Nat}
      {s0 s1 s t : CSys} {omObs omLabels : List (Option (impl M p_preempt h).Label)},
      (∀ c ∈ susp, c = 2) →
      UnitPath (impl M p_preempt h) 0 (FamB.f1UnitPred M p_preempt h 0) s0
          [(some pmPreemptLabel : Option (impl M p_preempt h).Label)] s1 1 →
      OmRun4 (impl M p_preempt h) [0] s1 omObs s →
      omObs = omLabels.filter (impl M p_preempt h).shown →
      Releases (impl M p_preempt h) 0 omObs = false →
      PmInv s → (s.ctl 0).pc = 8 →
      omLabels.length + ls.length + 1 = N →
      Path (impl M p_preempt h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M p_preempt h) (fun c => ¬ Done (impl M p_preempt h) c t')
          susp s0 obs t' ∧ (impl M p_preempt h).equiv t' t ∧
        Hoist (impl M p_preempt h) obs
          ((([(some pmPreemptLabel : Option (impl M p_preempt h).Label)] ++ omLabels) ++ ls).filter
            (impl M p_preempt h).shown) ∧
        PmInv t' := by
  intro ls
  induction ls with
  | nil =>
      intro susp s0 s1 s t omObs omLabels hsusp hup hom homobs hrel hs hpc hlen hpath
      rcases Path.inv hpath with ⟨-, rfl⟩ | ⟨l', u, ms, hls, -, -, -⟩
      · have eP : ([(some pmPreemptLabel : Option (impl M p_preempt h).Label)].filter
            (impl M p_preempt h).shown) =
            [(some pmPreemptLabel : Option (impl M p_preempt h).Label)] :=
          List.filter_cons_of_pos pm_shown_preempt
        have efilter : susp.filter (fun d => !Releases (impl M p_preempt h) d
            (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)]).filter
              (impl M p_preempt h).shown)) = [] :=
          filter_releases_nil (fun d hd => by
            have hd2 : d = 2 := hsusp d hd
            subst hd2
            rw [eP]
            exact pm_releases2_preempt)
        have hnilproof : ∀ c ∈ ([0] : List Nat).filter
              (fun d => !Releases (impl M p_preempt h) d omObs),
            ¬ Done (impl M p_preempt h) c s := by
          intro c hcmem
          have hc0 : c = 0 := List.mem_singleton.mp (List.mem_filter.mp hcmem).1
          subst hc0
          exact pm_not_done0 hE hf hc hs (Or.inr hpc)
        have hnil : IRun (impl M p_preempt h) (fun c => ¬ Done (impl M p_preempt h) c s)
            (([0] : List Nat).filter (fun d => !Releases (impl M p_preempt h) d omObs))
            s [] s :=
          IRun.nil (M := impl M p_preempt h) s hnilproof
        have htail : IRun (impl M p_preempt h) (fun c => ¬ Done (impl M p_preempt h) c s)
            (0 :: susp.filter (fun d => !Releases (impl M p_preempt h) d
              (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)]).filter
                (impl M p_preempt h).shown)))
            s1 (omObs ++ []) s := by
          rw [efilter]
          exact OmRun4.trans4 hom hnil
        refine ⟨s, _, IRun.part ⟨1, hup, le_refl 1⟩ (List.cons_ne_nil _ _)
          (by
            intro hmem
            have hc2 : (0 : Nat) = 2 := hsusp 0 hmem
            omega) htail, impl_lawful.1 s, ?_, hs⟩
        simp only [List.append_nil, List.filter_append, ← homobs]
        exact Hoist.refl _
      · cases hls
  | cons l ls ih =>
      intro susp s0 s1 s t omObs omLabels hsusp hup hom homobs hrel hs hpc hlen hpath
      rcases Path.inv hpath with ⟨h1, -⟩ | ⟨l', u, ms, hls, hstep, -, hpathrest⟩
      · cases h1
      · injection hls with hl1 hls2
        subst hl1
        subst hls2
        obtain ⟨hu', hlform, hpcfact⟩ := implStep_pm_class hE hf hc hs hstep
        have hlenN : omLabels.length + ls.length + 2 = N := by
          simp only [List.length_cons] at hlen
          omega
        have eP : ([(some pmPreemptLabel : Option (impl M p_preempt h).Label)].filter
            (impl M p_preempt h).shown) =
            [(some pmPreemptLabel : Option (impl M p_preempt h).Label)] :=
          List.filter_cons_of_pos pm_shown_preempt
        have efilter : susp.filter (fun d => !Releases (impl M p_preempt h) d
            (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)]).filter
              (impl M p_preempt h).shown)) = [] :=
          filter_releases_nil (fun d hd => by
            have hd2 : d = 2 := hsusp d hd
            subst hd2
            rw [eP]
            exact pm_releases2_preempt)
        rcases hpcfact with ⟨hlab, hpc1, -, -, -⟩ | ⟨hlab, hpc1, -, -⟩ |
          ⟨hlab, hpc1, -, -⟩ | ⟨hlab, hpc1, -, -⟩ | ⟨hlab, hpc1, -, -, -, -⟩ |
          ⟨hlab, hpc1, -, -, -, -⟩ | ⟨hlab, -, -, -, hend2, -⟩ |
          ⟨hlab, -, -, -, hend2, -⟩ | ⟨c, m, hlab, hpcKeep⟩ | ⟨hlab, -, -⟩ |
          ⟨x, hlab, hpcKeep⟩ | ⟨c, pc, n, sc, ds, hlab, hpcKeep⟩ |
          ⟨cell, wt, hlab, hpcKeep⟩ | ⟨x, hlab, hpcKeep⟩
        · -- the overwriting const closes the unit by split
          subst hlab
          have hvpc6 : (u.ctl 0).pc = 9 := by
            rcases hpc1 with ⟨h2, -⟩ | ⟨h2, h3⟩
            · omega
            · exact h3
          have hlenlt : ls.length < N := by omega
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ihmain ls hlenlt hu' hpathrest
          have hup2 : UnitPath (impl M p_preempt h) 0
              (FamB.f1UnitPred M p_preempt h 0) s [some FamB.f1JumpLabel] u
              (0 + (if (impl M p_preempt h).visible (some FamB.f1JumpLabel) &&
                !((impl M p_preempt h).midCan s (some FamB.f1JumpLabel) 0) then 1
                else 0)) :=
            UnitPath.cons hstep
              (show FamB.f1UnitPred M p_preempt h 0 s (some FamB.f1JumpLabel) from
                Or.inl ⟨FamB.impl_actor_jump, FamB.impl_error_jump⟩) (UnitPath.nil u)
          have hcontrib : (if (impl M p_preempt h).visible (some FamB.f1JumpLabel) &&
              !((impl M p_preempt h).midCan s (some FamB.f1JumpLabel) 0) then 1 else 0) =
              0 := rfl
          have hupConst : UnitPath (impl M p_preempt h) 0
              (FamB.f1UnitPred M p_preempt h 0) s [some FamB.f1JumpLabel] u 0 :=
            hcontrib ▸ hup2
          have homIRun : IRun (impl M p_preempt h) (fun _ => True)
              (0 :: susp.filter (fun d => !Releases (impl M p_preempt h) d
                (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)]).filter
                  (impl M p_preempt h).shown)))
              s1 omObs s := by
            rw [efilter]
            exact OmRun4.toIRun4 hom (fun c _ => True.intro)
          have hDoneU : Done (impl M p_preempt h) 0 u :=
            pm_done0 hE hf hc hu' (by
              apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
              exact hvpc6)
          have hfoot : ∀ l' ∈ [(some pmPreemptLabel :
                Option (impl M p_preempt h).Label)] ++
                [(some FamB.f1JumpLabel : Option (impl M p_preempt h).Label)],
              (impl M p_preempt h).visible l' = false →
              ∀ x ∈ omObs, ∀ a, (impl M p_preempt h).touches l' a = true →
              (impl M p_preempt h).touches x a = false := by
            intro l' hl' hvis x hx a htouches
            rcases List.mem_append.mp hl' with hmem | hmem
            · have hl'e : l' = some pmPreemptLabel := List.mem_singleton.mp hmem
              subst hl'e
              exact (Bool.false_ne_true (pm_visible_preempt.symm.trans hvis).symm).elim
            · have hl'e : l' = some FamB.f1JumpLabel := List.mem_singleton.mp hmem
              subst hl'e
              exact (Bool.false_ne_true (pm_touches_jump0.symm.trans htouches)).elim
          have efilter2 : susp.filter (fun d => !Releases (impl M p_preempt h) d
              ((([(some pmPreemptLabel : Option (impl M p_preempt h).Label)]).filter
                (impl M p_preempt h).shown) ++ omObs ++
                ([(some FamB.f1JumpLabel : Option (impl M p_preempt h).Label)]).filter
                  (impl M p_preempt h).shown)) = [] :=
            filter_releases_nil (fun d hd => by
              have hd2 : d = 2 := hsusp d hd
              subst hd2
              rw [eP]
              have h1 : Releases (impl M p_preempt h) 2
                  ([(some pmPreemptLabel : Option (impl M p_preempt h).Label)] ++
                    omObs) = true :=
                releases_append_left pm_releases2_preempt
              exact releases_append_left h1)
          have hcont : IRun (impl M p_preempt h)
              (fun c => ¬ Done (impl M p_preempt h) c t')
              (susp.filter (fun d => !Releases (impl M p_preempt h) d
                ((([(some pmPreemptLabel : Option (impl M p_preempt h).Label)]).filter
                  (impl M p_preempt h).shown) ++ omObs ++
                  ([(some FamB.f1JumpLabel : Option (impl M p_preempt h).Label)]).filter
                    (impl M p_preempt h).shown))) u obs' t' := by
            rw [efilter2]
            exact hrun'
          have hnotmem : (0 : Nat) ∉ susp := by
            intro hmem
            have hc2 : (0 : Nat) = 2 := hsusp 0 hmem
            omega
          have hsplit := IRun.split hup (List.cons_ne_nil _ _) hnotmem
            homIRun hrel hfoot hupConst (List.cons_ne_nil _ _) (le_refl 1)
            hDoneU hcont
          have eJ : ([(some FamB.f1JumpLabel :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) = [] :=
            List.filter_cons_of_neg (fun hh => by
              have hcontra := FamB.impl_shown_jump.symm.trans hh
              cases hcontra)
          have eJ2 : (((some FamB.f1JumpLabel :
              Option (impl M p_preempt h).Label) :: ls).filter
              (impl M p_preempt h).shown) = ls.filter (impl M p_preempt h).shown :=
            List.filter_cons_of_neg (fun hh => by
              have hcontra := FamB.impl_shown_jump.symm.trans hh
              cases hcontra)
          refine ⟨t', _, hsplit, hequiv', ?_, hinv'⟩
          simp only [eP, eJ, List.filter_append, eJ2, ← homobs, List.append_nil,
            List.append_assoc]
          exact FamB.hoist_append_left (FamB.hoist_append_left hhoist')
        · exfalso
          omega
        · exfalso
          omega
        · exfalso
          omega
        · exfalso
          omega
        · exfalso
          omega
        · exfalso
          have hendTrue : s.ref.ended 2 = true := hs.2.2.2.1 (Or.inl hpc)
          exact Bool.false_ne_true (hend2.symm.trans hendTrue)
        · exfalso
          have hendTrue : s.ref.ended 2 = true := hs.2.2.2.1 (Or.inl hpc)
          exact Bool.false_ne_true (hend2.symm.trans hendTrue)
        · -- receive: into the foreign run
          subst hlab
          have hpcu : (u.ctl 0).pc = 8 := (hpcKeep 0).trans hpc
          have e1 : ([(some (.env (.recv c m), false) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some (.env (.recv c m), false) : Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_recv
          have hrel' : Releases (impl M p_preempt h) 0
              (omObs ++ ([(some (.env (.recv c m), false) :
                Option (impl M p_preempt h).Label)].filter
                (impl M p_preempt h).shown)) = false := by
            rw [e1]
            exact releases_append_false hrel rfl
          have hom' : omObs ++ ([(some (.env (.recv c m), false) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              (omLabels ++ [(some (.env (.recv c m), false) :
                Option (impl M p_preempt h).Label)]).filter
                (impl M p_preempt h).shown := by
            rw [List.filter_append, ← homobs]
          have hlen' : (omLabels ++ [(some (.env (.recv c m), false) :
              Option (impl M p_preempt h).Label)]).length + ls.length + 1 = N := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlenN ⊢
            omega
          have hk : ∀ c', (none : Option Nat) = some c' →
              c' ∉ [(0 : Nat)].filter (fun d => !Releases (impl M p_preempt h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hsusp hup (OmRun4.append_step hom (IStep.env hstep pm_actor_recv) hk)
              hom' hrel' hu' hpcu hlen' hpathrest
          have heq : (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)] ++
              (omLabels ++ [(some (.env (.recv c m), false) :
                Option (impl M p_preempt h).Label)])) ++ ls) =
              (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)] ++ omLabels) ++
                ((some (.env (.recv c m), false) :
                  Option (impl M p_preempt h).Label) :: ls)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- crash: the beginning segment, then the crash releases
          subst hlab
          have hlenlt : ls.length < N := by omega
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ihmain ls hlenlt hu' hpathrest
          have eC : ([(some (.env .crash, false) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some (.env .crash, false) : Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_crash
          have filtereq : (([(0 : Nat)].filter (fun d => !Releases (impl M p_preempt h) d
              omObs)).filter (fun d => !Releases (impl M p_preempt h) d
              (([(some (.env .crash, false) : Option (impl M p_preempt h).Label)]).filter
                (impl M p_preempt h).shown))) = [] :=
            filter_releases_nil (fun d hd => by
              have hd0 : d = 0 := List.mem_singleton.mp (List.mem_filter.mp hd).1
              subst hd0
              rw [eC]
              exact pm_releases_crash)
          have hcont2 : IRun (impl M p_preempt h)
              (fun c => ¬ Done (impl M p_preempt h) c t')
              ([(0 : Nat)].filter (fun d => !Releases (impl M p_preempt h) d omObs)) s
              ([(some (.env .crash, false) : Option (impl M p_preempt h).Label)].filter
                (impl M p_preempt h).shown ++ obs') t' :=
            IRun.cons (IStep.env hstep pm_actor_crash) (fun c hc => by cases hc) (by
              rw [filtereq]
              exact hrun')
          have htail : IRun (impl M p_preempt h)
              (fun c => ¬ Done (impl M p_preempt h) c t')
              (0 :: susp.filter (fun d => !Releases (impl M p_preempt h) d
                (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)]).filter
                  (impl M p_preempt h).shown)))
              s1 (omObs ++ (([(some (.env .crash, false) :
                Option (impl M p_preempt h).Label)]).filter
                (impl M p_preempt h).shown ++ obs')) t' := by
            rw [efilter]
            exact OmRun4.trans4 hom hcont2
          have eC2 : (((some (.env .crash, false) :
              Option (impl M p_preempt h).Label) :: ls).filter
              (impl M p_preempt h).shown) =
              [(some (.env .crash, false) : Option (impl M p_preempt h).Label)] ++
                ls.filter (impl M p_preempt h).shown :=
            List.filter_cons_of_pos pm_shown_crash
          refine ⟨t', _, IRun.part ⟨1, hup, le_refl 1⟩ (List.cons_ne_nil _ _)
            (by
              intro hmem
              have hc2 : (0 : Nat) = 2 := hsusp 0 hmem
              omega) htail, hequiv', ?_, hinv'⟩
          simp only [List.filter_append, eP, eC, eC2, ← homobs, List.append_assoc]
          apply FamB.hoist_append_left
          apply FamB.hoist_append_left
          exact FamB.hoist_append_left hhoist'
        · -- write-back: into the foreign run
          subst hlab
          have hpcu : (u.ctl 0).pc = 8 := (hpcKeep 0).trans hpc
          have e1 : ([(some (.env (.writeBack x), false) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some (.env (.writeBack x), false) : Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_writeBack
          have hrel' : Releases (impl M p_preempt h) 0
              (omObs ++ ([(some (.env (.writeBack x), false) :
                Option (impl M p_preempt h).Label)].filter
                (impl M p_preempt h).shown)) = false := by
            rw [e1]
            exact releases_append_false hrel rfl
          have hom' : omObs ++ ([(some (.env (.writeBack x), false) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              (omLabels ++ [(some (.env (.writeBack x), false) :
                Option (impl M p_preempt h).Label)]).filter
                (impl M p_preempt h).shown := by
            rw [List.filter_append, ← homobs]
          have hlen' : (omLabels ++ [(some (.env (.writeBack x), false) :
              Option (impl M p_preempt h).Label)]).length + ls.length + 1 = N := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlenN ⊢
            omega
          have hk : ∀ c', (none : Option Nat) = some c' →
              c' ∉ [(0 : Nat)].filter (fun d => !Releases (impl M p_preempt h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hsusp hup (OmRun4.append_step hom (IStep.env hstep pm_actor_writeBack) hk)
              hom' hrel' hu' hpcu hlen' hpathrest
          have heq : (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)] ++
              (omLabels ++ [(some (.env (.writeBack x), false) :
                Option (impl M p_preempt h).Label)])) ++ ls) =
              (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)] ++ omLabels) ++
                ((some (.env (.writeBack x), false) :
                  Option (impl M p_preempt h).Label) :: ls)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- transient run: into the foreign run
          subst hlab
          have hpcu : (u.ctl 0).pc = 8 := (hpcKeep 0).trans hpc
          have e1 : ([(some (.spec c pc n 0 0 sc ds, false) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some (.spec c pc n 0 0 sc ds, false) :
                Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_spec
          have hrel' : Releases (impl M p_preempt h) 0
              (omObs ++ ([(some (.spec c pc n 0 0 sc ds, false) :
                Option (impl M p_preempt h).Label)].filter
                (impl M p_preempt h).shown)) = false := by
            rw [e1]
            exact releases_append_false hrel rfl
          have hom' : omObs ++ ([(some (.spec c pc n 0 0 sc ds, false) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              (omLabels ++ [(some (.spec c pc n 0 0 sc ds, false) :
                Option (impl M p_preempt h).Label)]).filter
                (impl M p_preempt h).shown := by
            rw [List.filter_append, ← homobs]
          have hlen' : (omLabels ++ [(some (.spec c pc n 0 0 sc ds, false) :
              Option (impl M p_preempt h).Label)]).length + ls.length + 1 = N := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlenN ⊢
            omega
          have hk : ∀ c', (none : Option Nat) = some c' →
              c' ∉ [(0 : Nat)].filter (fun d => !Releases (impl M p_preempt h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hsusp hup (OmRun4.append_step hom (IStep.env hstep pm_actor_spec) hk)
              hom' hrel' hu' hpcu hlen' hpathrest
          have heq : (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)] ++
              (omLabels ++ [(some (.spec c pc n 0 0 sc ds, false) :
                Option (impl M p_preempt h).Label)])) ++ ls) =
              (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)] ++ omLabels) ++
                ((some (.spec c pc n 0 0 sc ds, false) :
                  Option (impl M p_preempt h).Label) :: ls)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- noise: into the foreign run
          subst hlab
          have hpcu : (u.ctl 0).pc = 8 := (hpcKeep 0).trans hpc
          have e1 : ([(some (FamB.f1NoiseLabel cell wt) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some (FamB.f1NoiseLabel cell wt) :
                Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_noise
          have hrel' : Releases (impl M p_preempt h) 0
              (omObs ++ ([(some (FamB.f1NoiseLabel cell wt) :
                Option (impl M p_preempt h).Label)].filter
                (impl M p_preempt h).shown)) = false := by
            rw [e1]
            exact releases_append_false hrel rfl
          have hom' : omObs ++ ([(some (FamB.f1NoiseLabel cell wt) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              (omLabels ++ [(some (FamB.f1NoiseLabel cell wt) :
                Option (impl M p_preempt h).Label)]).filter
                (impl M p_preempt h).shown := by
            rw [List.filter_append, ← homobs]
          have hlen' : (omLabels ++ [(some (FamB.f1NoiseLabel cell wt) :
              Option (impl M p_preempt h).Label)]).length + ls.length + 1 = N := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlenN ⊢
            omega
          have hk : ∀ c', (none : Option Nat) = some c' →
              c' ∉ [(0 : Nat)].filter (fun d => !Releases (impl M p_preempt h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hsusp hup (OmRun4.append_step hom (IStep.env hstep FamB.impl_actor_noise) hk)
              hom' hrel' hu' hpcu hlen' hpathrest
          have heq : (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)] ++
              (omLabels ++ [(some (FamB.f1NoiseLabel cell wt) :
                Option (impl M p_preempt h).Label)])) ++ ls) =
              (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)] ++ omLabels) ++
                ((some (FamB.f1NoiseLabel cell wt) :
                  Option (impl M p_preempt h).Label) :: ls)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- drain: into the foreign run
          subst hlab
          have hpcu : (u.ctl 0).pc = 8 := (hpcKeep 0).trans hpc
          have e1 : ([(some (.env (.drainDev x), false) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some (.env (.drainDev x), false) :
                Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_drain
          have hrel' : Releases (impl M p_preempt h) 0
              (omObs ++ ([(some (.env (.drainDev x), false) :
                Option (impl M p_preempt h).Label)].filter
                (impl M p_preempt h).shown)) = false := by
            rw [e1]
            exact releases_append_false hrel rfl
          have hom' : omObs ++ ([(some (.env (.drainDev x), false) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              (omLabels ++ [(some (.env (.drainDev x), false) :
                Option (impl M p_preempt h).Label)]).filter
                (impl M p_preempt h).shown := by
            rw [List.filter_append, ← homobs]
          have hlen' : (omLabels ++ [(some (.env (.drainDev x), false) :
              Option (impl M p_preempt h).Label)]).length + ls.length + 1 = N := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlenN ⊢
            omega
          have hk : ∀ c', (none : Option Nat) = some c' →
              c' ∉ [(0 : Nat)].filter (fun d => !Releases (impl M p_preempt h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hsusp hup (OmRun4.append_step hom (IStep.env hstep pm_actor_drain) hk)
              hom' hrel' hu' hpcu hlen' hpathrest
          have heq : (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)] ++
              (omLabels ++ [(some (.env (.drainDev x), false) :
                Option (impl M p_preempt h).Label)])) ++ ls) =
              (([(some pmPreemptLabel : Option (impl M p_preempt h).Label)] ++ omLabels) ++
                ((some (.env (.drainDev x), false) :
                  Option (impl M p_preempt h).Label) :: ls)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'

end Gabbro.Core.Goal.M1
