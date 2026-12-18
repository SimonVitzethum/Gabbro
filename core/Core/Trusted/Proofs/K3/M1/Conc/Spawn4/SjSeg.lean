module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn4.SjDone
public import Core.Trusted.Proofs.K3.M1.F1.FamB.RefinesAPos

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The sending tail of `p_spawnjoin` as one unit (assignment K3-W6b): after the
  send at address `6` (resp. `9`) context `0` stands at its jump, context `1`
  is already ended, so only environment steps can intervene before the jump.
  Those steps are collected into a foreign run `OmRun4` over the suspended
  context `0`; the jump closes the unit by `IRun.split` (the send is visible,
  the jump touches nothing, so the footprint premise is vacuous), a crash
  releases the beginning segment by `IRun.part`, and the end of the run leaves
  the beginning segment suspended at the jump.
-/

/-- The segmented sending tail of `p_spawnjoin`, from the state after the send
    at address `6` or `9`, with the intervening environment steps collected in
    the foreign run `hom`. -/
theorem sj_seg_tail_aux {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
    (ihmain : ∀ (ls' : List (Option (impl M p_spawnjoin h).Label)) {s' tend : CSys},
      ls'.length < N → SjInv s' →
      Path (impl M p_spawnjoin h) (fun _ _ => True) s' ls' tend →
      ∃ t' obs, IRun (impl M p_spawnjoin h) (fun c => ¬ Done (impl M p_spawnjoin h) c t')
          [] s' obs t' ∧ (impl M p_spawnjoin h).equiv t' tend ∧
        Hoist (impl M p_spawnjoin h) obs (ls'.filter (impl M p_spawnjoin h).shown) ∧
        SjInv t') :
    ∀ (ls : List (Option (impl M p_spawnjoin h).Label)) {s0 s1 s t : CSys}
      {omObs omLabels : List (Option (impl M p_spawnjoin h).Label)},
      UnitPath (impl M p_spawnjoin h) 0 (FamB.f1UnitPred M p_spawnjoin h 0) s0
          [(some sjSendLabel : Option (impl M p_spawnjoin h).Label)] s1 1 →
      OmRun4 (impl M p_spawnjoin h) [0] s1 omObs s →
      omObs = omLabels.filter (impl M p_spawnjoin h).shown →
      Releases (impl M p_spawnjoin h) 0 omObs = false →
      SjInv s → ((s.ctl 0).pc = 10 ∨ (s.ctl 0).pc = 13) →
      omLabels.length + ls.length + 1 = N →
      Path (impl M p_spawnjoin h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M p_spawnjoin h) (fun c => ¬ Done (impl M p_spawnjoin h) c t')
          [] s0 obs t' ∧ (impl M p_spawnjoin h).equiv t' t ∧
        Hoist (impl M p_spawnjoin h) obs
          ((([(some sjSendLabel : Option (impl M p_spawnjoin h).Label)] ++ omLabels) ++ ls).filter
            (impl M p_spawnjoin h).shown) ∧
        SjInv t' := by
  intro ls
  induction ls with
  | nil =>
      intro s0 s1 s t omObs omLabels hup hom homobs hrel hs hpc hlen hpath
      rcases Path.inv hpath with ⟨-, rfl⟩ | ⟨l', u, ms, hls, -, -, -⟩
      · have hnilproof : ∀ c ∈ ([0] : List Nat).filter
            (fun d => !Releases (impl M p_spawnjoin h) d omObs),
            ¬ Done (impl M p_spawnjoin h) c s := by
          intro c hcmem
          have hc0 : c = 0 := List.mem_singleton.mp (List.mem_filter.mp hcmem).1
          subst hc0
          exact sj_not_done0 hE hf hc hs hpc
        have hnil : IRun (impl M p_spawnjoin h) (fun c => ¬ Done (impl M p_spawnjoin h) c s)
            (([0] : List Nat).filter (fun d => !Releases (impl M p_spawnjoin h) d omObs)) s [] s :=
          IRun.nil (M := impl M p_spawnjoin h) s hnilproof
        have htail : IRun (impl M p_spawnjoin h) (fun c => ¬ Done (impl M p_spawnjoin h) c s)
            (0 :: List.filter (fun d => !Releases (impl M p_spawnjoin h) d
              (([(some sjSendLabel : Option (impl M p_spawnjoin h).Label)]).filter (impl M p_spawnjoin h).shown)) [])
            s1 (omObs ++ []) s :=
          OmRun4.trans4 hom hnil
        refine ⟨s, _, IRun.part ⟨1, hup, le_refl 1⟩ (List.cons_ne_nil _ _)
          (by intro hc; cases hc) htail, impl_lawful.1 s, ?_, hs⟩
        simp only [List.append_nil, List.filter_append, ← homobs]
        exact Hoist.refl _
      · cases hls
  | cons l ls ih =>
      intro s0 s1 s t omObs omLabels hup hom homobs hrel hs hpc hlen hpath
      rcases Path.inv hpath with ⟨h1, -⟩ | ⟨l', u, ms, hls, hstep, -, hpathrest⟩
      · cases h1
      · injection hls with hl1 hls2
        subst hl1
        subst hls2
        obtain ⟨hu', hlform, hpcfact⟩ := implStep_sj_class hE hf hc hs hstep
        have hlenN : omLabels.length + ls.length + 2 = N := by
          simp only [List.length_cons] at hlen
          omega
        rcases hpcfact with ⟨hlab, hpc1⟩ | ⟨hlab, hpc1⟩ | ⟨hlab, hpc1, -⟩ | ⟨hlab, hpc1, -⟩ |
          ⟨hlab, -, hend1, -, -⟩ | ⟨c, m, hlab, hpcKeep⟩ | ⟨hlab, -, -⟩ |
          ⟨x, hlab, hpcKeep⟩ | ⟨c, pc, n, sc, ds, hlab, hpcKeep⟩ |
          ⟨cell, wt, hlab, hpcKeep⟩
        · -- the jump closes the unit by split
          subst hlab
          have hvpc9 : (u.ctl 0).pc = 12 := by
            rcases hpc1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
            · exfalso
              rcases hpc with h4 | h4 <;> omega
            · exact h3
            · exact h3
          have hlenlt : ls.length < N := by omega
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ihmain ls hlenlt hu' hpathrest
          have hup2 : UnitPath (impl M p_spawnjoin h) 0
              (FamB.f1UnitPred M p_spawnjoin h 0) s [some FamB.f1JumpLabel] u
              (0 + (if (impl M p_spawnjoin h).visible (some FamB.f1JumpLabel) &&
                !((impl M p_spawnjoin h).midCan s (some FamB.f1JumpLabel) 0) then 1
                else 0)) :=
            UnitPath.cons hstep
              (show FamB.f1UnitPred M p_spawnjoin h 0 s (some FamB.f1JumpLabel) from
                Or.inl ⟨FamB.impl_actor_jump, FamB.impl_error_jump⟩) (UnitPath.nil u)
          have hcontrib : (if (impl M p_spawnjoin h).visible (some FamB.f1JumpLabel) &&
              !((impl M p_spawnjoin h).midCan s (some FamB.f1JumpLabel) 0) then 1 else 0) =
              0 := rfl
          have hupJump : UnitPath (impl M p_spawnjoin h) 0
              (FamB.f1UnitPred M p_spawnjoin h 0) s
                [(some FamB.f1JumpLabel : Option (impl M p_spawnjoin h).Label)] u 0 :=
            hcontrib ▸ hup2
          have homIRun : IRun (impl M p_spawnjoin h) (fun _ => True)
              (0 :: List.filter (fun d => !Releases (impl M p_spawnjoin h) d
                (([(some sjSendLabel : Option (impl M p_spawnjoin h).Label)]).filter (impl M p_spawnjoin h).shown)) [])
              s1 omObs s :=
            OmRun4.toIRun4 hom (fun c _ => True.intro)
          have hDoneU : Done (impl M p_spawnjoin h) 0 u :=
            sj_done0 hE hf hc hu' (by
              apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
              exact hvpc9)
          have hfoot : ∀ l' ∈ [(some sjSendLabel : Option (impl M p_spawnjoin h).Label)] ++
              [(some FamB.f1JumpLabel : Option (impl M p_spawnjoin h).Label)],
              (impl M p_spawnjoin h).visible l' = false →
              ∀ x ∈ omObs, ∀ a, (impl M p_spawnjoin h).touches l' a = true →
              (impl M p_spawnjoin h).touches x a = false := by
            intro l' hl' hvis x hx a htouches
            rcases List.mem_append.mp hl' with hmem | hmem
            · have hl'e : l' = some sjSendLabel := List.mem_singleton.mp hmem
              subst hl'e
              exact (Bool.false_ne_true (sj_visible_send.symm.trans hvis).symm).elim
            · have hl'e : l' = some FamB.f1JumpLabel := List.mem_singleton.mp hmem
              subst hl'e
              exact (Bool.false_ne_true (sj_touches_jump.symm.trans htouches)).elim
          have hsplit := IRun.split hup (List.cons_ne_nil _ _) (by intro hc; cases hc)
            homIRun hrel hfoot hupJump (List.cons_ne_nil _ _) (le_refl 1) hDoneU hrun'
          have eS : ([(some sjSendLabel : Option (impl M p_spawnjoin h).Label)].filter (impl M p_spawnjoin h).shown) =
              [(some sjSendLabel : Option (impl M p_spawnjoin h).Label)] :=
            List.filter_cons_of_pos sj_shown_send
          have eJ : ([(some FamB.f1JumpLabel : Option (impl M p_spawnjoin h).Label)].filter
              (impl M p_spawnjoin h).shown) = [] :=
            List.filter_cons_of_neg (fun hh => by
              have hcontra := FamB.impl_shown_jump.symm.trans hh
              cases hcontra)
          have eJ2 : ((some FamB.f1JumpLabel :: ls).filter
              (impl M p_spawnjoin h).shown) = ls.filter (impl M p_spawnjoin h).shown :=
            List.filter_cons_of_neg (fun hh => by
              have hcontra := FamB.impl_shown_jump.symm.trans hh
              cases hcontra)
          refine ⟨t', _, hsplit, hequiv', ?_, hinv'⟩
          simp only [eS, eJ, List.filter_append, eJ2, ← homobs, List.append_nil,
            List.append_assoc]
          exact FamB.hoist_append_left (FamB.hoist_append_left hhoist')
        · exfalso
          rcases hpc1 with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩ <;>
            rcases hpc with h3 | h3 <;> omega
        · exfalso
          rcases hpc with h3 | h3 <;> omega
        · exfalso
          rcases hpc with h3 | h3 <;> omega
        · exfalso
          have hendTrue : s.ref.ended 1 = true := hs.2.2.2.1 (by
            rcases hpc with h4 | h4
            · exact Or.inr (Or.inl h4)
            · exact Or.inr (Or.inr (Or.inr h4)))
          exact absurd hendTrue (by rw [hend1]; exact Bool.false_ne_true)
        · -- receive: into the foreign run
          subst hlab
          have hpcu : (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 13 := by
            have hk := hpcKeep 0
            rcases hpc with h4 | h4
            · exact Or.inl (hk.trans h4)
            · exact Or.inr (hk.trans h4)
          have e1 : ([(some (.env (.recv c m), false) : Option (impl M p_spawnjoin h).Label)].filter
              (impl M p_spawnjoin h).shown) = [(some (.env (.recv c m), false) :
                Option (impl M p_spawnjoin h).Label)] :=
            List.filter_cons_of_pos sj_shown_recv
          have hrel' : Releases (impl M p_spawnjoin h) 0
              (omObs ++ ([(some (.env (.recv c m), false) : Option (impl M p_spawnjoin h).Label)].filter
                (impl M p_spawnjoin h).shown)) = false := by
            rw [e1]
            exact releases_append_false hrel rfl
          have hom' : omObs ++ ([(some (.env (.recv c m), false) : Option (impl M p_spawnjoin h).Label)].filter
              (impl M p_spawnjoin h).shown) =
              (omLabels ++ [(some (.env (.recv c m), false) : Option (impl M p_spawnjoin h).Label)]).filter
                (impl M p_spawnjoin h).shown := by
            rw [List.filter_append, ← homobs]
          have hlen' : (omLabels ++ [(some (.env (.recv c m), false) : Option (impl M p_spawnjoin h).Label)]).length +
              ls.length + 1 = N := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlenN ⊢
            omega
          have hk : ∀ c', (none : Option Nat) = some c' →
              c' ∉ ([0] : List Nat).filter (fun d => !Releases (impl M p_spawnjoin h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup (OmRun4.append_step hom (IStep.env hstep sj_actor_recv) hk)
              hom' hrel' hu' hpcu hlen' hpathrest
          have heq : (([(some sjSendLabel : Option (impl M p_spawnjoin h).Label)] ++ (omLabels ++
              [(some (.env (.recv c m), false) : Option (impl M p_spawnjoin h).Label)])) ++ ls) =
              (([(some sjSendLabel : Option (impl M p_spawnjoin h).Label)] ++ omLabels) ++
                ((some (.env (.recv c m), false) : Option (impl M p_spawnjoin h).Label) :: ls)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- crash: the beginning segment, then the crash releases
          subst hlab
          have hlenlt : ls.length < N := by omega
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ihmain ls hlenlt hu' hpathrest
          have eC : ([(some (.env .crash, false) :
              Option (impl M p_spawnjoin h).Label)].filter (impl M p_spawnjoin h).shown) =
              [(some (.env .crash, false) : Option (impl M p_spawnjoin h).Label)] :=
            List.filter_cons_of_pos sj_shown_crash
          have filtereq : ((([0] : List Nat).filter (fun d => !Releases (impl M p_spawnjoin h) d
              omObs)).filter (fun d => !Releases (impl M p_spawnjoin h) d
              (([(some (.env .crash, false) :
                Option (impl M p_spawnjoin h).Label)]).filter
                (impl M p_spawnjoin h).shown))) = [] :=
            filter_releases_nil (fun d hd => by
              have hd0 : d = 0 := List.mem_singleton.mp (List.mem_filter.mp hd).1
              subst hd0
              rw [eC]
              rfl)
          have hcont2 : IRun (impl M p_spawnjoin h)
              (fun c => ¬ Done (impl M p_spawnjoin h) c t')
              (([0] : List Nat).filter (fun d => !Releases (impl M p_spawnjoin h) d omObs)) s
              (([(some (.env .crash, false) : Option (impl M p_spawnjoin h).Label)]).filter
                (impl M p_spawnjoin h).shown ++ obs')
              t' :=
            IRun.cons (IStep.env hstep sj_actor_crash) (fun c hc => by cases hc) (by
              rw [filtereq]
              exact hrun')
          have htail := OmRun4.trans4 hom hcont2
          have eS : ([(some sjSendLabel : Option (impl M p_spawnjoin h).Label)].filter (impl M p_spawnjoin h).shown) =
              [(some sjSendLabel : Option (impl M p_spawnjoin h).Label)] :=
            List.filter_cons_of_pos sj_shown_send
          refine ⟨t', _, IRun.part ⟨1, hup, le_refl 1⟩ (List.cons_ne_nil _ _)
            (by intro hc; cases hc) htail, hequiv', ?_, hinv'⟩
          have eC2 : ((some (.env .crash, false) :: ls).filter
              (impl M p_spawnjoin h).shown) =
              (some (.env .crash, false) :: ls.filter (impl M p_spawnjoin h).shown) :=
            List.filter_cons_of_pos sj_shown_crash
          simp only [List.filter_append, eS, eC, eC2, ← homobs, List.append_assoc]
          apply FamB.hoist_append_left
          apply FamB.hoist_append_left
          exact FamB.hoist_append_left hhoist'
        · -- write-back: into the foreign run
          subst hlab
          have hpcu : (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 13 := by
            have hk := hpcKeep 0
            rcases hpc with h4 | h4
            · exact Or.inl (hk.trans h4)
            · exact Or.inr (hk.trans h4)
          have e1 : ([(some (.env (.writeBack x), false) : Option (impl M p_spawnjoin h).Label)].filter
              (impl M p_spawnjoin h).shown) = [(some (.env (.writeBack x), false) :
                Option (impl M p_spawnjoin h).Label)] :=
            List.filter_cons_of_pos sj_shown_writeBack
          have hrel' : Releases (impl M p_spawnjoin h) 0
              (omObs ++ ([(some (.env (.writeBack x), false) : Option (impl M p_spawnjoin h).Label)].filter
                (impl M p_spawnjoin h).shown)) = false := by
            rw [e1]
            exact releases_append_false hrel rfl
          have hom' : omObs ++ ([(some (.env (.writeBack x), false) : Option (impl M p_spawnjoin h).Label)].filter
              (impl M p_spawnjoin h).shown) =
              (omLabels ++ [(some (.env (.writeBack x), false) : Option (impl M p_spawnjoin h).Label)]).filter
                (impl M p_spawnjoin h).shown := by
            rw [List.filter_append, ← homobs]
          have hlen' : (omLabels ++ [(some (.env (.writeBack x), false) :
              Option (impl M p_spawnjoin h).Label)]).length +
              ls.length + 1 = N := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlenN ⊢
            omega
          have hk : ∀ c', (none : Option Nat) = some c' →
              c' ∉ ([0] : List Nat).filter (fun d => !Releases (impl M p_spawnjoin h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup (OmRun4.append_step hom (IStep.env hstep sj_actor_writeBack) hk)
              hom' hrel' hu' hpcu hlen' hpathrest
          have heq : (([(some sjSendLabel : Option (impl M p_spawnjoin h).Label)] ++ (omLabels ++
              [(some (.env (.writeBack x), false) : Option (impl M p_spawnjoin h).Label)])) ++ ls) =
              (([(some sjSendLabel : Option (impl M p_spawnjoin h).Label)] ++ omLabels) ++
                ((some (.env (.writeBack x), false) :
                  Option (impl M p_spawnjoin h).Label) :: ls)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- transient run: into the foreign run
          subst hlab
          have hpcu : (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 13 := by
            have hk := hpcKeep 0
            rcases hpc with h4 | h4
            · exact Or.inl (hk.trans h4)
            · exact Or.inr (hk.trans h4)
          have e1 : ([(some (.spec c pc n 0 0 sc ds, false) : Option (impl M p_spawnjoin h).Label)].filter
              (impl M p_spawnjoin h).shown) = [(some (.spec c pc n 0 0 sc ds, false) :
                Option (impl M p_spawnjoin h).Label)] :=
            List.filter_cons_of_pos sj_shown_spec
          have hrel' : Releases (impl M p_spawnjoin h) 0
              (omObs ++ ([(some (.spec c pc n 0 0 sc ds, false) : Option (impl M p_spawnjoin h).Label)].filter
                (impl M p_spawnjoin h).shown)) = false := by
            rw [e1]
            exact releases_append_false hrel rfl
          have hom' : omObs ++ ([(some (.spec c pc n 0 0 sc ds, false) : Option (impl M p_spawnjoin h).Label)].filter
              (impl M p_spawnjoin h).shown) =
              (omLabels ++ [(some (.spec c pc n 0 0 sc ds, false) : Option (impl M p_spawnjoin h).Label)]).filter
                (impl M p_spawnjoin h).shown := by
            rw [List.filter_append, ← homobs]
          have hlen' : (omLabels ++ [(some (.spec c pc n 0 0 sc ds, false) :
              Option (impl M p_spawnjoin h).Label)]).length +
              ls.length + 1 = N := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlenN ⊢
            omega
          have hk : ∀ c', (none : Option Nat) = some c' →
              c' ∉ ([0] : List Nat).filter (fun d => !Releases (impl M p_spawnjoin h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup (OmRun4.append_step hom (IStep.env hstep sj_actor_spec) hk)
              hom' hrel' hu' hpcu hlen' hpathrest
          have heq : (([(some sjSendLabel : Option (impl M p_spawnjoin h).Label)] ++ (omLabels ++
              [(some (.spec c pc n 0 0 sc ds, false) : Option (impl M p_spawnjoin h).Label)])) ++ ls) =
              (([(some sjSendLabel : Option (impl M p_spawnjoin h).Label)] ++ omLabels) ++
                ((some (.spec c pc n 0 0 sc ds, false) : Option (impl M p_spawnjoin h).Label) :: ls)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- noise: into the foreign run
          subst hlab
          have hpcu : (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 13 := by
            have hk := hpcKeep 0
            rcases hpc with h4 | h4
            · exact Or.inl (hk.trans h4)
            · exact Or.inr (hk.trans h4)
          have e1 : ([(some (FamB.f1NoiseLabel cell wt) : Option (impl M p_spawnjoin h).Label)].filter
              (impl M p_spawnjoin h).shown) = [(some (FamB.f1NoiseLabel cell wt) :
                Option (impl M p_spawnjoin h).Label)] :=
            List.filter_cons_of_pos sj_shown_noise
          have hrel' : Releases (impl M p_spawnjoin h) 0
              (omObs ++ ([(some (FamB.f1NoiseLabel cell wt) : Option (impl M p_spawnjoin h).Label)].filter
                (impl M p_spawnjoin h).shown)) = false := by
            rw [e1]
            exact releases_append_false hrel rfl
          have hom' : omObs ++ ([(some (FamB.f1NoiseLabel cell wt) : Option (impl M p_spawnjoin h).Label)].filter
              (impl M p_spawnjoin h).shown) =
              (omLabels ++ [(some (FamB.f1NoiseLabel cell wt) : Option (impl M p_spawnjoin h).Label)]).filter
                (impl M p_spawnjoin h).shown := by
            rw [List.filter_append, ← homobs]
          have hlen' : (omLabels ++ [(some (FamB.f1NoiseLabel cell wt) : Option (impl M p_spawnjoin h).Label)]).length +
              ls.length + 1 = N := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlenN ⊢
            omega
          have hk : ∀ c', (none : Option Nat) = some c' →
              c' ∉ ([0] : List Nat).filter (fun d => !Releases (impl M p_spawnjoin h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup (OmRun4.append_step hom (IStep.env hstep FamB.impl_actor_noise) hk)
              hom' hrel' hu' hpcu hlen' hpathrest
          have heq : (([(some sjSendLabel : Option (impl M p_spawnjoin h).Label)] ++ (omLabels ++
              [(some (FamB.f1NoiseLabel cell wt) : Option (impl M p_spawnjoin h).Label)])) ++ ls) =
              (([(some sjSendLabel : Option (impl M p_spawnjoin h).Label)] ++ omLabels) ++
                ((some (FamB.f1NoiseLabel cell wt) :
                  Option (impl M p_spawnjoin h).Label) :: ls)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'

end Gabbro.Core.Goal.M1
