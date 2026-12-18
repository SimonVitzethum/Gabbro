module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn4.PmSeg0

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The sending unit of context `2` at `p_preempt` (assignment K3-W6b): its send
  at address `11` and its jump at address `12` form one unit. While context `2`
  is suspended between them, context `0` stands at its preempt (address `7`):
  the steps that can intervene are environment steps, collected into a
  foreign run over the suspended context `2`, and the preempt itself. The
  jump closes the unit by `IRun.split` (the send is visible, the jump touches
  nothing); a crash, the end of the run, or the preempt of context `0` leaves
  or ends the beginning segment, the preempt continuing into its own unit
  (`PmSeg0`) inside the suspended continuation.
-/

/-- The segmented sending unit of context `2`, from the state after its send
    at address `11`, over the suspended context `2`. -/
theorem pm_seg_send2_aux {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
    (ihmain : ∀ (ls' : List (Option (impl M p_preempt h).Label)) {s' tend : CSys},
      ls'.length < N → PmInv s' →
      Path (impl M p_preempt h) (fun _ _ => True) s' ls' tend →
      ∃ t' obs, IRun (impl M p_preempt h) (fun c => ¬ Done (impl M p_preempt h) c t')
          [] s' obs t' ∧ (impl M p_preempt h).equiv t' tend ∧
        Hoist (impl M p_preempt h) obs (ls'.filter (impl M p_preempt h).shown) ∧
        PmInv t') :
    ∀ (ls : List (Option (impl M p_preempt h).Label)) {s0 s1 s t : CSys}
      {omObs omLabels : List (Option (impl M p_preempt h).Label)},
      UnitPath (impl M p_preempt h) 2 (FamB.f1UnitPred M p_preempt h 2) s0
          [(some pmSendCLabel : Option (impl M p_preempt h).Label)] s1 1 →
      OmRun4 (impl M p_preempt h) [2] s1 omObs s →
      omObs = omLabels.filter (impl M p_preempt h).shown →
      Releases (impl M p_preempt h) 2 omObs = false →
      PmInv s → (s.ctl 2).pc = 12 → (s.ctl 0).pc = 7 →
      omLabels.length + ls.length + 1 = N →
      Path (impl M p_preempt h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M p_preempt h) (fun c => ¬ Done (impl M p_preempt h) c t')
          [] s0 obs t' ∧ (impl M p_preempt h).equiv t' t ∧
        Hoist (impl M p_preempt h) obs
          ((([(some pmSendCLabel : Option (impl M p_preempt h).Label)] ++ omLabels) ++ ls).filter
            (impl M p_preempt h).shown) ∧
        PmInv t' := by
  intro ls
  induction ls with
  | nil =>
      intro s0 s1 s t omObs omLabels hup hom homobs hrel hs hpc2 hpc0 hlen hpath
      rcases Path.inv hpath with ⟨-, rfl⟩ | ⟨l', u, ms, hls, -, -, -⟩
      · have hst2 : s.ref.started 2 = true := hs.2.2.2.2.2.1 (Or.inl hpc0)
        have hend2 : s.ref.ended 2 = false :=
          hs.2.2.2.2.1 (Or.inr (Or.inr (Or.inr hpc0)))
        have hnilproof : ∀ c ∈ ([2] : List Nat).filter
              (fun d => !Releases (impl M p_preempt h) d omObs),
            ¬ Done (impl M p_preempt h) c s := by
          intro c hcmem
          have hc2 : c = 2 := List.mem_singleton.mp (List.mem_filter.mp hcmem).1
          subst hc2
          exact pm_not_done2 hE hf hc hs hpc2 hst2 hend2
        have hnil : IRun (impl M p_preempt h) (fun c => ¬ Done (impl M p_preempt h) c s)
            (([2] : List Nat).filter (fun d => !Releases (impl M p_preempt h) d omObs))
            s [] s :=
          IRun.nil (M := impl M p_preempt h) s hnilproof
        have htail : IRun (impl M p_preempt h) (fun c => ¬ Done (impl M p_preempt h) c s)
            (2 :: List.filter (fun d => !Releases (impl M p_preempt h) d
              (([(some pmSendCLabel : Option (impl M p_preempt h).Label)]).filter
                (impl M p_preempt h).shown)) [])
            s1 (omObs ++ []) s :=
          OmRun4.trans4 hom hnil
        refine ⟨s, _, IRun.part ⟨1, hup, le_refl 1⟩ (List.cons_ne_nil _ _)
          (by intro hc; cases hc) htail, impl_lawful.1 s, ?_, hs⟩
        simp only [List.append_nil, List.filter_append, ← homobs]
        exact Hoist.refl _
      · cases hls
  | cons l ls ih =>
      intro s0 s1 s t omObs omLabels hup hom homobs hrel hs hpc2 hpc0 hlen hpath
      rcases Path.inv hpath with ⟨h1, -⟩ | ⟨l', u, ms, hls, hstep, -, hpathrest⟩
      · cases h1
      · injection hls with hl1 hls2
        subst hl1
        subst hls2
        obtain ⟨hu', hlform, hpcfact⟩ := implStep_pm_class hE hf hc hs hstep
        have hlenN : omLabels.length + ls.length + 2 = N := by
          simp only [List.length_cons] at hlen
          omega
        rcases hpcfact with ⟨hlab, hpc1, -, -, -⟩ | ⟨hlab, hpc1, -, -⟩ |
          ⟨hlab, hpc1, -, -⟩ | ⟨hlab, hpc1, -, -⟩ |
          ⟨hlab, -, hvpc5, -, -, -⟩ | ⟨hlab, hpc1, -, -, -, -⟩ |
          ⟨hlab, hpc2f, -, -, -, -⟩ | ⟨hlab, -, hvpc8, -, -, -⟩ |
          ⟨c, m, hlab, hpcKeep⟩ | ⟨hlab, -, -⟩ |
          ⟨x, hlab, hpcKeep⟩ | ⟨c, pc, n, sc, ds, hlab, hpcKeep⟩ |
          ⟨cell, wt, hlab, hpcKeep⟩ | ⟨x, hlab, hpcKeep⟩
        · exfalso
          rcases hpc1 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> omega
        · exfalso
          omega
        · exfalso
          omega
        · exfalso
          omega
        · -- the preempt: beginning segment, then its own unit inside
          subst hlab
          have h2len : (some pmPreemptLabel :: ls).length = ls.length + 1 := rfl
          have ihmain0 : ∀ (ls'' : List (Option (impl M p_preempt h).Label))
              {s' tend : CSys}, ls''.length < ls.length + 1 → PmInv s' →
              Path (impl M p_preempt h) (fun _ _ => True) s' ls'' tend →
              ∃ t' obs, IRun (impl M p_preempt h)
                  (fun c => ¬ Done (impl M p_preempt h) c t') [] s' obs t' ∧
                (impl M p_preempt h).equiv t' tend ∧
                Hoist (impl M p_preempt h) obs
                  (ls''.filter (impl M p_preempt h).shown) ∧ PmInv t' :=
            fun ls'' _ _ hlt hs' hp' => ihmain ls'' (by omega) hs' hp'
          have hupPreempt : UnitPath (impl M p_preempt h) 0
              (FamB.f1UnitPred M p_preempt h 0) s [some pmPreemptLabel] u 1 :=
            UnitPath.cons hstep
              (show FamB.f1UnitPred M p_preempt h 0 s (some pmPreemptLabel) from
                Or.inl ⟨pm_actor_preempt, pm_error_preempt⟩) (UnitPath.nil u)
          obtain ⟨t', obs0, hrun0, hequiv0, hhoist0, hinv'⟩ :=
            pm_seg_preempt_aux (susp := [2]) (omObs := []) (omLabels := []) hE hf hc
              ihmain0 ls (fun c hc => List.mem_singleton.mp hc) hupPreempt
              (OmRun4.nil [0] u) rfl rfl hu' hvpc5 (by
                simp only [List.length_nil, Nat.zero_add]) hpathrest
          have e2 : ([2] : List Nat).filter
              (fun d => !Releases (impl M p_preempt h) d omObs) = [2] :=
            filter_releases_self (fun d hd => by
              have hd2 : d = 2 := List.mem_singleton.mp hd
              subst hd2
              exact hrel)
          have hcont : IRun (impl M p_preempt h)
              (fun c => ¬ Done (impl M p_preempt h) c t')
              (([2] : List Nat).filter (fun d => !Releases (impl M p_preempt h) d omObs))
              s obs0 t' := by
            rw [e2]
            exact hrun0
          have htail0 := OmRun4.trans4 hom hcont
          have eSendC : ([(some pmSendCLabel :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some pmSendCLabel : Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_sendC
          refine ⟨t', _, IRun.part ⟨1, hup, le_refl 1⟩ (List.cons_ne_nil _ _)
            (by intro hc; cases hc) htail0, hequiv0, ?_, hinv'⟩
          simp only [List.filter_append, eSendC, ← homobs, List.append_assoc]
          apply FamB.hoist_append_left
          apply FamB.hoist_append_left
          exact hhoist0
        · exfalso
          omega
        · exfalso
          omega
        · -- the jump of context 2 closes the unit by split
          subst hlab
          have hlenlt : ls.length < N := by omega
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ihmain ls hlenlt hu' hpathrest
          have hup2 : UnitPath (impl M p_preempt h) 2
              (FamB.f1UnitPred M p_preempt h 2) s [some pmJump2Label] u
              (0 + (if (impl M p_preempt h).visible (some pmJump2Label) &&
                !((impl M p_preempt h).midCan s (some pmJump2Label) 2) then 1
                else 0)) :=
            UnitPath.cons hstep
              (show FamB.f1UnitPred M p_preempt h 2 s (some pmJump2Label) from
                Or.inl ⟨pm_actor_jump2, pm_error_jump2⟩) (UnitPath.nil u)
          have hcontrib : (if (impl M p_preempt h).visible (some pmJump2Label) &&
              !((impl M p_preempt h).midCan s (some pmJump2Label) 2) then 1 else 0) =
              0 := rfl
          have hupJump : UnitPath (impl M p_preempt h) 2
              (FamB.f1UnitPred M p_preempt h 2) s [some pmJump2Label] u 0 :=
            hcontrib ▸ hup2
          have homIRun : IRun (impl M p_preempt h) (fun _ => True)
              (2 :: List.filter (fun d => !Releases (impl M p_preempt h) d
                (([(some pmSendCLabel : Option (impl M p_preempt h).Label)]).filter
                  (impl M p_preempt h).shown)) [])
              s1 omObs s :=
            OmRun4.toIRun4 hom (fun c _ => True.intro)
          have hDoneU : Done (impl M p_preempt h) 2 u :=
            pm_done2 hE hf hc hu' (Or.inl hvpc8)
          have hfoot : ∀ l' ∈ [(some pmSendCLabel :
                Option (impl M p_preempt h).Label)] ++
                [(some pmJump2Label : Option (impl M p_preempt h).Label)],
              (impl M p_preempt h).visible l' = false →
              ∀ x ∈ omObs, ∀ a, (impl M p_preempt h).touches l' a = true →
              (impl M p_preempt h).touches x a = false := by
            intro l' hl' hvis x hx a htouches
            rcases List.mem_append.mp hl' with hmem | hmem
            · have hl'e : l' = some pmSendCLabel := List.mem_singleton.mp hmem
              subst hl'e
              exact (Bool.false_ne_true (pm_visible_sendC.symm.trans hvis).symm).elim
            · have hl'e : l' = some pmJump2Label := List.mem_singleton.mp hmem
              subst hl'e
              exact (Bool.false_ne_true (pm_touches_jump2.symm.trans htouches)).elim
          have hsplit := IRun.split hup (List.cons_ne_nil _ _) (by intro hc; cases hc)
            homIRun hrel hfoot hupJump (List.cons_ne_nil _ _) (le_refl 1) hDoneU
            hrun'
          have eSendC : ([(some pmSendCLabel :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some pmSendCLabel : Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_sendC
          have eJ : ([(some pmJump2Label :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) = [] :=
            List.filter_cons_of_neg (fun hh => by
              have hcontra := pm_shown_jump2.symm.trans hh
              cases hcontra)
          have eJ2 : (((some pmJump2Label :
              Option (impl M p_preempt h).Label) :: ls).filter
              (impl M p_preempt h).shown) = ls.filter (impl M p_preempt h).shown :=
            List.filter_cons_of_neg (fun hh => by
              have hcontra := pm_shown_jump2.symm.trans hh
              cases hcontra)
          refine ⟨t', _, hsplit, hequiv', ?_, hinv'⟩
          simp only [eSendC, eJ, List.filter_append, eJ2, ← homobs, List.append_nil,
            List.append_assoc]
          exact FamB.hoist_append_left (FamB.hoist_append_left hhoist')
        · -- receive: into the foreign run
          subst hlab
          have hpc2u : (u.ctl 2).pc = 12 := (hpcKeep 2).trans hpc2
          have hpc0u : (u.ctl 0).pc = 7 := (hpcKeep 0).trans hpc0
          have e1 : ([(some (.env (.recv c m), false) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some (.env (.recv c m), false) : Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_recv
          have hrel' : Releases (impl M p_preempt h) 2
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
              c' ∉ [2].filter (fun d => !Releases (impl M p_preempt h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup (OmRun4.append_step hom (IStep.env hstep pm_actor_recv) hk)
              hom' hrel' hu' hpc2u hpc0u hlen' hpathrest
          have heq : (([(some pmSendCLabel : Option (impl M p_preempt h).Label)] ++
              (omLabels ++ [(some (.env (.recv c m), false) :
                Option (impl M p_preempt h).Label)])) ++ ls) =
              (([(some pmSendCLabel : Option (impl M p_preempt h).Label)] ++ omLabels) ++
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
          have filtereq : (([2].filter (fun d => !Releases (impl M p_preempt h) d
              omObs)).filter (fun d => !Releases (impl M p_preempt h) d
              (([(some (.env .crash, false) : Option (impl M p_preempt h).Label)]).filter
                (impl M p_preempt h).shown))) = [] :=
            filter_releases_nil (fun d hd => by
              have hd2 : d = 2 := List.mem_singleton.mp (List.mem_filter.mp hd).1
              subst hd2
              rw [eC]
              exact pm_releases_crash)
          have hcont2 : IRun (impl M p_preempt h)
              (fun c => ¬ Done (impl M p_preempt h) c t')
              (([2] : List Nat).filter (fun d => !Releases (impl M p_preempt h) d omObs)) s
              ([(some (.env .crash, false) : Option (impl M p_preempt h).Label)].filter
                (impl M p_preempt h).shown ++ obs') t' :=
            IRun.cons (IStep.env hstep pm_actor_crash) (fun c hc => by cases hc) (by
              rw [filtereq]
              exact hrun')
          have htail : IRun (impl M p_preempt h)
              (fun c => ¬ Done (impl M p_preempt h) c t')
              (2 :: List.filter (fun d => !Releases (impl M p_preempt h) d
                (([(some pmSendCLabel : Option (impl M p_preempt h).Label)]).filter
                  (impl M p_preempt h).shown)) [])
              s1 (omObs ++ ([(some (.env .crash, false) :
                Option (impl M p_preempt h).Label)].filter
                (impl M p_preempt h).shown ++ obs')) t' :=
            OmRun4.trans4 hom hcont2
          have eSendC : ([(some pmSendCLabel :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some pmSendCLabel : Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_sendC
          have eC2 : (((some (.env .crash, false) :
              Option (impl M p_preempt h).Label) :: ls).filter
              (impl M p_preempt h).shown) =
              [(some (.env .crash, false) : Option (impl M p_preempt h).Label)] ++
                ls.filter (impl M p_preempt h).shown :=
            List.filter_cons_of_pos pm_shown_crash
          refine ⟨t', _, IRun.part ⟨1, hup, le_refl 1⟩ (List.cons_ne_nil _ _)
            (by intro hc; cases hc) htail, hequiv', ?_, hinv'⟩
          simp only [List.filter_append, eSendC, eC, eC2, ← homobs, List.append_assoc]
          apply FamB.hoist_append_left
          apply FamB.hoist_append_left
          exact FamB.hoist_append_left hhoist'
        · -- write-back: into the foreign run
          subst hlab
          have hpc2u : (u.ctl 2).pc = 12 := (hpcKeep 2).trans hpc2
          have hpc0u : (u.ctl 0).pc = 7 := (hpcKeep 0).trans hpc0
          have e1 : ([(some (.env (.writeBack x), false) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some (.env (.writeBack x), false) : Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_writeBack
          have hrel' : Releases (impl M p_preempt h) 2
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
              c' ∉ [2].filter (fun d => !Releases (impl M p_preempt h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup (OmRun4.append_step hom (IStep.env hstep pm_actor_writeBack) hk)
              hom' hrel' hu' hpc2u hpc0u hlen' hpathrest
          have heq : (([(some pmSendCLabel : Option (impl M p_preempt h).Label)] ++
              (omLabels ++ [(some (.env (.writeBack x), false) :
                Option (impl M p_preempt h).Label)])) ++ ls) =
              (([(some pmSendCLabel : Option (impl M p_preempt h).Label)] ++ omLabels) ++
                ((some (.env (.writeBack x), false) :
                  Option (impl M p_preempt h).Label) :: ls)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- transient run: into the foreign run
          subst hlab
          have hpc2u : (u.ctl 2).pc = 12 := (hpcKeep 2).trans hpc2
          have hpc0u : (u.ctl 0).pc = 7 := (hpcKeep 0).trans hpc0
          have e1 : ([(some (.spec c pc n 0 0 sc ds, false) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some (.spec c pc n 0 0 sc ds, false) :
                Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_spec
          have hrel' : Releases (impl M p_preempt h) 2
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
              c' ∉ [2].filter (fun d => !Releases (impl M p_preempt h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup (OmRun4.append_step hom (IStep.env hstep pm_actor_spec) hk)
              hom' hrel' hu' hpc2u hpc0u hlen' hpathrest
          have heq : (([(some pmSendCLabel : Option (impl M p_preempt h).Label)] ++
              (omLabels ++ [(some (.spec c pc n 0 0 sc ds, false) :
                Option (impl M p_preempt h).Label)])) ++ ls) =
              (([(some pmSendCLabel : Option (impl M p_preempt h).Label)] ++ omLabels) ++
                ((some (.spec c pc n 0 0 sc ds, false) :
                  Option (impl M p_preempt h).Label) :: ls)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- noise: into the foreign run
          subst hlab
          have hpc2u : (u.ctl 2).pc = 12 := (hpcKeep 2).trans hpc2
          have hpc0u : (u.ctl 0).pc = 7 := (hpcKeep 0).trans hpc0
          have e1 : ([(some (FamB.f1NoiseLabel cell wt) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some (FamB.f1NoiseLabel cell wt) :
                Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_noise
          have hrel' : Releases (impl M p_preempt h) 2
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
              c' ∉ [2].filter (fun d => !Releases (impl M p_preempt h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup (OmRun4.append_step hom (IStep.env hstep FamB.impl_actor_noise) hk)
              hom' hrel' hu' hpc2u hpc0u hlen' hpathrest
          have heq : (([(some pmSendCLabel : Option (impl M p_preempt h).Label)] ++
              (omLabels ++ [(some (FamB.f1NoiseLabel cell wt) :
                Option (impl M p_preempt h).Label)])) ++ ls) =
              (([(some pmSendCLabel : Option (impl M p_preempt h).Label)] ++ omLabels) ++
                ((some (FamB.f1NoiseLabel cell wt) :
                  Option (impl M p_preempt h).Label) :: ls)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- drain: into the foreign run
          subst hlab
          have hpc2u : (u.ctl 2).pc = 12 := (hpcKeep 2).trans hpc2
          have hpc0u : (u.ctl 0).pc = 7 := (hpcKeep 0).trans hpc0
          have e1 : ([(some ((.env (.drainDev x), false)) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              [(some ((.env (.drainDev x), false)) :
                Option (impl M p_preempt h).Label)] :=
            List.filter_cons_of_pos pm_shown_drain
          have hrel' : Releases (impl M p_preempt h) 2
              (omObs ++ ([(some ((.env (.drainDev x), false)) :
                Option (impl M p_preempt h).Label)].filter
                (impl M p_preempt h).shown)) = false := by
            rw [e1]
            exact releases_append_false hrel rfl
          have hom' : omObs ++ ([(some ((.env (.drainDev x), false)) :
              Option (impl M p_preempt h).Label)].filter
              (impl M p_preempt h).shown) =
              (omLabels ++ [(some ((.env (.drainDev x), false)) :
                Option (impl M p_preempt h).Label)]).filter
                (impl M p_preempt h).shown := by
            rw [List.filter_append, ← homobs]
          have hlen' : (omLabels ++ [(some ((.env (.drainDev x), false)) :
              Option (impl M p_preempt h).Label)]).length + ls.length + 1 = N := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlenN ⊢
            omega
          have hk : ∀ c', (none : Option Nat) = some c' →
              c' ∉ [2].filter (fun d => !Releases (impl M p_preempt h) d omObs) := by
            intro c' hc'
            cases hc'
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup (OmRun4.append_step hom (IStep.env hstep pm_actor_drain) hk)
              hom' hrel' hu' hpc2u hpc0u hlen' hpathrest
          have heq : (([(some pmSendCLabel : Option (impl M p_preempt h).Label)] ++
              (omLabels ++ [(some ((.env (.drainDev x), false)) :
                Option (impl M p_preempt h).Label)])) ++ ls) =
              (([(some pmSendCLabel : Option (impl M p_preempt h).Label)] ++ omLabels) ++
                ((some ((.env (.drainDev x), false)) :
                  Option (impl M p_preempt h).Label) :: ls)) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'

end Gabbro.Core.Goal.M1
