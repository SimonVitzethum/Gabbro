module

public import Core.Trusted.Proofs.K3.RefinesASteps

@[expose] public section

namespace Gabbro.Core.Goal
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun
/-!
  The A leg of `RefinesIdeal` for `M0` at `p0`: a run groups into the sending instruction as one
  unit (write, send, middle steps, jump), single environment steps, and a suspended beginning at
  a crash or the run's end. Middle steps are shown and count not.
-/
/-- The predicate of the steps of a unit of context `c` in the ideal construction. -/
def unitPred (h : Hw) (c : Nat) : CSys → Option (impl M0 p0 h).Label → Prop :=
  fun s l => (impl M0 p0 h).actor s l = some c ∧ (impl M0 p0 h).error l = false ∨
    (impl M0 p0 h).actor s l = none ∧ ((impl M0 p0 h).error l = true ∨
      (impl M0 p0 h).probe l = some c ∨ (impl M0 p0 h).peek l = true ∨
      (impl M0 p0 h).midCan s l c = true)

/-- Appending one step to a unit path. -/
theorem UnitPath.append_step {M : IdealRun.Impl} {c : Nat}
    {P : M.State → Option M.Label → Prop} {s t : M.State}
    {ls : List (Option M.Label)} {n : Nat} (hup : UnitPath M c P s ls t n)
    {t' : M.State} {l : Option M.Label} (hstep : M.step t l t') (hp : P t l) :
    UnitPath M c P s (ls ++ [l]) t'
      (n + (if M.visible l && !M.midCan t l c then 1 else 0)) := by
  revert hstep hp
  induction hup with
  | nil s =>
      intro hstep hp
      exact UnitPath.cons hstep hp (.nil _)
  | cons hs hp' hrest ih =>
      rename_i s₀ u₀ t₀ l₀ ls₀ n₀
      intro hstep hp
      have e : n₀ + (if M.visible l && !M.midCan t₀ l c then 1 else 0) +
            (if M.visible l₀ && !M.midCan s₀ l₀ c then 1 else 0) =
          n₀ + (if M.visible l₀ && !M.midCan s₀ l₀ c then 1 else 0) +
            (if M.visible l && !M.midCan t₀ l c then 1 else 0) := by omega
      exact e ▸ UnitPath.cons hs hp' (ih hstep hp)

/-- Hoisting commutes with a prefix. -/
theorem hoist_append_left {M : IdealRun.Impl} {a x y : List (Option M.Label)}
    (h : Hoist M x y) : Hoist M (a ++ x) (a ++ y) := by
  induction h with
  | refl l => exact Hoist.refl _
  | swap he hv hend hs ht hp =>
      simp only [← List.append_assoc]
      exact Hoist.swap he hv hend hs ht hp
  | late he hv hend hs ht hp =>
      simp only [← List.append_assoc]
      exact Hoist.late he hv hend hs ht hp
  | probe he hv hx ht hpt ha hf hend =>
      simp only [← List.append_assoc]
      exact Hoist.probe he hv hx ht hpt ha hf hend
  | probe' he hv hx ht hpt ha hf hend =>
      simp only [← List.append_assoc]
      exact Hoist.probe' he hv hx ht hpt ha hf hend
  | trans _ _ ih1 ih2 => exact Hoist.trans ih1 ih2

/-- The sending instruction at `p0` as one unit, from `5` (jump) or `3` (write) after the send:
    middle steps and the jump stand in the unit, a crash ends it suspended, and the write at `3`
    closes it at `4`; continued by `ihmain` (states at `3`/`4`). -/
theorem seg_aux {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
    (ihmain : ∀ (ls' : List (Option (impl M0 p0 h).Label)) {s t : CSys}, ls'.length < N →
      P0Inv s → ((s.ctl 0).pc = 3 ∨ (s.ctl 0).pc = 4) →
      Path (impl M0 p0 h) (fun _ _ => True) s ls' t →
      ∃ t' obs, IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c t') [] s obs t' ∧
        (impl M0 p0 h).equiv t' t ∧ Hoist (impl M0 p0 h) obs (ls'.filter (impl M0 p0 h).shown) ∧
        P0Inv t') :
    ∀ (ls : List (Option (impl M0 p0 h).Label)) {s0 s t : CSys}
      {acc : List (Option (impl M0 p0 h).Label)},
      UnitPath (impl M0 p0 h) 0 (unitPred h 0) s0 (some sendLabel :: acc) s 1 →
      P0Inv s0 → P0Inv s → ((s.ctl 0).pc = 5 ∨ (s.ctl 0).pc = 3) →
      acc.length + ls.length + 1 = N →
      Path (impl M0 p0 h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c t') [] s0 obs t' ∧
        (impl M0 p0 h).equiv t' t ∧
        Hoist (impl M0 p0 h) obs ((((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++ ls).filter (impl M0 p0 h).shown) ∧
        P0Inv t' := by
  intro ls
  induction ls with
  | nil =>
      intro s0 s t acc hup _ hu hpc1 _ hpath
      rcases Path.inv hpath with ⟨-, rfl⟩ | ⟨l', u', ms, hls, -, -, -⟩
      · have htail : IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c s)
            (0 :: List.filter (fun d => !Releases (impl M0 p0 h) d
              ((some sendLabel :: acc).filter (impl M0 p0 h).shown)) [])
            s [] s :=
          IRun.nil (M := impl M0 p0 h) (E := fun c => ¬ Done (impl M0 p0 h) c s) s (by
            intro c hcmem
            have hc0 : c = 0 := List.mem_singleton.mp hcmem
            subst hc0
            show ¬ Done (impl M0 p0 h) 0 s
            rcases hpc1 with hpc1 | hpc1
            · exact not_done_p0 hf hc hu hpc1
            · exact not_done_p0_pc3 hf hc hu hpc1)
        refine ⟨s, _, IRun.part ⟨1, hup, le_refl 1⟩ (List.cons_ne_nil _ _) (by intro hc; cases hc)
          htail, impl_lawful.1 s, ?_, hu⟩
        · rw [List.append_nil, List.append_nil]
          exact Hoist.refl _
      · cases hls
  | cons l ls ih =>
      intro s0 s t acc hup hu0 hu hpc1 hlenN hpath
      rcases Path.inv hpath with ⟨h1, -⟩ | ⟨l', u, ms, hls, hstep, -, hpathrest⟩
      · cases h1
      · injection hls with hl1 hls2
        subst hl1
        subst hls2
        obtain ⟨hu', hform, hsendPc, hjumpPc, -, hpcKeep, hcrashPc⟩ :=
          implStep_p0_class hf hc hu hstep
        rcases hform with rfl | rfl | ⟨m, rfl⟩ | rfl | ⟨x, rfl⟩ |
          ⟨pc, n, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩
        · exfalso
          have h1 := (hsendPc rfl).1
          rcases hpc1 with h5 | h3 <;> omega
        · -- jumpLabel: at `5` the jump stands in the unit, at `3` the write closes it
          rcases hpc1 with h5 | h3
          · -- jump stands in the unit
            rcases hjumpPc rfl with ⟨h3', -⟩ | ⟨-, hpcu⟩
            · exfalso; omega
            · have hcontrib : (if (impl M0 p0 h).visible (some jumpLabel) &&
                  !((impl M0 p0 h).midCan s (some jumpLabel) 0) then 1 else 0) = 0 := rfl
              have hup' := UnitPath.append_step hup hstep
                (show unitPred h 0 s (some jumpLabel) from
                  Or.inl ⟨impl_actor_jump, impl_error_jump⟩)
              have hup1 := hcontrib ▸ hup'
              obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
                ih hup1 hu0 hu' (Or.inr hpcu) (by
                  show ((acc ++ ([some jumpLabel] : List (Option (impl M0 p0 h).Label))).length + ls.length + 1 = N)
                  rw [List.length_append]
                  have e2 : ([some jumpLabel] : List (Option (impl M0 p0 h).Label)).length = 1 := rfl
                  have e3 : ((some jumpLabel :: ls) : List (Option (impl M0 p0 h).Label)).length = ls.length + 1 :=
                    @List.length_cons (Option (impl M0 p0 h).Label) (some jumpLabel) ls
                  rw [e2]
                  omega) hpathrest
              have heq : (((some sendLabel :: (acc ++ ([some jumpLabel] : List (Option (impl M0 p0 h).Label)))) : List (Option (impl M0 p0 h).Label)) ++ ls) =
                  (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++ ((some jumpLabel :: ls) : List (Option (impl M0 p0 h).Label))) := by
                simp only [List.append_assoc, List.cons_append, List.nil_append]
              refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
              exact heq ▸ hhoist'
          · -- write closes the unit
            rcases hjumpPc rfl with ⟨-, hpcu⟩ | ⟨h5', -⟩
            · have hcontrib : (if (impl M0 p0 h).visible (some jumpLabel) &&
                  !((impl M0 p0 h).midCan s (some jumpLabel) 0) then 1 else 0) = 0 := rfl
              have hup' := UnitPath.append_step hup hstep
                (show unitPred h 0 s (some jumpLabel) from
                  Or.inl ⟨impl_actor_jump, impl_error_jump⟩)
              have hup1 : UnitPath (impl M0 p0 h) 0 (unitPred h 0) s0
                  ((some sendLabel :: acc) ++ [some jumpLabel]) u 1 := hcontrib ▸ hup'
              have hunit : IsUnit (impl M0 p0 h) 0 s0 ((some sendLabel :: acc) ++ [some jumpLabel]) u :=
                ⟨(by intro hcon; cases hcon),
                  ⟨1, hup1, le_refl 1⟩, done_p0 hf hc hu' hpcu⟩
              have hlenlt : ls.length < N := by
                have e1 : ((some jumpLabel :: ls) : List (Option (impl M0 p0 h).Label)).length = ls.length + 1 :=
                  @List.length_cons (Option (impl M0 p0 h).Label) (some jumpLabel) ls
                omega
              obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
                ihmain ls hlenlt hu' (Or.inr hpcu) hpathrest
              refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
                hequiv', ?_, hinv'⟩
              have eL : (((some sendLabel :: acc) ++ [some jumpLabel]).filter
                    (impl M0 p0 h).shown) ++ obs' =
                  ((some sendLabel :: acc).filter (impl M0 p0 h).shown) ++ obs' := by
                have stepA : (((some sendLabel :: acc) ++ [some jumpLabel]).filter
                      (impl M0 p0 h).shown) =
                    ((some sendLabel :: acc).filter (impl M0 p0 h).shown) ++
                      ([some jumpLabel].filter (impl M0 p0 h).shown) :=
                  @List.filter_append _ (impl M0 p0 h).shown (some sendLabel :: acc) [some jumpLabel]
                have stepB : ([some jumpLabel].filter (impl M0 p0 h).shown) = [] :=
                  List.filter_cons_of_neg (fun hh => by have hcontra := (impl_shown_jump (h := h)).symm.trans hh; cases hcontra)
                rw [stepA, stepB, List.append_nil]
              have eR : ((((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++ ((some jumpLabel :: ls) : List (Option (impl M0 p0 h).Label))).filter
                    (impl M0 p0 h).shown) =
                  ((some sendLabel :: acc).filter (impl M0 p0 h).shown) ++
                    (ls.filter (impl M0 p0 h).shown) := by
                have stepA : ((((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++ ((some jumpLabel :: ls) : List (Option (impl M0 p0 h).Label))).filter
                      (impl M0 p0 h).shown) =
                    ((some sendLabel :: acc).filter (impl M0 p0 h).shown) ++
                      ((some jumpLabel :: ls).filter (impl M0 p0 h).shown) :=
                  @List.filter_append _ (impl M0 p0 h).shown ((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ((some jumpLabel :: ls) : List (Option (impl M0 p0 h).Label))
                have stepB : ((some jumpLabel :: ls).filter (impl M0 p0 h).shown) =
                    (ls.filter (impl M0 p0 h).shown) :=
                  List.filter_cons_of_neg (fun hh => by have hcontra := (impl_shown_jump (h := h)).symm.trans hh; cases hcontra)
                rw [stepA, stepB]
              rw [eL]
              exact eR ▸ hoist_append_left hhoist'
            · exfalso; omega
        · -- receive stands in the unit
          have hmid0 : (impl M0 p0 h).midCan s (some (CEv.env (.recv 0 m), false)) 0 = true :=
            impl_mid_recv_pc1 hf hc hu hpc1
          have hcontrib : (if (impl M0 p0 h).visible (some (CEv.env (.recv 0 m), false)) &&
              !((impl M0 p0 h).midCan s (some (CEv.env (.recv 0 m), false)) 0) then 1 else 0) = 0 := by
            rw [impl_visible_recv, hmid0]
            rfl
          have hup' := UnitPath.append_step hup hstep
            (show unitPred h 0 s (some (CEv.env (.recv 0 m), false)) from
              Or.inr ⟨impl_actor_recv, Or.inr (Or.inr (Or.inr hmid0))⟩)
          have hup1 := hcontrib ▸ hup'
          have hpcu : (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 3 := by
            have hk := hpcKeep (Or.inl ⟨m, rfl⟩)
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hu0 hu' hpcu (by
              show ((acc ++ ([some (CEv.env (.recv 0 m), false)] : List (Option (impl M0 p0 h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : ([some (CEv.env (.recv 0 m), false)] : List (Option (impl M0 p0 h).Label)).length = 1 := rfl
              have e3 : ((some (CEv.env (.recv 0 m), false) :: ls) : List (Option (impl M0 p0 h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M0 p0 h).Label) (some (CEv.env (.recv 0 m), false)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some sendLabel :: (acc ++ ([some (CEv.env (.recv 0 m), false)] : List (Option (impl M0 p0 h).Label)))) : List (Option (impl M0 p0 h).Label)) ++ ls) =
              (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++ ((some (CEv.env (.recv 0 m), false) :: ls) : List (Option (impl M0 p0 h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- crash: suspended beginning, then the crash releases
          have hlenlt : ls.length < N := by
            have e1 : ((some (CEv.env .crash, false) :: ls) : List (Option (impl M0 p0 h).Label)).length = ls.length + 1 :=
              @List.length_cons (Option (impl M0 p0 h).Label) (some (CEv.env .crash, false)) ls
            omega
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ihmain ls hlenlt hu' (Or.inl (hcrashPc rfl)) hpathrest
          have hcrashstep : IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c t')
              [0] s (([some (CEv.env .crash, false)]).filter (impl M0 p0 h).shown ++ obs') t' :=
            IRun.cons (IStep.env hstep impl_actor_crash) (fun c hc => by cases hc) hrun'
          refine ⟨t', _, IRun.part ⟨1, hup, le_refl 1⟩ (List.cons_ne_nil _ _)
            (by intro hc; cases hc) hcrashstep, hequiv', ?_, hinv'⟩
          have eR : ((((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label))++((some (CEv.env .crash, false) :: ls) : List (Option (impl M0 p0 h).Label))).filter
                (impl M0 p0 h).shown) =
              ((some sendLabel :: acc).filter (impl M0 p0 h).shown) ++
                (([some (CEv.env .crash, false)]).filter (impl M0 p0 h).shown ++
                  (ls.filter (impl M0 p0 h).shown)) := by
            have stepA : ((((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++
                  ((some (CEv.env .crash, false) :: ls) : List (Option (impl M0 p0 h).Label))).filter (impl M0 p0 h).shown) =
                ((some sendLabel :: acc).filter (impl M0 p0 h).shown) ++
                  (((some (CEv.env .crash, false) :: ls) : List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown) :=
              @List.filter_append _ (impl M0 p0 h).shown ((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ((some (CEv.env .crash, false) :: ls) : List (Option (impl M0 p0 h).Label))
            have stepB : (((some (CEv.env .crash, false) :: ls) : List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown) =
                some (CEv.env .crash, false) :: (ls.filter (impl M0 p0 h).shown) :=
              List.filter_cons_of_pos impl_shown_crash
            have stepC : (([some (CEv.env .crash, false)]).filter (impl M0 p0 h).shown) =
                [some (CEv.env .crash, false)] :=
              List.filter_cons_of_pos impl_shown_crash
            rw [stepA, stepB, stepC]
            rfl
          exact eR ▸ hoist_append_left (hoist_append_left hhoist')
        · -- write-back stands in the unit
          have hmid0 : (impl M0 p0 h).midCan s (some (CEv.env (.writeBack x), false)) 0 = true :=
            impl_mid_writeBack_pc1 hf hc hu hpc1
          have hcontrib : (if (impl M0 p0 h).visible (some (CEv.env (.writeBack x), false)) &&
              !((impl M0 p0 h).midCan s (some (CEv.env (.writeBack x), false)) 0) then
              1 else 0) = 0 := by
            rw [impl_visible_writeBack, hmid0]
            rfl
          have hup' := UnitPath.append_step hup hstep
            (show unitPred h 0 s (some (CEv.env (.writeBack x), false)) from
              Or.inr ⟨impl_actor_writeBack, Or.inr (Or.inr (Or.inr hmid0))⟩)
          have hup1 := hcontrib ▸ hup'
          have hpcu : (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 3 := by
            have hk := hpcKeep (Or.inr (Or.inl ⟨x, rfl⟩))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hu0 hu' hpcu (by
              show ((acc ++ ([some (CEv.env (.writeBack x), false)] : List (Option (impl M0 p0 h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : ([some (CEv.env (.writeBack x), false)] : List (Option (impl M0 p0 h).Label)).length = 1 := rfl
              have e3 : ((some (CEv.env (.writeBack x), false) :: ls) : List (Option (impl M0 p0 h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M0 p0 h).Label) (some (CEv.env (.writeBack x), false)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some sendLabel :: (acc ++ ([some (CEv.env (.writeBack x), false)] : List (Option (impl M0 p0 h).Label)))) : List (Option (impl M0 p0 h).Label)) ++ ls) =
              (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++ ((some (CEv.env (.writeBack x), false) :: ls) : List (Option (impl M0 p0 h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- transient run stands in the unit as a probe
          have hcontrib : (if (impl M0 p0 h).visible
                (some (CEv.spec 0 pc n 0 0 sc ds, false)) &&
              !((impl M0 p0 h).midCan s (some (CEv.spec 0 pc n 0 0 sc ds, false)) 0) then
              1 else 0) = 0 := by
            rfl
          have hup' := UnitPath.append_step hup hstep
            (show unitPred h 0 s (some (CEv.spec 0 pc n 0 0 sc ds, false)) from
              Or.inr ⟨impl_actor_spec, Or.inr (Or.inl impl_probe_spec)⟩)
          have hup1 := hcontrib ▸ hup'
          have hpcu : (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 3 := by
            have hk := hpcKeep (Or.inr (Or.inr (Or.inl ⟨pc, n, sc, ds, rfl⟩)))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hu0 hu' hpcu (by
              show ((acc ++ ([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M0 p0 h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : ([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M0 p0 h).Label)).length = 1 := rfl
              have e3 : ((some (CEv.spec 0 pc n 0 0 sc ds, false) :: ls) : List (Option (impl M0 p0 h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M0 p0 h).Label) (some (CEv.spec 0 pc n 0 0 sc ds, false)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some sendLabel ::
              (acc ++ ([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M0 p0 h).Label)))) : List (Option (impl M0 p0 h).Label)) ++ ls) =
              (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++ ((some (CEv.spec 0 pc n 0 0 sc ds, false) :: ls) : List (Option (impl M0 p0 h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- noise stands in the unit
          have hmid0 : (impl M0 p0 h).midCan s (some (noiseLabel cell w)) 0 = true :=
            impl_mid_noise_pc1 hf hc hu hpc1
          have hcontrib : (if (impl M0 p0 h).visible (some (noiseLabel cell w)) &&
              !((impl M0 p0 h).midCan s (some (noiseLabel cell w)) 0) then 1 else 0) = 0 := by
            rw [impl_visible_noise, hmid0]
            rfl
          have hup' := UnitPath.append_step hup hstep
            (show unitPred h 0 s (some (noiseLabel cell w)) from
              Or.inr ⟨impl_actor_noise, Or.inr (Or.inr (Or.inr hmid0))⟩)
          have hup1 := hcontrib ▸ hup'
          have hpcu : (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 3 := by
            have hk := hpcKeep (Or.inr (Or.inr (Or.inr ⟨cell, w, rfl⟩)))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hu0 hu' hpcu (by
              show ((acc ++ ([some (noiseLabel cell w)] : List (Option (impl M0 p0 h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : ([some (noiseLabel cell w)] : List (Option (impl M0 p0 h).Label)).length = 1 := rfl
              have e3 : ((some (noiseLabel cell w) :: ls) : List (Option (impl M0 p0 h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M0 p0 h).Label) (some (noiseLabel cell w)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some sendLabel :: (acc ++ ([some (noiseLabel cell w)] : List (Option (impl M0 p0 h).Label)))) : List (Option (impl M0 p0 h).Label)) ++ ls) =
              (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++ ((some (noiseLabel cell w) :: ls) : List (Option (impl M0 p0 h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'

/-- Every run at `p0` from an invariant state groups into ideal units and environment steps. -/
theorem refines_p0_aux {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ (ls : List (Option (impl M0 p0 h).Label)) {s t : CSys}, P0Inv s →
      ((s.ctl 0).pc = 3 ∨ (s.ctl 0).pc = 4) →
      Path (impl M0 p0 h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c t') [] s obs t' ∧
        (impl M0 p0 h).equiv t' t ∧ Hoist (impl M0 p0 h) obs (ls.filter (impl M0 p0 h).shown) ∧
        P0Inv t' := by
  have key : ∀ (N : Nat) (ls : List (Option (impl M0 p0 h).Label)) {s t : CSys},
      ls.length = N → P0Inv s → ((s.ctl 0).pc = 3 ∨ (s.ctl 0).pc = 4) →
      Path (impl M0 p0 h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c t') [] s obs t' ∧
        (impl M0 p0 h).equiv t' t ∧ Hoist (impl M0 p0 h) obs (ls.filter (impl M0 p0 h).shown) ∧
        P0Inv t' := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
        intro ls s t hlen hu hpcS hpath
        rcases Path.inv hpath with ⟨rfl, rfl⟩ | ⟨l', u, ls', hls, hstep, -, hpathrest⟩
        · exact ⟨s, [], IRun.nil (M := impl M0 p0 h) (E := fun c => ¬ Done (impl M0 p0 h) c s) s (by intro c hc; exact absurd hc List.not_mem_nil), impl_lawful.1 s, Hoist.refl [],
            hu⟩
        · subst hls
          obtain ⟨hu', hform, hsendPc, hjumpPc, -, hpcKeep, hcrashPc⟩ :=
            implStep_p0_class hf hc hu hstep
          have hlen' : ls'.length < N := by
            have e1 : (l' :: ls').length = ls'.length + 1 :=
              @List.length_cons _ l' ls'
            omega
          have ihmain : ∀ (ls'' : List (Option (impl M0 p0 h).Label)) {s' t' : CSys},
              ls''.length < N → P0Inv s' → ((s'.ctl 0).pc = 3 ∨ (s'.ctl 0).pc = 4) →
              Path (impl M0 p0 h) (fun _ _ => True) s' ls'' t' →
              ∃ t'' obs, IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c t'') [] s' obs t'' ∧
                (impl M0 p0 h).equiv t'' t' ∧
                Hoist (impl M0 p0 h) obs (ls''.filter (impl M0 p0 h).shown) ∧ P0Inv t'' :=
            fun ls'' _ _ hlt hu'' hpc'' hp'' => ihN ls''.length hlt ls'' rfl hu'' hpc'' hp''
          rcases hform with rfl | rfl | ⟨m, rfl⟩ | rfl | ⟨x, rfl⟩ |
            ⟨pc, n, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩
          · -- send: the segmented unit
            have hup0 : UnitPath (impl M0 p0 h) 0 (unitPred h 0) s [some sendLabel] u 1 :=
              UnitPath.cons hstep (Or.inl ⟨impl_actor_send, impl_error_send⟩) (.nil u)
            exact seg_aux hf hc ihmain ls' hup0 hu hu' (Or.inl (hsendPc rfl).2) (by
              have e1 : ((some sendLabel :: ls') : List (Option (impl M0 p0 h).Label)).length = ls'.length + 1 :=
                @List.length_cons (Option (impl M0 p0 h).Label) (some sendLabel) ls'
              simp only [List.length_nil]
              omega) hpathrest
          · -- the write alone is a unit; the jump at `5` is unreachable from `3`/`4`
            rcases hjumpPc rfl with ⟨-, hpcu⟩ | ⟨h5, -⟩
            · have hunit : IsUnit (impl M0 p0 h) 0 s [some jumpLabel] u :=
                ⟨List.cons_ne_nil _ _, ⟨0, UnitPath.cons hstep
                  (Or.inl ⟨impl_actor_jump, impl_error_jump⟩) (.nil u), Nat.zero_le 1⟩,
                  done_p0 hf hc hu' hpcu⟩
              obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
                ihmain ls' hlen' hu' (Or.inr hpcu) hpathrest
              refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
                hequiv', ?_, hinv'⟩
              exact hhoist'
            · exfalso
              rcases hpcS with h3 | h4 <;> omega
          · -- receive: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' ((hpcKeep (Or.inl ⟨m, rfl⟩)).symm ▸ hpcS) hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_recv)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- crash: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' (Or.inl (hcrashPc rfl)) hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_crash)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- write-back: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' ((hpcKeep (Or.inr (Or.inl ⟨x, rfl⟩))).symm ▸ hpcS) hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_writeBack)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- transient run: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu'
                ((hpcKeep (Or.inr (Or.inr (Or.inl ⟨pc, n, sc, ds, rfl⟩)))).symm ▸ hpcS) hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_spec)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- noise: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' ((hpcKeep (Or.inr (Or.inr (Or.inr ⟨cell, w, rfl⟩)))).symm ▸ hpcS)
                hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_noise)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
  intro ls s t hu hpcS hpath
  exact key ls.length ls rfl hu hpcS hpath

/-- The A leg of `GabbroGoal` holds for `M0`: every accepted program (only `p0`) under rows-holding
    hardware refines its ideal run. -/
theorem k3_refinesIdealA : ∀ p h, M0.accepts p → M0.rowsHold p h →
    IdealRun.RefinesIdeal (impl M0 p h) (M0.init p) := by
  intro p h hacc hrows
  have hp0 : p = p0 := (m0_accepts_iff p).mp hacc
  subst hp0
  obtain ⟨hf, hc⟩ := p0_rowsHold_faultfree hrows
  refine ⟨impl_lawful, fun ls t hpath => ?_⟩
  obtain ⟨t', obs, hrun, hequiv, hhoist, -⟩ :=
    refines_p0_aux hf hc ls p0Inv_init (Or.inl (by
      show ((M0.init p0).ctl 0).pc = 3
      show (Ctl.init (M0.code p0) 0).pc = 3
      simp only [Ctl.init, p0_code_entry])) hpath
  exact ⟨t', obs, hrun, hequiv, hhoist⟩

/-- Satisfiable: a unit of machine A with an interspersed noise step — the write, the send,
    noise on the timing cell, the jump and the write again group as one unit with the send as
    its visible step, from the initial write at `3` to the send at `4` where it ends. -/
theorem impl_mid_noise_unit_erfuellbar :
    ∃ h t, M0.rowsHold p0 h ∧
      IsUnit (impl M0 p0 h) 0 (M0.init p0)
        [some jumpLabel, some sendLabel, some (noiseLabel 0 1), some jumpLabel,
          some jumpLabel] t := by
  obtain ⟨h, hrows, -, -, hot, -⟩ := p0_counter_hw
  obtain ⟨hf, hc⟩ := p0_rowsHold_faultfree hrows
  have hpc0 : ((M0.init p0).ctl 0).pc = 3 := by
    show ((M0.init p0).ctl 0).pc = 3
    show (Ctl.init (M0.code p0) 0).pc = 3
    simp only [Ctl.init, p0_code_entry]
  obtain ⟨s0, hstep0, hpc0', hinv0, -⟩ := const_step_exists hf hc p0Inv_init hpc0
  obtain ⟨s1, hstep1, hpc1, hinv1, -⟩ := send_step_exists hf hc hinv0 hpc0'
  obtain ⟨s2, hstep2, hs2eq, hinv2⟩ :=
    noise_step_exists hf hc hinv1 (cell := 0) (w := 1) (hot 0)
  have hpc2 : (s2.ctl 0).pc = 5 := by
    rw [hs2eq]
    exact hpc1
  obtain ⟨s3, hstep3, hpc3, hinv3, -⟩ := jump_step_exists hf hc hinv2 hpc2
  obtain ⟨s4, hstep4, hpc4, hinv4, -⟩ := const_step_exists hf hc hinv3 hpc3
  have hup1 : UnitPath (impl M0 p0 h) 0 (unitPred h 0) (M0.init p0)
      [some jumpLabel, some sendLabel] s1 1 :=
    UnitPath.cons hstep0 (Or.inl ⟨impl_actor_jump, impl_error_jump⟩)
      (UnitPath.cons hstep1 (Or.inl ⟨impl_actor_send, impl_error_send⟩) (.nil s1))
  have hcontribNoise : (if (impl M0 p0 h).visible (some (noiseLabel 0 1)) &&
      !((impl M0 p0 h).midCan s1 (some (noiseLabel 0 1)) 0) then 1 else 0) = 0 := by
    rw [impl_visible_noise, impl_mid_noise_pc1 hf hc hinv1 (Or.inl hpc1)]
    rfl
  have hup2 := UnitPath.append_step hup1 hstep2
    (show unitPred h 0 s1 (some (noiseLabel 0 1)) from
      Or.inr ⟨impl_actor_noise,
        Or.inr (Or.inr (Or.inr (impl_mid_noise_pc1 hf hc hinv1 (Or.inl hpc1))))⟩)
  have hup2 := hcontribNoise ▸ hup2
  have hcontribJump2 : (if (impl M0 p0 h).visible (some jumpLabel) &&
      !((impl M0 p0 h).midCan s2 (some jumpLabel) 0) then 1 else 0) = 0 := rfl
  have hup3 := UnitPath.append_step hup2 hstep3
    (show unitPred h 0 s2 (some jumpLabel) from
      Or.inl ⟨impl_actor_jump, impl_error_jump⟩)
  have hup3 := hcontribJump2 ▸ hup3
  have hcontribJump3 : (if (impl M0 p0 h).visible (some jumpLabel) &&
      !((impl M0 p0 h).midCan s3 (some jumpLabel) 0) then 1 else 0) = 0 := rfl
  have hup4 := UnitPath.append_step hup3 hstep4
    (show unitPred h 0 s3 (some jumpLabel) from
      Or.inl ⟨impl_actor_jump, impl_error_jump⟩)
  have hup4 := hcontribJump3 ▸ hup4
  exact ⟨h, s4, hrows, List.cons_ne_nil _ _, ⟨1, hup4, le_refl 1⟩,
    done_p0 hf hc hinv4 hpc4⟩

end Gabbro.Core.Goal
