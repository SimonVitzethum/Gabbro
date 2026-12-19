module

public import Core.Trusted.Proofs.K3.RefinesASteps
public import Core.Trusted.Proofs.Ideal.PathEnv

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The segmentation of a run at `p0` over A into the sending instruction as one unit: the send,
  the middle steps as environment steps of a split middle run, and the jump closing the unit
  (`seg_aux`), with the path helpers it builds on. Extracted from `RefinesAPos` for size.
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

/-- The sending instruction at `p0` as one unit, from program counter `1` after the send on: the
    middle steps (receive, write-back, noise, transient run) are environment steps standing between
    the send and the jump, so the unit is the send, those steps as the middle run of a split, and
    the jump closing it; a crash ends it as a suspended beginning (the send) followed by the middle
    steps and the crash, the end of the run likewise with the send alone suspended. The result is
    continued by the main induction hypothesis (`ihmain`) for shorter runs. -/
theorem seg_aux {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
    (ihmain : ∀ (ls' : List (Option (impl M0 p0 h).Label)) {s t : CSys}, ls'.length < N →
      P0Inv s → Path (impl M0 p0 h) (fun _ _ => True) s ls' t →
      ∃ t' obs, IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c t') [] s obs t' ∧
        (impl M0 p0 h).equiv t' t ∧ Hoist (impl M0 p0 h) obs (ls'.filter (impl M0 p0 h).shown) ∧
        P0Inv t') :
    ∀ (ls : List (Option (impl M0 p0 h).Label)) {s0 s1 s t : CSys}
      {acc : List (Option (impl M0 p0 h).Label)},
      UnitPath (impl M0 p0 h) 0 (unitPred h 0) s0 ([some sendLabel] : List (Option (impl M0 p0 h).Label)) s1 1 →
      Path (impl M0 p0 h) (fun _ _ => True) s1 acc s →
      (∀ l ∈ acc, (impl M0 p0 h).forces l = none ∧ (impl M0 p0 h).endsAll l = false ∧
        ∀ x, (impl M0 p0 h).actor x l = none) →
      P0Inv s0 → P0Inv s → (s.ctl 0).pc = 4 →
      acc.length + ls.length + 1 = N →
      Path (impl M0 p0 h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c t') [] s0 obs t' ∧
        (impl M0 p0 h).equiv t' t ∧
        Hoist (impl M0 p0 h) obs ((((some sendLabel :: acc) :
          List (Option (impl M0 p0 h).Label)) ++ ls).filter (impl M0 p0 h).shown) ∧
        P0Inv t' := by
  intro ls
  induction ls with
  | nil =>
      intro s0 s1 s t acc hup1 hpath1 hacc _ hu hpc1 _ hpath
      have hactorAcc : ∀ (x : CSys) (l : Option (impl M0 p0 h).Label) (u : CSys),
          (impl M0 p0 h).step x l u → l ∈ acc → (impl M0 p0 h).actor x l = none :=
        fun x l _ _ hl => (hacc l hl).2.2 x
      have hrelAcc : ∀ l ∈ acc, ∀ c,
          Releases (impl M0 p0 h) c ([l].filter (impl M0 p0 h).shown) = false := by
        intro l hl c
        simp only [Releases]
        apply List.any_eq_false.mpr
        intro x hx
        have hxl : x = l := List.mem_singleton.mp (List.mem_filter.mp hx).1
        obtain ⟨hfo, hea, -⟩ := hacc l hl
        subst hxl
        intro hcon
        rw [hfo, hea] at hcon
        cases hcon
      rcases Path.inv hpath with ⟨-, rfl⟩ | ⟨l', u', ms, hls, -, -, -⟩
      · have htail : IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c s)
            (0 :: List.filter (fun d => !Releases (impl M0 p0 h) d
              (([some sendLabel] : List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown)) [])
            s1 (acc.filter (impl M0 p0 h).shown ++ []) s :=
          path_env_irun_prepend hpath1 hactorAcc hrelAcc
            (IRun.nil (M := impl M0 p0 h) (E := fun c => ¬ Done (impl M0 p0 h) c s) s (by
              intro c hcmem
              have hc0 : c = 0 := by
                simp only [List.filter_nil, List.mem_cons, List.not_mem_nil, or_false] at hcmem
                exact hcmem
              subst hc0
              show ¬ Done (impl M0 p0 h) 0 s
              exact not_done_p0 hf hc hu hpc1))
        refine ⟨s, _, IRun.part ⟨1, hup1, le_refl 1⟩ (List.cons_ne_nil _ _) (by intro hc; cases hc)
          htail, impl_lawful.1 s, ?_, hu⟩
        have e : (([some sendLabel] : List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown) ++
              (acc.filter (impl M0 p0 h).shown ++ []) =
            (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++ []).filter
              (impl M0 p0 h).shown := by
          have stepA : ((([some sendLabel] : List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown) ++
                (acc.filter (impl M0 p0 h).shown)) =
              (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)).filter
                (impl M0 p0 h).shown) := (List.filter_append ..).symm
          rw [List.append_nil, List.append_nil, stepA]
        rw [e]
        exact Hoist.refl _
      · cases hls
  | cons l ls ih =>
      intro s0 s1 s t acc hup1 hpath1 hacc hu0 hu hpc1 hlenN hpath
      have hactorAcc : ∀ (x : CSys) (l : Option (impl M0 p0 h).Label) (u : CSys),
          (impl M0 p0 h).step x l u → l ∈ acc → (impl M0 p0 h).actor x l = none :=
        fun x l _ _ hl => (hacc l hl).2.2 x
      have hrelAcc : ∀ l ∈ acc, ∀ c,
          Releases (impl M0 p0 h) c ([l].filter (impl M0 p0 h).shown) = false := by
        intro l hl c
        simp only [Releases]
        apply List.any_eq_false.mpr
        intro x hx
        have hxl : x = l := List.mem_singleton.mp (List.mem_filter.mp hx).1
        obtain ⟨hfo, hea, -⟩ := hacc l hl
        subst hxl
        intro hcon
        rw [hfo, hea] at hcon
        cases hcon
      rcases Path.inv hpath with ⟨h1, -⟩ | ⟨l', u, ms, hls, hstep, -, hpathrest⟩
      · cases h1
      · injection hls with hl1 hls2
        subst hl1
        subst hls2
        obtain ⟨hu', hform, hsendPc, hjumpPc, -, hpcKeep, -⟩ :=
          implStep_p0_class hf hc hu hstep
        rcases hform with rfl | rfl | ⟨m, rfl⟩ | rfl | ⟨x, rfl⟩ |
          ⟨pc, n, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩
        · have h01 : (3 : Nat) = 4 := (hsendPc rfl).1.symm.trans hpc1
          cases h01
        · -- jump closes the unit, split at the middle steps
          have hpcu : (u.ctl 0).pc = 3 := (hjumpPc rfl).2
          have hcontrib : (if (impl M0 p0 h).visible (some jumpLabel) &&
              !((impl M0 p0 h).midCan s (some jumpLabel) 0) then 1 else 0) = 0 := rfl
          have hup2 : UnitPath (impl M0 p0 h) 0 (unitPred h 0) s
              ([some jumpLabel] : List (Option (impl M0 p0 h).Label)) u 0 :=
            hcontrib ▸ UnitPath.cons hstep
              (show unitPred h 0 s (some jumpLabel) from
                Or.inl ⟨impl_actor_jump, impl_error_jump⟩) (.nil u)
          have hlenlt : ls.length < N := by
            have e1 : ((some jumpLabel :: ls) : List (Option (impl M0 p0 h).Label)).length = ls.length + 1 :=
              @List.length_cons (Option (impl M0 p0 h).Label) (some jumpLabel) ls
            omega
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ihmain ls hlenlt hu' hpathrest
          have hom : IRun (impl M0 p0 h) (fun _ => True) [0] s1
              (acc.filter (impl M0 p0 h).shown) s := by
            have hpre := path_env_irun_prepend (E := fun _ => True) (susp := [0]) hpath1
              hactorAcc hrelAcc
              (IRun.nil (M := impl M0 p0 h) (E := fun _ => True) s (fun _ _ => trivial))
            simpa only [List.append_nil] using hpre
          have hrelom : Releases (impl M0 p0 h) 0 (acc.filter (impl M0 p0 h).shown) = false := by
            simp only [Releases]
            apply List.any_eq_false.mpr
            intro x hx
            obtain ⟨hfo, hea, -⟩ := hacc x (List.mem_filter.mp hx).1
            intro hcon
            rw [hfo, hea] at hcon
            cases hcon
          have htouch : ∀ l ∈ ([some sendLabel] : List (Option (impl M0 p0 h).Label)) ++
              ([some jumpLabel] : List (Option (impl M0 p0 h).Label)),
              (impl M0 p0 h).visible l = false →
              ∀ x ∈ acc.filter (impl M0 p0 h).shown, ∀ a,
                (impl M0 p0 h).touches l a = true →
                (impl M0 p0 h).touches x a = false := by
            intro l hl hvis x _ a ht
            rcases List.mem_append.mp hl with hmem | hmem
            · have hl2 : l = (some sendLabel : Option (impl M0 p0 h).Label) :=
                List.mem_singleton.mp hmem
              subst hl2
              rw [impl_visible_send] at hvis
              cases hvis
            · have hl2 : l = (some jumpLabel : Option (impl M0 p0 h).Label) :=
                List.mem_singleton.mp hmem
              subst hl2
              have htf : (impl M0 p0 h).touches
                  (some jumpLabel : Option (impl M0 p0 h).Label) a = false := rfl
              rw [htf] at ht
              cases ht
          refine ⟨t', _, IRun.split hup1 (List.cons_ne_nil _ _) (by intro hc; cases hc)
            hom hrelom htouch hup2 (List.cons_ne_nil _ _) (by omega)
            (done_p0 hf hc hu' hpcu) hrun', hequiv', ?_, hinv'⟩
          have eObs : ((([some sendLabel] : List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown) ++
                (acc.filter (impl M0 p0 h).shown) ++
                (([some jumpLabel] : List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown) ++ obs') =
              (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)).filter
                (impl M0 p0 h).shown) ++ obs' := by
            have stepA : ((([some sendLabel] : List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown) ++
                  (acc.filter (impl M0 p0 h).shown)) =
                (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)).filter
                  (impl M0 p0 h).shown) := (List.filter_append ..).symm
            have stepB : (([some jumpLabel] : List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown) = [] :=
              List.filter_cons_of_neg (fun hh => by
                have hcontra := impl_shown_jump.symm.trans hh; cases hcontra)
            rw [stepA, stepB]
            simp only [List.append_nil]
          have eR : ((((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++
                ((some jumpLabel :: ls) : List (Option (impl M0 p0 h).Label))).filter
                (impl M0 p0 h).shown) =
              (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)).filter
                (impl M0 p0 h).shown) ++ (ls.filter (impl M0 p0 h).shown) := by
            have stepA : ((((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++
                  ((some jumpLabel :: ls) : List (Option (impl M0 p0 h).Label))).filter
                  (impl M0 p0 h).shown) =
                (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)).filter
                  (impl M0 p0 h).shown) ++
                  (((some jumpLabel :: ls) : List (Option (impl M0 p0 h).Label)).filter
                    (impl M0 p0 h).shown) :=
              @List.filter_append _ (impl M0 p0 h).shown _
                ((some jumpLabel :: ls) : List (Option (impl M0 p0 h).Label))
            have stepB : (((some jumpLabel :: ls) : List (Option (impl M0 p0 h).Label)).filter
                  (impl M0 p0 h).shown) = (ls.filter (impl M0 p0 h).shown) :=
              List.filter_cons_of_neg (fun hh => by
                have hcontra := (impl_shown_jump (h := h)).symm.trans hh; cases hcontra)
            rw [stepA, stepB]
          convert hoist_append_left hhoist' using 2
          · exact eObs
          · exact eR
        · -- receive stands between send and jump
          have hpath1' : Path (impl M0 p0 h) (fun _ _ => True) s1
              (acc ++ ([some (CEv.env (.recv 0 m), false)] : List (Option (impl M0 p0 h).Label))) u :=
            Path.append_step hpath1 hstep trivial
          have hacc' : ∀ l ∈ acc ++ ([some (CEv.env (.recv 0 m), false)] : List (Option (impl M0 p0 h).Label)),
              (impl M0 p0 h).forces l = none ∧ (impl M0 p0 h).endsAll l = false ∧
                ∀ x, (impl M0 p0 h).actor x l = none := by
            intro l hl
            rw [List.mem_append] at hl
            rcases hl with h | h
            · exact hacc l h
            · have hl2 : l = some (CEv.env (.recv 0 m), false) := List.mem_singleton.mp h
              subst hl2
              exact ⟨rfl, rfl, fun x => impl_actor_recv⟩
          have hpcu : (u.ctl 0).pc = 4 := by
            have hk := hpcKeep (Or.inl ⟨m, rfl⟩)
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hpath1' hacc' hu0 hu' hpcu (by
              show ((acc ++ (([some (CEv.env (.recv 0 m), false)] : List (Option (impl M0 p0 h).Label)) :
                List (Option (impl M0 p0 h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : (([some (CEv.env (.recv 0 m), false)] : List (Option (impl M0 p0 h).Label)) :
                  List (Option (impl M0 p0 h).Label)).length = 1 := rfl
              have e3 : ((some (CEv.env (.recv 0 m), false) :: ls) :
                  List (Option (impl M0 p0 h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M0 p0 h).Label) (some (CEv.env (.recv 0 m), false)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some sendLabel ::
              (acc ++ (([some (CEv.env (.recv 0 m), false)] : List (Option (impl M0 p0 h).Label)) :
                List (Option (impl M0 p0 h).Label)))) :
              List (Option (impl M0 p0 h).Label)) ++ ls) =
              (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++
                ((some (CEv.env (.recv 0 m), false) :: ls) :
                  List (Option (impl M0 p0 h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- crash: suspended send, then the middle steps and the crash release
          have hlenlt : ls.length < N := by
            have e1 : ((some (CEv.env .crash, false) :: ls) :
                List (Option (impl M0 p0 h).Label)).length = ls.length + 1 :=
              @List.length_cons (Option (impl M0 p0 h).Label) (some (CEv.env .crash, false)) ls
            omega
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ihmain ls hlenlt hu' hpathrest
          have hcrashin : IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c t') [0] s1
              ((acc.filter (impl M0 p0 h).shown) ++
                ((([some (CEv.env .crash, false)] :
                  List (Option (impl M0 p0 h).Label))).filter (impl M0 p0 h).shown ++ obs')) t' :=
            path_env_irun_prepend hpath1 hactorAcc hrelAcc
              (IRun.cons (IStep.env hstep impl_actor_crash) (fun c hc => by cases hc) hrun')
          refine ⟨t', _, IRun.part ⟨1, hup1, le_refl 1⟩ (List.cons_ne_nil _ _)
            (by intro hc; cases hc) hcrashin, hequiv', ?_, hinv'⟩
          have eObs : ((([some sendLabel] : List (Option (impl M0 p0 h).Label)).filter
                (impl M0 p0 h).shown) ++
                ((acc.filter (impl M0 p0 h).shown) ++
                  ((([some (CEv.env .crash, false)] :
                    List (Option (impl M0 p0 h).Label))).filter (impl M0 p0 h).shown ++ obs'))) =
              (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)).filter
                (impl M0 p0 h).shown) ++
                ((([some (CEv.env .crash, false)] :
                  List (Option (impl M0 p0 h).Label))).filter (impl M0 p0 h).shown ++ obs') := by
            have stepA : ((([some sendLabel] : List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown) ++
                  (acc.filter (impl M0 p0 h).shown)) =
                (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)).filter
                  (impl M0 p0 h).shown) := (List.filter_append ..).symm
            simp only [← List.append_assoc]
            rw [stepA]
            simp only [List.append_assoc]
          have eR : ((((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++
                ((some (CEv.env .crash, false) :: ls) :
                  List (Option (impl M0 p0 h).Label))).filter (impl M0 p0 h).shown) =
              (((some sendLabel :: acc) :
                List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown) ++
                ((([some (CEv.env .crash, false)] : List (Option (impl M0 p0 h).Label))).filter (impl M0 p0 h).shown ++
                  (ls.filter (impl M0 p0 h).shown)) := by
            have stepA : ((((some sendLabel :: acc) :
                  List (Option (impl M0 p0 h).Label)) ++
                  ((some (CEv.env .crash, false) :: ls) :
                    List (Option (impl M0 p0 h).Label))).filter (impl M0 p0 h).shown) =
                (((some sendLabel :: acc) :
                  List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown) ++
                  (((some (CEv.env .crash, false) :: ls) :
                    List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown) :=
              @List.filter_append _ (impl M0 p0 h).shown _ _
            have stepB : (((some (CEv.env .crash, false) :: ls) :
                  List (Option (impl M0 p0 h).Label)).filter (impl M0 p0 h).shown) =
                some (CEv.env .crash, false) :: (ls.filter (impl M0 p0 h).shown) :=
              List.filter_cons_of_pos impl_shown_crash
            have stepC : ((([some (CEv.env .crash, false)] :
                  List (Option (impl M0 p0 h).Label))).filter (impl M0 p0 h).shown) =
                ([some (CEv.env .crash, false)] : List (Option (impl M0 p0 h).Label)) :=
              List.filter_cons_of_pos impl_shown_crash
            rw [stepA, stepB, stepC]
            rfl
          convert hoist_append_left (hoist_append_left hhoist') using 2
          · exact eObs
          · exact eR
        · -- write-back stands between send and jump
          have hpath1' : Path (impl M0 p0 h) (fun _ _ => True) s1
              (acc ++ ([some (CEv.env (.writeBack x), false)] : List (Option (impl M0 p0 h).Label))) u :=
            Path.append_step hpath1 hstep trivial
          have hacc' : ∀ l ∈ acc ++ ([some (CEv.env (.writeBack x), false)] : List (Option (impl M0 p0 h).Label)),
              (impl M0 p0 h).forces l = none ∧ (impl M0 p0 h).endsAll l = false ∧
                ∀ x, (impl M0 p0 h).actor x l = none := by
            intro l hl
            rw [List.mem_append] at hl
            rcases hl with h | h
            · exact hacc l h
            · have hl2 : l = some (CEv.env (.writeBack x), false) := List.mem_singleton.mp h
              subst hl2
              exact ⟨rfl, rfl, fun x => impl_actor_writeBack⟩
          have hpcu : (u.ctl 0).pc = 4 := by
            have hk := hpcKeep (Or.inr (Or.inl ⟨x, rfl⟩))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hpath1' hacc' hu0 hu' hpcu (by
              show ((acc ++ (([some (CEv.env (.writeBack x), false)] : List (Option (impl M0 p0 h).Label)) :
                List (Option (impl M0 p0 h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : (([some (CEv.env (.writeBack x), false)] : List (Option (impl M0 p0 h).Label)) :
                  List (Option (impl M0 p0 h).Label)).length = 1 := rfl
              have e3 : ((some (CEv.env (.writeBack x), false) :: ls) :
                  List (Option (impl M0 p0 h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M0 p0 h).Label) (some (CEv.env (.writeBack x), false)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some sendLabel ::
              (acc ++ (([some (CEv.env (.writeBack x), false)] : List (Option (impl M0 p0 h).Label)) :
                List (Option (impl M0 p0 h).Label)))) :
              List (Option (impl M0 p0 h).Label)) ++ ls) =
              (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++
                ((some (CEv.env (.writeBack x), false) :: ls) :
                  List (Option (impl M0 p0 h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- transient run stands between send and jump
          have hpath1' : Path (impl M0 p0 h) (fun _ _ => True) s1
              (acc ++ ([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M0 p0 h).Label))) u :=
            Path.append_step hpath1 hstep trivial
          have hacc' : ∀ l ∈ acc ++ ([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M0 p0 h).Label)),
              (impl M0 p0 h).forces l = none ∧ (impl M0 p0 h).endsAll l = false ∧
                ∀ x, (impl M0 p0 h).actor x l = none := by
            intro l hl
            rw [List.mem_append] at hl
            rcases hl with h | h
            · exact hacc l h
            · have hl2 : l = some (CEv.spec 0 pc n 0 0 sc ds, false) := List.mem_singleton.mp h
              subst hl2
              exact ⟨rfl, rfl, fun x => impl_actor_spec⟩
          have hpcu : (u.ctl 0).pc = 4 := by
            have hk := hpcKeep (Or.inr (Or.inr (Or.inl ⟨pc, n, sc, ds, rfl⟩)))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hpath1' hacc' hu0 hu' hpcu (by
              show ((acc ++ (([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M0 p0 h).Label)) :
                List (Option (impl M0 p0 h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : (([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M0 p0 h).Label)) :
                  List (Option (impl M0 p0 h).Label)).length = 1 := rfl
              have e3 : ((some (CEv.spec 0 pc n 0 0 sc ds, false) :: ls) :
                  List (Option (impl M0 p0 h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M0 p0 h).Label) (some (CEv.spec 0 pc n 0 0 sc ds, false)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some sendLabel ::
              (acc ++ (([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M0 p0 h).Label)) :
                List (Option (impl M0 p0 h).Label)))) :
              List (Option (impl M0 p0 h).Label)) ++ ls) =
              (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++
                ((some (CEv.spec 0 pc n 0 0 sc ds, false) :: ls) :
                  List (Option (impl M0 p0 h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- noise stands between send and jump
          have hpath1' : Path (impl M0 p0 h) (fun _ _ => True) s1
              (acc ++ ([some (noiseLabel cell w)] : List (Option (impl M0 p0 h).Label))) u :=
            Path.append_step hpath1 hstep trivial
          have hacc' : ∀ l ∈ acc ++ ([some (noiseLabel cell w)] : List (Option (impl M0 p0 h).Label)),
              (impl M0 p0 h).forces l = none ∧ (impl M0 p0 h).endsAll l = false ∧
                ∀ x, (impl M0 p0 h).actor x l = none := by
            intro l hl
            rw [List.mem_append] at hl
            rcases hl with h | h
            · exact hacc l h
            · have hl2 : l = some (noiseLabel cell w) := List.mem_singleton.mp h
              subst hl2
              exact ⟨rfl, rfl, fun x => impl_actor_noise⟩
          have hpcu : (u.ctl 0).pc = 4 := by
            have hk := hpcKeep (Or.inr (Or.inr (Or.inr ⟨cell, w, rfl⟩)))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hpath1' hacc' hu0 hu' hpcu (by
              show ((acc ++ (([some (noiseLabel cell w)] : List (Option (impl M0 p0 h).Label)) :
                List (Option (impl M0 p0 h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : (([some (noiseLabel cell w)] : List (Option (impl M0 p0 h).Label)) :
                  List (Option (impl M0 p0 h).Label)).length = 1 := rfl
              have e3 : ((some (noiseLabel cell w) :: ls) :
                  List (Option (impl M0 p0 h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M0 p0 h).Label) (some (noiseLabel cell w)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some sendLabel ::
              (acc ++ (([some (noiseLabel cell w)] : List (Option (impl M0 p0 h).Label)) :
                List (Option (impl M0 p0 h).Label)))) :
              List (Option (impl M0 p0 h).Label)) ++ ls) =
              (((some sendLabel :: acc) : List (Option (impl M0 p0 h).Label)) ++
                ((some (noiseLabel cell w) :: ls) :
                  List (Option (impl M0 p0 h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'


end Gabbro.Core.Goal
