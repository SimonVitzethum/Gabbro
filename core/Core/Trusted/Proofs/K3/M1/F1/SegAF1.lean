module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.RefinesASteps
public import Core.Trusted.Proofs.Ideal.PathEnv

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The segmentation of a run at a family program over A into the sending instruction as one unit:
  the send, the middle steps as environment steps of a split middle run, and the jump closing the
  unit (`f1_seg_aux`). Extracted from `FamB/RefinesAPos` for size, as `SegA` was from `RefinesAPos`.
-/

/-- The predicate of the steps of a unit of context `c` in the ideal construction. -/
def f1UnitPred (M : CodeModel) (p : String) (h : Hw) (c : Nat) :
    CSys → Option (impl M p h).Label → Prop :=
  fun s l => (impl M p h).actor s l = some c ∧ (impl M p h).error l = false ∨
    (impl M p h).actor s l = none ∧ ((impl M p h).error l = true ∨
      (impl M p h).probe l = some c ∨ (impl M p h).peek l = true ∨
      (impl M p h).midCan s l c = true)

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

/-- The sending instruction at a family program as one unit, from program counter `1` after the
    send on: the middle steps (receive, write-back, noise, transient run, fault) are environment
    steps standing between the send and the jump, so the unit is the send, those steps as the
    middle run of a split, and the jump closing it; a crash ends it as a suspended beginning (the
    send) followed by the middle steps and the crash, the end of the run likewise with the send
    alone suspended. The result is continued by the main induction hypothesis (`ihmain`) for
    shorter runs. -/
theorem f1_seg_aux {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q) {N : Nat}
    (ihmain : ∀ (ls' : List (Option (impl M p h).Label)) {s t : CSys}, ls'.length < N →
      f1AInv head qlab s → Path (impl M p h) (fun _ _ => True) s ls' t →
      ∃ t' obs, IRun (impl M p h) (fun c => ¬ Done (impl M p h) c t') [] s obs t' ∧
        (impl M p h).equiv t' t ∧ Hoist (impl M p h) obs (ls'.filter (impl M p h).shown) ∧
        f1AInv head qlab t') :
    ∀ (ls : List (Option (impl M p h).Label)) {s0 s1 s t : CSys}
      {acc : List (Option (impl M p h).Label)},
      UnitPath (impl M p h) 0 (f1UnitPred M p h 0) s0 [some (f1SendLabel lbl ch)] s1 1 →
      Path (impl M p h) (fun _ _ => True) s1 acc s →
      (∀ l ∈ acc, (impl M p h).forces l = none ∧ (impl M p h).endsAll l = false ∧
        ∀ x, (impl M p h).actor x l = none) →
      f1AInv head qlab s0 → f1AInv head qlab s → (s.ctl 0).pc = head + 1 →
      acc.length + ls.length + 1 = N →
      Path (impl M p h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M p h) (fun c => ¬ Done (impl M p h) c t') [] s0 obs t' ∧
        (impl M p h).equiv t' t ∧
        Hoist (impl M p h) obs ((((some (f1SendLabel lbl ch) :: acc) :
          List (Option (impl M p h).Label)) ++ ls).filter (impl M p h).shown) ∧
        f1AInv head qlab t' := by
  intro ls
  induction ls with
  | nil =>
      intro s0 s1 s t acc hup1 hpath1 hacc _ hu hpc1 _ hpath
      have hactorAcc := (envAcc_actor_rel hacc).1
      have hrelAcc := (envAcc_actor_rel hacc).2
      rcases Path.inv hpath with ⟨-, rfl⟩ | ⟨l', u', ms, hls, -, -, -⟩
      · have htail : IRun (impl M p h) (fun c => ¬ Done (impl M p h) c s)
            (0 :: List.filter (fun d => !Releases (impl M p h) d
              (([some (f1SendLabel lbl ch)] : List (Option (impl M p h).Label)).filter (impl M p h).shown)) [])
            s1 (acc.filter (impl M p h).shown ++ []) s :=
          path_env_irun_prepend hpath1 hactorAcc hrelAcc
            (IRun.nil (M := impl M p h) (E := fun c => ¬ Done (impl M p h) c s) s (by
              intro c hcmem
              have hc0 : c = 0 := by
                simp only [List.filter_nil, List.mem_cons, List.not_mem_nil, or_false] at hcmem
                exact hcmem
              subst hc0
              show ¬ Done (impl M p h) 0 s
              exact f1_not_done hc hInstrF hInstr hentry hout hqlab hu hpc1))
        refine ⟨s, _, IRun.part ⟨1, hup1, le_refl 1⟩ (List.cons_ne_nil _ _) (by intro hc; cases hc)
          htail, impl_lawful.1 s, ?_, hu⟩
        have e : (([some (f1SendLabel lbl ch)] : List (Option (impl M p h).Label)).filter (impl M p h).shown) ++
              (acc.filter (impl M p h).shown ++ []) =
            (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++ []).filter
              (impl M p h).shown := by
          have stepA : ((([some (f1SendLabel lbl ch)] :
                  List (Option (impl M p h).Label)).filter (impl M p h).shown) ++
                (acc.filter (impl M p h).shown)) =
              (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)).filter
                (impl M p h).shown) := (List.filter_append ..).symm
          rw [List.append_nil, List.append_nil, stepA]
        rw [e]
        exact Hoist.refl _
      · cases hls
  | cons l ls ih =>
      intro s0 s1 s t acc hup1 hpath1 hacc hu0 hu hpc1 hlenN hpath
      have hactorAcc := (envAcc_actor_rel hacc).1
      have hrelAcc := (envAcc_actor_rel hacc).2
      rcases Path.inv hpath with ⟨h1, -⟩ | ⟨l', u, ms, hls, hstep, -, hpathrest⟩
      · cases h1
      · injection hls with hl1 hls2
        subst hl1
        subst hls2
        obtain ⟨hu', hform, hsendPc, hjumpPc, -, hpcKeep, -⟩ :=
          implStep_f1_class hc hInstrF hInstr hentry hout hqlab hu hstep
        have happend : ∀ {l : Option (impl M p h).Label} {u : CSys},
            (impl M p h).step s l u → (impl M p h).forces l = none →
            (impl M p h).endsAll l = false → (∀ x, (impl M p h).actor x l = none) →
            Path (impl M p h) (fun _ _ => True) s1 (acc ++ [l]) u ∧
            (∀ l' ∈ acc ++ [l], (impl M p h).forces l' = none ∧
              (impl M p h).endsAll l' = false ∧ ∀ x, (impl M p h).actor x l' = none) := by
          intro l u hstep1 hfo hea hactor1
          refine ⟨Path.append_step hpath1 hstep1 trivial, fun l' hl' => ?_⟩
          rw [List.mem_append] at hl'
          rcases hl' with hmem | hmem
          · exact hacc l' hmem
          · have hl2 : l' = l := List.mem_singleton.mp hmem
            subst hl2
            exact ⟨hfo, hea, hactor1⟩
        rcases hform with rfl | rfl | ⟨m, rfl⟩ | rfl | ⟨x, rfl⟩ |
          ⟨pc, n, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨fl, fv, rfl⟩
        · exact absurd ((hsendPc rfl).1.symm.trans hpc1) (by omega)
        · -- jump closes the unit, split at the middle steps
          have hpcu : (u.ctl 0).pc = head := (hjumpPc rfl).2
          have hcontrib : (if (impl M p h).visible (some f1JumpLabel) &&
              !((impl M p h).midCan s (some f1JumpLabel) 0) then 1 else 0) = 0 := rfl
          have hup2 : UnitPath (impl M p h) 0 (f1UnitPred M p h 0) s
              ([some f1JumpLabel] : List (Option (impl M p h).Label)) u 0 :=
            hcontrib ▸ UnitPath.cons hstep
              (show f1UnitPred M p h 0 s (some f1JumpLabel) from
                Or.inl ⟨impl_actor_jump, impl_error_jump⟩) (.nil u)
          have hlenlt : ls.length < N := by
            have e1 : ((some f1JumpLabel :: ls) : List (Option (impl M p h).Label)).length = ls.length + 1 :=
              @List.length_cons (Option (impl M p h).Label) (some f1JumpLabel) ls
            omega
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ihmain ls hlenlt hu' hpathrest
          have hom : IRun (impl M p h) (fun _ => True) [0] s1
              (acc.filter (impl M p h).shown) s := by
            have hpre := path_env_irun_prepend (E := fun _ => True) (susp := [0]) hpath1
              hactorAcc hrelAcc
              (IRun.nil (M := impl M p h) (E := fun _ => True) s (fun _ _ => trivial))
            simpa only [List.append_nil] using hpre
          have hrelom : Releases (impl M p h) 0 (acc.filter (impl M p h).shown) = false := by
            simp only [Releases]
            apply List.any_eq_false.mpr
            intro x hx
            obtain ⟨hfo, hea, -⟩ := hacc x (List.mem_filter.mp hx).1
            intro hcon
            rw [hfo, hea] at hcon
            cases hcon
          have htouch : ∀ l ∈ ([some (f1SendLabel lbl ch)] : List (Option (impl M p h).Label)) ++
              ([some f1JumpLabel] : List (Option (impl M p h).Label)),
              (impl M p h).visible l = false →
              ∀ x ∈ acc.filter (impl M p h).shown, ∀ a,
                (impl M p h).touches l a = true →
                (impl M p h).touches x a = false := by
            intro l hl hvis x _ a ht
            rcases List.mem_append.mp hl with hmem | hmem
            · have hl2 : l = (some (f1SendLabel lbl ch) : Option (impl M p h).Label) :=
                List.mem_singleton.mp hmem
              subst hl2
              rw [impl_visible_send] at hvis
              cases hvis
            · have hl2 : l = (some f1JumpLabel : Option (impl M p h).Label) :=
                List.mem_singleton.mp hmem
              subst hl2
              have htf : (impl M p h).touches
                  (some f1JumpLabel : Option (impl M p h).Label) a = false := rfl
              rw [htf] at ht
              cases ht
          refine ⟨t', _, IRun.split hup1 (List.cons_ne_nil _ _) (by intro hc; cases hc)
            hom hrelom htouch hup2 (List.cons_ne_nil _ _) (by omega)
            (f1_done hc hInstrF hInstr hentry hout hqlab hu' hpcu) hrun', hequiv', ?_, hinv'⟩
          have eObs : ((([some (f1SendLabel lbl ch)] : List (Option (impl M p h).Label)).filter (impl M p h).shown) ++
                (acc.filter (impl M p h).shown) ++
                (([some f1JumpLabel] : List (Option (impl M p h).Label)).filter (impl M p h).shown) ++ obs') =
              (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)).filter
                (impl M p h).shown) ++ obs' := by
            have stepA : ((([some (f1SendLabel lbl ch)] :
                  List (Option (impl M p h).Label)).filter (impl M p h).shown) ++
                  (acc.filter (impl M p h).shown)) =
                (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)).filter
                  (impl M p h).shown) := (List.filter_append ..).symm
            have stepB : (([some f1JumpLabel] : List (Option (impl M p h).Label)).filter (impl M p h).shown) = [] :=
              List.filter_cons_of_neg (fun hh => by
                have hcontra := impl_shown_jump.symm.trans hh; cases hcontra)
            rw [stepA, stepB]
            simp only [List.append_nil]
          have eR : ((((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++
                ((some f1JumpLabel :: ls) : List (Option (impl M p h).Label))).filter
                (impl M p h).shown) =
              (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)).filter
                (impl M p h).shown) ++ (ls.filter (impl M p h).shown) := by
            have stepA : ((((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++
                  ((some f1JumpLabel :: ls) : List (Option (impl M p h).Label))).filter
                  (impl M p h).shown) =
                (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)).filter
                  (impl M p h).shown) ++
                  (((some f1JumpLabel :: ls) : List (Option (impl M p h).Label)).filter
                    (impl M p h).shown) :=
              @List.filter_append _ (impl M p h).shown _
                ((some f1JumpLabel :: ls) : List (Option (impl M p h).Label))
            have stepB : (((some f1JumpLabel :: ls) : List (Option (impl M p h).Label)).filter
                  (impl M p h).shown) = (ls.filter (impl M p h).shown) :=
              List.filter_cons_of_neg (fun hh => by
                have hcontra := (impl_shown_jump (h := h)).symm.trans hh; cases hcontra)
            rw [stepA, stepB]
          convert hoist_append_left hhoist' using 2
          · exact eObs
          · exact eR
        · -- receive stands between send and jump
          obtain ⟨hpath1', hacc'⟩ := happend hstep rfl rfl (fun x => impl_actor_recv)
          have hpcu : (u.ctl 0).pc = head + 1 := by
            have hk := hpcKeep (Or.inl ⟨m, rfl⟩)
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hpath1' hacc' hu0 hu' hpcu (by
              show ((acc ++ (([some (CEv.env (.recv 0 m), false)] : List (Option (impl M p h).Label)) :
                List (Option (impl M p h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : (([some (CEv.env (.recv 0 m), false)] : List (Option (impl M p h).Label)) :
                  List (Option (impl M p h).Label)).length = 1 := rfl
              have e3 : ((some (CEv.env (.recv 0 m), false) :: ls) :
                  List (Option (impl M p h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M p h).Label) (some (CEv.env (.recv 0 m), false)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some (f1SendLabel lbl ch) ::
              (acc ++ (([some (CEv.env (.recv 0 m), false)] : List (Option (impl M p h).Label)) :
                List (Option (impl M p h).Label)))) :
              List (Option (impl M p h).Label)) ++ ls) =
              (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++
                ((some (CEv.env (.recv 0 m), false) :: ls) :
                  List (Option (impl M p h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- crash: suspended send, then the middle steps and the crash release
          have hlenlt : ls.length < N := by
            have e1 : ((some (CEv.env .crash, false) :: ls) :
                List (Option (impl M p h).Label)).length = ls.length + 1 :=
              @List.length_cons (Option (impl M p h).Label) (some (CEv.env .crash, false)) ls
            omega
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ihmain ls hlenlt hu' hpathrest
          have hcrashin : IRun (impl M p h) (fun c => ¬ Done (impl M p h) c t') [0] s1
              ((acc.filter (impl M p h).shown) ++
                ((([some (CEv.env .crash, false)] :
                  List (Option (impl M p h).Label))).filter (impl M p h).shown ++ obs')) t' :=
            path_env_irun_prepend hpath1 hactorAcc hrelAcc
              (IRun.cons (IStep.env hstep impl_actor_crash) (fun c hc => by cases hc) hrun')
          refine ⟨t', _, IRun.part ⟨1, hup1, le_refl 1⟩ (List.cons_ne_nil _ _)
            (by intro hc; cases hc) hcrashin, hequiv', ?_, hinv'⟩
          have eObs : ((([some (f1SendLabel lbl ch)] : List (Option (impl M p h).Label)).filter
                (impl M p h).shown) ++
                ((acc.filter (impl M p h).shown) ++
                  ((([some (CEv.env .crash, false)] :
                    List (Option (impl M p h).Label))).filter (impl M p h).shown ++ obs'))) =
              (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)).filter
                (impl M p h).shown) ++
                ((([some (CEv.env .crash, false)] :
                  List (Option (impl M p h).Label))).filter (impl M p h).shown ++ obs') := by
            have stepA : ((([some (f1SendLabel lbl ch)] :
                  List (Option (impl M p h).Label)).filter (impl M p h).shown) ++
                  (acc.filter (impl M p h).shown)) =
                (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)).filter
                  (impl M p h).shown) := (List.filter_append ..).symm
            simp only [← List.append_assoc]
            rw [stepA]
            simp only [List.append_assoc]
          have eR : ((((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++
                ((some (CEv.env .crash, false) :: ls) :
                  List (Option (impl M p h).Label))).filter (impl M p h).shown) =
              (((some (f1SendLabel lbl ch) :: acc) :
                List (Option (impl M p h).Label)).filter (impl M p h).shown) ++
                ((([some (CEv.env .crash, false)] : List (Option (impl M p h).Label))).filter (impl M p h).shown ++
                  (ls.filter (impl M p h).shown)) := by
            have stepA : ((((some (f1SendLabel lbl ch) :: acc) :
                  List (Option (impl M p h).Label)) ++
                  ((some (CEv.env .crash, false) :: ls) :
                    List (Option (impl M p h).Label))).filter (impl M p h).shown) =
                (((some (f1SendLabel lbl ch) :: acc) :
                  List (Option (impl M p h).Label)).filter (impl M p h).shown) ++
                  (((some (CEv.env .crash, false) :: ls) :
                    List (Option (impl M p h).Label)).filter (impl M p h).shown) :=
              @List.filter_append _ (impl M p h).shown _ _
            have stepB : (((some (CEv.env .crash, false) :: ls) :
                  List (Option (impl M p h).Label)).filter (impl M p h).shown) =
                some (CEv.env .crash, false) :: (ls.filter (impl M p h).shown) :=
              List.filter_cons_of_pos impl_shown_crash
            have stepC : ((([some (CEv.env .crash, false)] :
                  List (Option (impl M p h).Label))).filter (impl M p h).shown) =
                ([some (CEv.env .crash, false)] : List (Option (impl M p h).Label)) :=
              List.filter_cons_of_pos impl_shown_crash
            rw [stepA, stepB, stepC]
            rfl
          convert hoist_append_left (hoist_append_left hhoist') using 2
          · exact eObs
          · exact eR
        · -- write-back stands between send and jump
          obtain ⟨hpath1', hacc'⟩ := happend hstep rfl rfl (fun x => impl_actor_writeBack)
          have hpcu : (u.ctl 0).pc = head + 1 := by
            have hk := hpcKeep (Or.inr (Or.inl ⟨x, rfl⟩))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hpath1' hacc' hu0 hu' hpcu (by
              show ((acc ++ (([some (CEv.env (.writeBack x), false)] : List (Option (impl M p h).Label)) :
                List (Option (impl M p h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : (([some (CEv.env (.writeBack x), false)] : List (Option (impl M p h).Label)) :
                  List (Option (impl M p h).Label)).length = 1 := rfl
              have e3 : ((some (CEv.env (.writeBack x), false) :: ls) :
                  List (Option (impl M p h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M p h).Label) (some (CEv.env (.writeBack x), false)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some (f1SendLabel lbl ch) ::
              (acc ++ (([some (CEv.env (.writeBack x), false)] : List (Option (impl M p h).Label)) :
                List (Option (impl M p h).Label)))) :
              List (Option (impl M p h).Label)) ++ ls) =
              (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++
                ((some (CEv.env (.writeBack x), false) :: ls) :
                  List (Option (impl M p h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- transient run stands between send and jump
          obtain ⟨hpath1', hacc'⟩ := happend hstep rfl rfl (fun x => impl_actor_spec)
          have hpcu : (u.ctl 0).pc = head + 1 := by
            have hk := hpcKeep (Or.inr (Or.inr (Or.inl ⟨pc, n, sc, ds, rfl⟩)))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hpath1' hacc' hu0 hu' hpcu (by
              show ((acc ++ (([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M p h).Label)) :
                List (Option (impl M p h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : (([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M p h).Label)) :
                  List (Option (impl M p h).Label)).length = 1 := rfl
              have e3 : ((some (CEv.spec 0 pc n 0 0 sc ds, false) :: ls) :
                  List (Option (impl M p h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M p h).Label) (some (CEv.spec 0 pc n 0 0 sc ds, false)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some (f1SendLabel lbl ch) ::
              (acc ++ (([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M p h).Label)) :
                List (Option (impl M p h).Label)))) :
              List (Option (impl M p h).Label)) ++ ls) =
              (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++
                ((some (CEv.spec 0 pc n 0 0 sc ds, false) :: ls) :
                  List (Option (impl M p h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- noise stands between send and jump
          obtain ⟨hpath1', hacc'⟩ := happend hstep rfl rfl (fun x => impl_actor_noise)
          have hpcu : (u.ctl 0).pc = head + 1 := by
            have hk := hpcKeep (Or.inr (Or.inr (Or.inr (Or.inr ⟨cell, w, rfl⟩))))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hpath1' hacc' hu0 hu' hpcu (by
              show ((acc ++ (([some (noiseLabel cell w)] : List (Option (impl M p h).Label)) :
                List (Option (impl M p h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : (([some (noiseLabel cell w)] : List (Option (impl M p h).Label)) :
                  List (Option (impl M p h).Label)).length = 1 := rfl
              have e3 : ((some (noiseLabel cell w) :: ls) :
                  List (Option (impl M p h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M p h).Label) (some (noiseLabel cell w)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some (f1SendLabel lbl ch) ::
              (acc ++ (([some (noiseLabel cell w)] : List (Option (impl M p h).Label)) :
                List (Option (impl M p h).Label)))) :
              List (Option (impl M p h).Label)) ++ ls) =
              (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++
                ((some (noiseLabel cell w) :: ls) :
                  List (Option (impl M p h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- fault stands between send and jump
          obtain ⟨hpath1', hacc'⟩ := happend hstep rfl rfl (fun x => impl_actor_fault)
          have hpcu : (u.ctl 0).pc = head + 1 := by
            have hk := hpcKeep (Or.inr (Or.inr (Or.inr (Or.inl ⟨fl, fv, rfl⟩))))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hpath1' hacc' hu0 hu' hpcu (by
              show ((acc ++ ([some (.env (.fault fl fv), false)] :
                List (Option (impl M p h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : ([some (.env (.fault fl fv), false)] :
                  List (Option (impl M p h).Label)).length = 1 := rfl
              have e3 : ((some (.env (.fault fl fv), false) :: ls) :
                  List (Option (impl M p h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M p h).Label)
                  (some (.env (.fault fl fv), false)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some (f1SendLabel lbl ch) ::
              (acc ++ ([some (.env (.fault fl fv), false)] :
                List (Option (impl M p h).Label)))) :
              List (Option (impl M p h).Label)) ++ ls) =
              (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++
                ((some (.env (.fault fl fv), false) :: ls) :
                  List (Option (impl M p h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
end Gabbro.Core.Goal.M1.FamB
