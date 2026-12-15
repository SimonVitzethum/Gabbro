module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.RefinesASteps

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The A leg of `RefinesIdeal` for a family program, proved positively: a run groups into
  the sending instruction as one unit (the send, any middle steps -- receives the jump
  cannot read, write-backs, noise, transient runs, faults -- and the jump), single
  environment steps, and a suspended beginning when a crash or the end of the run
  intervenes. Middle steps are shown and count not. This is the `p0` segmentation
  (`RefinesAPos.lean`) with the model, head, send label and declared labels as parameters.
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

/-- The sending instruction at `p0` as one unit, from program counter `1` after the send on: the
    middle steps (receive, write-back, noise, transient run) stand in the unit, a crash ends it as
    a suspended beginning followed by the crash, the end of the run likewise, and the jump closes
    it. The result is continued by the main induction hypothesis (`ihmain`) for shorter runs. -/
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
    ∀ (ls : List (Option (impl M p h).Label)) {s0 s t : CSys}
      {acc : List (Option (impl M p h).Label)},
      UnitPath (impl M p h) 0 (f1UnitPred M p h 0) s0 (some (f1SendLabel lbl ch) :: acc) s 1 →
      f1AInv head qlab s0 → f1AInv head qlab s → (s.ctl 0).pc = head + 1 →
      acc.length + ls.length + 1 = N →
      Path (impl M p h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M p h) (fun c => ¬ Done (impl M p h) c t') [] s0 obs t' ∧
        (impl M p h).equiv t' t ∧
        Hoist (impl M p h) obs ((((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++ ls).filter (impl M p h).shown) ∧
        f1AInv head qlab t' := by
  intro ls
  induction ls with
  | nil =>
      intro s0 s t acc hup _ hu hpc1 _ hpath
      rcases Path.inv hpath with ⟨-, rfl⟩ | ⟨l', u', ms, hls, -, -, -⟩
      · have htail : IRun (impl M p h) (fun c => ¬ Done (impl M p h) c s)
            (0 :: List.filter (fun d => !Releases (impl M p h) d
              ((some (f1SendLabel lbl ch) :: acc).filter (impl M p h).shown)) [])
            s [] s :=
          IRun.nil (M := impl M p h) (E := fun c => ¬ Done (impl M p h) c s) s (by
            intro c hcmem
            have hc0 : c = 0 := List.mem_singleton.mp hcmem
            subst hc0
            show ¬ Done (impl M p h) 0 s
            exact f1_not_done hc hInstrF hInstr hentry hout hqlab hu hpc1)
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
        obtain ⟨hu', hform, hsendPc, hjumpPc, -, hpcKeep, -⟩ :=
          implStep_f1_class hc hInstrF hInstr hentry hout hqlab hu hstep
        rcases hform with rfl | rfl | ⟨m, rfl⟩ | rfl | ⟨x, rfl⟩ |
          ⟨pc, n, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨fl, fv, rfl⟩
        · exact absurd ((hsendPc rfl).1.symm.trans hpc1) (by omega)
        · -- jump closes the unit
          have hpcu : (u.ctl 0).pc = head := (hjumpPc rfl).2
          have hcontrib : (if (impl M p h).visible (some f1JumpLabel) &&
              !((impl M p h).midCan s (some f1JumpLabel) 0) then 1 else 0) = 0 := rfl
          have hup' := UnitPath.append_step hup hstep
            (show f1UnitPred M p h 0 s (some f1JumpLabel) from
              Or.inl ⟨impl_actor_jump, impl_error_jump⟩)
          have hup1 : UnitPath (impl M p h) 0 (f1UnitPred M p h 0) s0
              ((some (f1SendLabel lbl ch) :: acc) ++ [some f1JumpLabel]) u 1 := hcontrib ▸ hup'
          have hunit : IsUnit (impl M p h) 0 s0 ((some (f1SendLabel lbl ch) :: acc) ++ [some f1JumpLabel]) u :=
            ⟨(by intro hcon; cases hcon),
              ⟨1, hup1, le_refl 1⟩, f1_done hc hInstrF hInstr hentry hout hqlab hu' hpcu⟩
          have hlenlt : ls.length < N := by
            have e1 : ((some f1JumpLabel :: ls) : List (Option (impl M p h).Label)).length = ls.length + 1 :=
              @List.length_cons (Option (impl M p h).Label) (some f1JumpLabel) ls
            omega
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ihmain ls hlenlt hu' hpathrest
          refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
            hequiv', ?_, hinv'⟩
          have eL : (((some (f1SendLabel lbl ch) :: acc) ++ [some f1JumpLabel]).filter
                (impl M p h).shown) ++ obs' =
              ((some (f1SendLabel lbl ch) :: acc).filter (impl M p h).shown) ++ obs' := by
            have stepA : (((some (f1SendLabel lbl ch) :: acc) ++ [some f1JumpLabel]).filter
                  (impl M p h).shown) =
                ((some (f1SendLabel lbl ch) :: acc).filter (impl M p h).shown) ++
                  ([some f1JumpLabel].filter (impl M p h).shown) :=
              @List.filter_append _ (impl M p h).shown (some (f1SendLabel lbl ch) :: acc) [some f1JumpLabel]
            have stepB : ([some f1JumpLabel].filter (impl M p h).shown) = [] :=
              List.filter_cons_of_neg (fun hh => by have hcontra := (impl_shown_jump (h := h)).symm.trans hh; cases hcontra)
            rw [stepA, stepB, List.append_nil]
          have eR : ((((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++ ((some f1JumpLabel :: ls) : List (Option (impl M p h).Label))).filter
                (impl M p h).shown) =
              ((some (f1SendLabel lbl ch) :: acc).filter (impl M p h).shown) ++
                (ls.filter (impl M p h).shown) := by
            have stepA : ((((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++ ((some f1JumpLabel :: ls) : List (Option (impl M p h).Label))).filter
                  (impl M p h).shown) =
                ((some (f1SendLabel lbl ch) :: acc).filter (impl M p h).shown) ++
                  ((some f1JumpLabel :: ls).filter (impl M p h).shown) :=
              @List.filter_append _ (impl M p h).shown ((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ((some f1JumpLabel :: ls) : List (Option (impl M p h).Label))
            have stepB : ((some f1JumpLabel :: ls).filter (impl M p h).shown) =
                (ls.filter (impl M p h).shown) :=
              List.filter_cons_of_neg (fun hh => by have hcontra := (impl_shown_jump (h := h)).symm.trans hh; cases hcontra)
            rw [stepA, stepB]
          rw [eL]
          exact eR ▸ hoist_append_left hhoist'
        · -- receive stands in the unit
          have hmid0 : (impl M p h).midCan s (some (CEv.env (.recv 0 m), false)) 0 = true :=
            f1_impl_mid_recv_pc1 hc hInstrF hInstr hentry hout hqlab hu hpc1
          have hcontrib : (if (impl M p h).visible (some (CEv.env (.recv 0 m), false)) &&
              !((impl M p h).midCan s (some (CEv.env (.recv 0 m), false)) 0) then 1 else 0) = 0 := by
            rw [impl_visible_recv, hmid0]
            rfl
          have hup' := UnitPath.append_step hup hstep
            (show f1UnitPred M p h 0 s (some (CEv.env (.recv 0 m), false)) from
              Or.inr ⟨impl_actor_recv, Or.inr (Or.inr (Or.inr hmid0))⟩)
          have hup1 := hcontrib ▸ hup'
          have hpcu : (u.ctl 0).pc = head + 1 := by
            have hk := hpcKeep (Or.inl ⟨m, rfl⟩)
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hu0 hu' hpcu (by
              show ((acc ++ ([some (CEv.env (.recv 0 m), false)] : List (Option (impl M p h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : ([some (CEv.env (.recv 0 m), false)] : List (Option (impl M p h).Label)).length = 1 := rfl
              have e3 : ((some (CEv.env (.recv 0 m), false) :: ls) : List (Option (impl M p h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M p h).Label) (some (CEv.env (.recv 0 m), false)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some (f1SendLabel lbl ch) :: (acc ++ ([some (CEv.env (.recv 0 m), false)] : List (Option (impl M p h).Label)))) : List (Option (impl M p h).Label)) ++ ls) =
              (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++ ((some (CEv.env (.recv 0 m), false) :: ls) : List (Option (impl M p h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- crash: suspended beginning, then the crash releases
          have hlenlt : ls.length < N := by
            have e1 : ((some (CEv.env .crash, false) :: ls) : List (Option (impl M p h).Label)).length = ls.length + 1 :=
              @List.length_cons (Option (impl M p h).Label) (some (CEv.env .crash, false)) ls
            omega
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ihmain ls hlenlt hu' hpathrest
          have hcrashstep : IRun (impl M p h) (fun c => ¬ Done (impl M p h) c t')
              [0] s (([some (CEv.env .crash, false)]).filter (impl M p h).shown ++ obs') t' :=
            IRun.cons (IStep.env hstep impl_actor_crash) (fun c hc => by cases hc) hrun'
          refine ⟨t', _, IRun.part ⟨1, hup, le_refl 1⟩ (List.cons_ne_nil _ _)
            (by intro hc; cases hc) hcrashstep, hequiv', ?_, hinv'⟩
          have eR : ((((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label))++((some (CEv.env .crash, false) :: ls) : List (Option (impl M p h).Label))).filter
                (impl M p h).shown) =
              ((some (f1SendLabel lbl ch) :: acc).filter (impl M p h).shown) ++
                (([some (CEv.env .crash, false)]).filter (impl M p h).shown ++
                  (ls.filter (impl M p h).shown)) := by
            have stepA : ((((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++
                  ((some (CEv.env .crash, false) :: ls) : List (Option (impl M p h).Label))).filter (impl M p h).shown) =
                ((some (f1SendLabel lbl ch) :: acc).filter (impl M p h).shown) ++
                  (((some (CEv.env .crash, false) :: ls) : List (Option (impl M p h).Label)).filter (impl M p h).shown) :=
              @List.filter_append _ (impl M p h).shown ((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ((some (CEv.env .crash, false) :: ls) : List (Option (impl M p h).Label))
            have stepB : (((some (CEv.env .crash, false) :: ls) : List (Option (impl M p h).Label)).filter (impl M p h).shown) =
                some (CEv.env .crash, false) :: (ls.filter (impl M p h).shown) :=
              List.filter_cons_of_pos impl_shown_crash
            have stepC : (([some (CEv.env .crash, false)]).filter (impl M p h).shown) =
                [some (CEv.env .crash, false)] :=
              List.filter_cons_of_pos impl_shown_crash
            rw [stepA, stepB, stepC]
            rfl
          exact eR ▸ hoist_append_left (hoist_append_left hhoist')
        · -- write-back stands in the unit
          have hmid0 : (impl M p h).midCan s (some (CEv.env (.writeBack x), false)) 0 = true :=
            f1_impl_mid_writeBack_pc1 hc hInstrF hInstr hentry hout hqlab hu hpc1
          have hcontrib : (if (impl M p h).visible (some (CEv.env (.writeBack x), false)) &&
              !((impl M p h).midCan s (some (CEv.env (.writeBack x), false)) 0) then
              1 else 0) = 0 := by
            rw [impl_visible_writeBack, hmid0]
            rfl
          have hup' := UnitPath.append_step hup hstep
            (show f1UnitPred M p h 0 s (some (CEv.env (.writeBack x), false)) from
              Or.inr ⟨impl_actor_writeBack, Or.inr (Or.inr (Or.inr hmid0))⟩)
          have hup1 := hcontrib ▸ hup'
          have hpcu : (u.ctl 0).pc = head + 1 := by
            have hk := hpcKeep (Or.inr (Or.inl ⟨x, rfl⟩))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hu0 hu' hpcu (by
              show ((acc ++ ([some (CEv.env (.writeBack x), false)] : List (Option (impl M p h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : ([some (CEv.env (.writeBack x), false)] : List (Option (impl M p h).Label)).length = 1 := rfl
              have e3 : ((some (CEv.env (.writeBack x), false) :: ls) : List (Option (impl M p h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M p h).Label) (some (CEv.env (.writeBack x), false)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some (f1SendLabel lbl ch) :: (acc ++ ([some (CEv.env (.writeBack x), false)] : List (Option (impl M p h).Label)))) : List (Option (impl M p h).Label)) ++ ls) =
              (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++ ((some (CEv.env (.writeBack x), false) :: ls) : List (Option (impl M p h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- transient run stands in the unit as a probe
          have hcontrib : (if (impl M p h).visible
                (some (CEv.spec 0 pc n 0 0 sc ds, false)) &&
              !((impl M p h).midCan s (some (CEv.spec 0 pc n 0 0 sc ds, false)) 0) then
              1 else 0) = 0 := by
            rfl
          have hup' := UnitPath.append_step hup hstep
            (show f1UnitPred M p h 0 s (some (CEv.spec 0 pc n 0 0 sc ds, false)) from
              Or.inr ⟨impl_actor_spec, Or.inr (Or.inl impl_probe_spec)⟩)
          have hup1 := hcontrib ▸ hup'
          have hpcu : (u.ctl 0).pc = head + 1 := by
            have hk := hpcKeep (Or.inr (Or.inr (Or.inl ⟨pc, n, sc, ds, rfl⟩)))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hu0 hu' hpcu (by
              show ((acc ++ ([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M p h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : ([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M p h).Label)).length = 1 := rfl
              have e3 : ((some (CEv.spec 0 pc n 0 0 sc ds, false) :: ls) : List (Option (impl M p h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M p h).Label) (some (CEv.spec 0 pc n 0 0 sc ds, false)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some (f1SendLabel lbl ch) ::
              (acc ++ ([some (CEv.spec 0 pc n 0 0 sc ds, false)] : List (Option (impl M p h).Label)))) : List (Option (impl M p h).Label)) ++ ls) =
              (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++ ((some (CEv.spec 0 pc n 0 0 sc ds, false) :: ls) : List (Option (impl M p h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'
        · -- noise stands in the unit
          have hmid0 : (impl M p h).midCan s (some (f1NoiseLabel cell w)) 0 = true :=
            f1_impl_mid_noise_pc1 hc hInstrF hInstr hentry hout hqlab hu hpc1
          have hcontrib : (if (impl M p h).visible (some (f1NoiseLabel cell w)) &&
              !((impl M p h).midCan s (some (f1NoiseLabel cell w)) 0) then 1 else 0) = 0 := by
            rw [impl_visible_noise, hmid0]
            rfl
          have hup' := UnitPath.append_step hup hstep
            (show f1UnitPred M p h 0 s (some (f1NoiseLabel cell w)) from
              Or.inr ⟨impl_actor_noise, Or.inr (Or.inr (Or.inr hmid0))⟩)
          have hup1 := hcontrib ▸ hup'
          have hpcu : (u.ctl 0).pc = head + 1 := by
            have hk := hpcKeep (Or.inr (Or.inr (Or.inr (Or.inr ⟨cell, w, rfl⟩))))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hu0 hu' hpcu (by
              show ((acc ++ ([some (f1NoiseLabel cell w)] : List (Option (impl M p h).Label))).length + ls.length + 1 = N)
              rw [List.length_append]
              have e2 : ([some (f1NoiseLabel cell w)] : List (Option (impl M p h).Label)).length = 1 := rfl
              have e3 : ((some (f1NoiseLabel cell w) :: ls) : List (Option (impl M p h).Label)).length = ls.length + 1 :=
                @List.length_cons (Option (impl M p h).Label) (some (f1NoiseLabel cell w)) ls
              rw [e2]
              omega) hpathrest
          have heq : (((some (f1SendLabel lbl ch) :: (acc ++ ([some (f1NoiseLabel cell w)] : List (Option (impl M p h).Label)))) : List (Option (impl M p h).Label)) ++ ls) =
              (((some (f1SendLabel lbl ch) :: acc) : List (Option (impl M p h).Label)) ++ ((some (f1NoiseLabel cell w) :: ls) : List (Option (impl M p h).Label))) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
          exact heq ▸ hhoist'

        · -- fault stands in the unit as an error step
          have hcontrib : (if (impl M p h).visible
                (some (.env (.fault fl fv), false)) &&
              !((impl M p h).midCan s (some (.env (.fault fl fv), false)) 0) then
              1 else 0) = 0 := by
            rfl
          have hup' := UnitPath.append_step hup hstep
            (show f1UnitPred M p h 0 s (some (.env (.fault fl fv), false)) from
              Or.inr ⟨impl_actor_fault, Or.inl impl_error_fault⟩)
          have hup1 := hcontrib ▸ hup'
          have hpcu : (u.ctl 0).pc = head + 1 := by
            have hk := hpcKeep (Or.inr (Or.inr (Or.inr (Or.inl ⟨fl, fv, rfl⟩))))
            rw [hk]
            exact hpc1
          obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
            ih hup1 hu0 hu' hpcu (by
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

/-- Every run at `p0` from an invariant state groups into ideal units and environment steps. -/
theorem f1_refines_aux {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q) :
    ∀ (ls : List (Option (impl M p h).Label)) {s t : CSys}, f1AInv head qlab s →
      Path (impl M p h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M p h) (fun c => ¬ Done (impl M p h) c t') [] s obs t' ∧
        (impl M p h).equiv t' t ∧ Hoist (impl M p h) obs (ls.filter (impl M p h).shown) ∧
        f1AInv head qlab t' := by
  have key : ∀ (N : Nat) (ls : List (Option (impl M p h).Label)) {s t : CSys},
      ls.length = N → f1AInv head qlab s → Path (impl M p h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M p h) (fun c => ¬ Done (impl M p h) c t') [] s obs t' ∧
        (impl M p h).equiv t' t ∧ Hoist (impl M p h) obs (ls.filter (impl M p h).shown) ∧
        f1AInv head qlab t' := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
        intro ls s t hlen hu hpath
        rcases Path.inv hpath with ⟨rfl, rfl⟩ | ⟨l', u, ls', hls, hstep, -, hpathrest⟩
        · exact ⟨s, [], IRun.nil (M := impl M p h) (E := fun c => ¬ Done (impl M p h) c s) s (by intro c hc; exact absurd hc List.not_mem_nil), impl_lawful.1 s, Hoist.refl [],
            hu⟩
        · subst hls
          obtain ⟨hu', hform, hsendPc, hjumpPc, -, -, -⟩ :=
            implStep_f1_class hc hInstrF hInstr hentry hout hqlab hu hstep
          have hlen' : ls'.length < N := by
            have e1 : (l' :: ls').length = ls'.length + 1 :=
              @List.length_cons _ l' ls'
            omega
          have ihmain : ∀ (ls'' : List (Option (impl M p h).Label)) {s' t' : CSys},
              ls''.length < N → f1AInv head qlab s' →
              Path (impl M p h) (fun _ _ => True) s' ls'' t' →
              ∃ t'' obs, IRun (impl M p h) (fun c => ¬ Done (impl M p h) c t'') [] s' obs t'' ∧
                (impl M p h).equiv t'' t' ∧
                Hoist (impl M p h) obs (ls''.filter (impl M p h).shown) ∧ f1AInv head qlab t'' :=
            fun ls'' _ _ hlt hu'' hp'' => ihN ls''.length hlt ls'' rfl hu'' hp''
          rcases hform with rfl | rfl | ⟨m, rfl⟩ | rfl | ⟨x, rfl⟩ |
            ⟨pc, n, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨fl, fv, rfl⟩
          · -- send: the segmented unit
            have hup0 : UnitPath (impl M p h) 0 (f1UnitPred M p h 0) s [some (f1SendLabel lbl ch)] u 1 :=
              UnitPath.cons hstep (Or.inl ⟨impl_actor_send, impl_error_send⟩) (.nil u)
            exact f1_seg_aux hc hInstrF hInstr hentry hout hqlab ihmain ls' hup0 hu hu' (hsendPc rfl).2 (by
              have e1 : ((some (f1SendLabel lbl ch) :: ls') : List (Option (impl M p h).Label)).length = ls'.length + 1 :=
                @List.length_cons (Option (impl M p h).Label) (some (f1SendLabel lbl ch)) ls'
              simp only [List.length_nil]
              omega) hpathrest
          · -- jump alone is a unit
            have hunit : IsUnit (impl M p h) 0 s [some f1JumpLabel] u :=
              ⟨List.cons_ne_nil _ _, ⟨0, UnitPath.cons hstep
                (Or.inl ⟨impl_actor_jump, impl_error_jump⟩) (.nil u), Nat.zero_le 1⟩,
                f1_done hc hInstrF hInstr hentry hout hqlab hu' (hjumpPc rfl).2⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
              hequiv', ?_, hinv'⟩
            exact hhoist'
          · -- receive: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_recv)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- crash: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_crash)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- write-back: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_writeBack)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- transient run: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_spec)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- noise: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_noise)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- fault: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_fault)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
  intro ls s t hu hpath
  exact key ls.length ls rfl hu hpath

/-- The A leg of `RefinesIdeal` (LegsGoal:38, first conjunct) at a family program. -/
theorem f1_refinesIdealA {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    (hdomains : ∀ c, domainsOfText p c = 0) (hdurable : durableOfText p = none) :
    IdealRun.RefinesIdeal (impl M p h) (M.init p) := by
  refine ⟨impl_lawful, fun ls t hpath => ?_⟩
  obtain ⟨t', obs, hrun, hequiv, hhoist, -⟩ :=
    f1_refines_aux hc hInstrF hInstr hentry hout hqlab ls
      (f1AInv_init hentry hdomains hdurable) hpath
  exact ⟨t', obs, hrun, hequiv, hhoist⟩

end Gabbro.Core.Goal.M1.FamB
