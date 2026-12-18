module
public import Core.Trusted.Proofs.K3.BR.DoneB
public import Core.Trusted.Proofs.K3.BR.SegB
@[expose] public section
namespace Gabbro.Core.Goal
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun
/-!
  The B leg of `RefinesIdeal` for `M0` at `p0`, proved positively (assignment K3-PB): a run groups
  into the sending instruction as one unit (send, tick, touch, the silent jump's tick and touch,
  mid steps interspersed), environment steps, and suspended beginnings at a crash or the run end.
-/
theorem openInstr_snoc_send {s : List Ev} {m : Message} {ch : Nat} {r : Bool}
    {a : Option Nat} : openInstr (fun _ => false) (s ++ [.send 0 m ch r a]) 0 = true := by
  rw [openInstr_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rfl

/-- Continuing a run untimedly depends only on the untimed lists. -/
theorem startsWithUntimed_of_map_eq {x : Execution} {l l' : List Ev}
    (h : x.StartsWithUntimed l) (hm : l.map Ev.untimed = l'.map Ev.untimed) :
    x.StartsWithUntimed l' := by
  intro i hi
  have hlen : l.length = l'.length := by
    have hh := congrArg List.length hm
    simpa only [List.length_map] using hh
  have hi2 : i < l.length := by omega
  have h2 : (l[i]?.map Ev.untimed) = (l'[i]?.map Ev.untimed) := by
    have hh := congrArg (fun L => L[i]?) hm
    simpa only [List.getElem?_map] using hh
  rw [h i hi2, h2]

/-- A path over `implB` from a list can be replayed from an untimed-equal list, ending in an
    untimed-equal list. -/
theorem path_of_map_untimed {code : Code} {E : Execution → Prop} {outside : Ctx → Bool}
    {dur : Option (Nat × Nat)} {s s' : List Ev}
    (hss : s.map Ev.untimed = s'.map Ev.untimed) :
    ∀ {ls : List (Option (Ev × Bool))} {t : List Ev},
      Path (implB code E outside dur) (fun _ _ => True) s ls t →
      ∃ t', t'.map Ev.untimed = t.map Ev.untimed ∧
        Path (implB code E outside dur) (fun _ _ => True) s' ls t' := by
  intro ls
  induction ls generalizing s s' with
  | nil =>
    intro t hp
    rcases Path.inv hp with ⟨-, rfl⟩ | ⟨l', u, ms, hls, -, -, -⟩
    · have hss' : s.map Ev.untimed = s'.map Ev.untimed := by assumption
      exact ⟨s', hss'.symm,
        (Path.nil (M := implB code E outside dur) (P := fun _ _ => True) s')⟩
    · cases hls
  | cons l ls ih =>
    intro t hp
    rcases Path.inv hp with ⟨h1, -⟩ | ⟨l', u, ms, hls, hstep, hP, hprest⟩
    · cases h1
    · injection hls with hl1 hls2
      subst hl1
      subst hls2
      obtain ⟨e, x, hx, hstart, rfl, rfl⟩ := hstep
      have hm : (s ++ [e]).map Ev.untimed = (s' ++ [e]).map Ev.untimed := by
        simp only [List.map_append, List.map_cons, List.map_nil, hss]
      obtain ⟨t', ht', hp'⟩ := ih hm hprest
      refine ⟨t', ht', Path.cons ?_ True.intro hp'⟩
      exact ⟨e, x, hx, startsWithUntimed_of_map_eq hstart hm, rfl,
        by rw [shown_eq_of_map_untimed hss rfl]⟩

/-- Equivalence over `implB` depends only on the untimed second list. -/
theorem equiv_of_map_untimed {code : Code} {E : Execution → Prop} {outside : Ctx → Bool}
    {dur : Option (Nat × Nat)} {a b b' : List Ev}
    (h : (implB code E outside dur).equiv a b) (hm : b.map Ev.untimed = b'.map Ev.untimed) :
    (implB code E outside dur).equiv a b' := by
  obtain ⟨hperm, hctx, hcont1, hcont2⟩ := h
  have hlen : b.length = b'.length := by
    have hh := congrArg List.length hm
    simpa only [List.length_map] using hh
  have hfilter : ∀ {l l' : List Ev} (c : Ctx), l.map Ev.untimed = l'.map Ev.untimed →
      (l.filter fun e => e.ctx == c).map Ev.untimed = (l'.filter fun e => e.ctx == c).map Ev.untimed := by
    intro l l' c hl
    induction l generalizing l' with
    | nil =>
      cases l' with
      | nil => rfl
      | cons e' l' =>
        simp only [List.map_nil, List.map_cons] at hl
        cases hl
    | cons e l ih =>
      cases l' with
      | nil =>
        simp only [List.map_cons, List.map_nil] at hl
        cases hl
      | cons e' l' =>
        simp only [List.map_cons, List.cons.injEq] at hl
        obtain ⟨heu, hlmap⟩ := hl
        have hctxe : e.ctx = e'.ctx := by
          have hh := congrArg Ev.ctx heu
          simpa only [ctx_untimed] using hh
        simp only [List.filter_cons, hctxe]
        split
        · simp only [List.map_cons, heu, ih hlmap]
        · exact ih hlmap
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hm]
    exact hperm
  · intro c
    exact (hctx c).trans (hfilter c hm)
  · intro x hx hstart
    obtain ⟨y, hy, hystart, h1, h2⟩ := hcont1 x hx hstart
    refine ⟨y, hy, startsWithUntimed_of_map_eq hystart (by simp only [List.map_append, hm]), ?_, ?_⟩
    · intro k
      rw [← hlen]
      exact h1 k
    · intro k e₁ e₂ hx1 hx2
      rw [← hlen] at hx2 ⊢
      have hseen : e₂.shown outside dur (b' ++ (List.range k).filterMap
          (fun j => y.event (b.length + j))) =
          e₂.shown outside dur (b ++ (List.range k).filterMap
            (fun j => y.event (b.length + j))) :=
        shown_eq_of_map_untimed (by simp only [List.map_append, hm.symm]) rfl outside dur
      rw [hseen]
      exact h2 k e₁ e₂ hx1 hx2
  · intro x hx hstart
    obtain ⟨y, hy, hystart, h1, h2⟩ :=
      hcont2 x hx (startsWithUntimed_of_map_eq hstart hm.symm)
    refine ⟨y, hy, hystart, ?_, ?_⟩
    · intro k
      rw [← hlen]
      exact h1 k
    · intro k e₁ e₂ hx1 hx2
      rw [← hlen] at hx1 ⊢
      have hseen : e₁.shown outside dur (b' ++ (List.range k).filterMap
          (fun j => x.event (b.length + j))) =
          e₁.shown outside dur (b ++ (List.range k).filterMap
            (fun j => x.event (b.length + j))) :=
        shown_eq_of_map_untimed (by simp only [List.map_append, hm.symm]) rfl outside dur
      rw [hseen]
      exact h2 k e₁ e₂ hx1 hx2
/-- Every run at `p0` from a prefix at phase `p0` groups into ideal units and environment steps. -/
theorem refinesB_aux {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ (ls : List (Option (MB0 h).Label)) {s t : List Ev}, phaseOf s = .p0 →
      (s.any fun e => e.ctx == 0 && e.readsAnswer) = false →
      Path (MB0 h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t') [] s obs t' ∧
        (MB0 h).equiv t' t ∧ Hoist (MB0 h) obs (ls.filter (MB0 h).shown) := by
  have key : ∀ (N : Nat) (ls : List (Option (MB0 h).Label)) {s t : List Ev},
      ls.length = N → phaseOf s = .p0 → (s.any fun e => e.ctx == 0 && e.readsAnswer) = false →
      Path (MB0 h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t') [] s obs t' ∧
        (MB0 h).equiv t' t ∧ Hoist (MB0 h) obs (ls.filter (MB0 h).shown) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
      intro ls s t hlen hphase hnoans hpath
      rcases Path.inv hpath with ⟨rfl, rfl⟩ | ⟨l', u, ls', hls, hstep, -, hpathrest⟩
      · exact ⟨s, [], IRun.nil (M := MB0 h) (E := fun c => ¬ Done (MB0 h) c s) s
          (fun c hc => absurd hc List.not_mem_nil), implB_lawful.1 s, Hoist.refl []⟩
      · subst hls
        obtain ⟨e, x, w, rfl, rfl, hx, hstart, hformU, hor⟩ := mb0_step_cases hf hc hstep
        have hlen' : ls'.length < N := by
          rw [List.length_cons] at hlen
          omega
        have ihmain : ∀ (ls'' : List (Option (MB0 h).Label)) {s' t' : List Ev},
            ls''.length < N → phaseOf s' = .p0 →
            (s'.any fun e => e.ctx == 0 && e.readsAnswer) = false →
            Path (MB0 h) (fun _ _ => True) s' ls'' t' →
            ∃ t'' obs, IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t'') [] s' obs t'' ∧
              (MB0 h).equiv t'' t' ∧ Hoist (MB0 h) obs (ls''.filter (MB0 h).shown) :=
          fun ls'' _ _ hlt hu'' hna'' hp'' => ihN ls''.length hlt ls'' rfl hu'' hna'' hp''
        have actor_none : ∀ {ev : Ev}, e.untimed = ev → ev.ofEnv (fun _ => false) = true →
            (MB0 h).actor s (some (e.untimed, e.shown (fun _ => false) none s)) = none := by
          intro ev hform hof
          have hh : (implB (M0.code p0) (EB0 h) (fun _ => false) none).actor s
              (some (e.untimed, e.shown (fun _ => false) none s)) = none := by
            rw [actor_label, ← ofEnv_untimed, hform, hof]
            rfl
          exact hh
        have hnoans_snoc : (e.ctx == 0 && e.readsAnswer) = false →
            ((s ++ [e]).any fun x => x.ctx == 0 && x.readsAnswer) = false := by
          intro he
          rw [List.any_append, hnoans]
          simp only [List.any_cons, List.any_nil, he, Bool.or_false, Bool.false_or]
        have env_case : ∀ {ev : Ev}, e.untimed = ev →
            ev.ofEnv (fun _ => false) = true → phaseOf (s ++ [e]) = .p0 →
            ((s ++ [e]).any fun x => x.ctx == 0 && x.readsAnswer) = false →
            ∃ t' obs, IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t') [] s obs t' ∧
              (MB0 h).equiv t' t ∧
              Hoist (MB0 h) obs
                ((((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) :: ls')).filter
                  (MB0 h).shown) := by
          intro ev hform hof hφu hna
          have hactor := actor_none hform hof
          obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ := ihmain ls' hlen' hφu hna hpathrest
          refine ⟨t', _, IRun.cons (IStep.env hstep hactor) (fun c _ hc => by cases hc)
            hrun', hequiv', ?_⟩
          have stepA : (((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) :: ls').filter
              (MB0 h).shown) =
              ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)]).filter (MB0 h).shown ++
                (ls'.filter (MB0 h).shown) := by
            show ((([(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)] :
                List (Option (MB0 h).Label)) ++ ls').filter (MB0 h).shown) =
              ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)]).filter (MB0 h).shown ++
                (ls'.filter (MB0 h).shown)
            exact List.filter_append _ _
          exact stepA ▸ hoist_append_left hhoist'
        rcases hor with hnext | ⟨cell, wv, hnoise⟩ | ⟨lv, hwb⟩ | ⟨lv, hdrain⟩
        · rw [hphase] at hnext
          rcases hnext with hsend | ⟨m, hrecv⟩ | ⟨n, cell, wv, sc, ds, hspec⟩ | hcrash
          · have hv : e.shown (fun _ => false) none s = true := by
              rw [← shown_untimed e s, hsend]; exact shown_send s
            have hactorS : (MB0 h).actor s
                (some (e.untimed, e.shown (fun _ => false) none s)) = some 0 := by
              have hh : (implB (M0.code p0) (EB0 h) (fun _ => false) none).actor s
                  (some (e.untimed, e.shown (fun _ => false) none s)) = some 0 := by
                rw [actor_label, ← ofEnv_untimed, hsend]
                simp only [Ev.ofEnv, ↓reduceIte]
                rw [← ctx_untimed, hsend]
                rfl
              exact hh
            have hactorS' : (MB0 h).actor s
                (some (Ev.send 0 ⟨0, 0, 0⟩ 0 false none, true)) = some 0 := by
              rw [hsend, hv] at hactorS
              exact hactorS
            obtain ⟨evx, hevx, heu⟩ : ∃ evx, x.event s.length = some evx ∧
                e.untimed = evx.untimed := by
              have hlen_e : (s ++ [e])[s.length]?.map Ev.untimed = some e.untimed := by
                rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
                rfl
              have hh2 := hstart s.length (by
                simp only [List.length_append, List.length_singleton]; omega)
              rw [hlen_e] at hh2
              cases hevx : x.event s.length with
              | none =>
                rw [hevx] at hh2
                cases hh2
              | some evx =>
                refine ⟨evx, rfl, ?_⟩
                rw [hevx] at hh2
                exact (Option.some.inj hh2).symm
            have hevxsend : evx = Ev.send 0 ⟨0, 0, 0⟩ 0 false none := by
              have hform_evx : BEventForm evx :=
                b_class0 (hw := {h with isolated := fun _ => false, wall := w}) hf hc hx _ _ hevx
              rcases hform_evx with rfl | ⟨d, rd, rfl⟩ | ⟨cell, wv, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
                ⟨pc, nw, cell, wv, sc, ds, rfl, -⟩ | ⟨cell, wv, rfl⟩ | ⟨lv, rfl⟩ | ⟨lv, rfl⟩
              · rfl
              all_goals
                rw [heu] at hsend
                simp only [Ev.untimed, reduceCtorEq] at hsend
            subst hevxsend
            have hmap : (s ++ [e]).map Ev.untimed =
                (s ++ [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]).map Ev.untimed := by
              simp only [List.map_append, List.map_cons, List.map_nil, heu]
            obtain ⟨t'', ht'', hpathrest'⟩ := path_of_map_untimed hmap hpathrest
            have hstepS : (MB0 h).step s
                (some (Ev.send 0 ⟨0, 0, 0⟩ 0 false none, true))
                (s ++ [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]) :=
              ⟨Ev.send 0 ⟨0, 0, 0⟩ 0 false none, x, ⟨w, hx⟩,
                startsWithUntimed_of_map_eq hstart hmap, rfl, by rw [shown_send]; exact rfl⟩
            have hup0 : UnitPath (MB0 h) 0 (unitPredB (MB0 h) 0) s
                [some (Ev.send 0 ⟨0, 0, 0⟩ 0 false none, true)]
                (s ++ [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]) 1 :=
              UnitPath.cons hstepS (Or.inl ⟨hactorS', error_label_send true⟩) (.nil _)
            have hφu : phaseOf (s ++ [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]) = .ps1 := by
              rw [phaseOf_append_one, hphase, ← phaseStep_untimed]
              exact phaseStep_send_p0
            have hopen_u : openInstr (fun _ => false)
                (s ++ [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]) 0 = true :=
              openInstr_snoc_send
            have hnoans' : ((s ++ [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]).any
                fun x => x.ctx == 0 && x.readsAnswer) = false := by
              rw [List.any_append, hnoans]
              rfl
            have hlen'' : (([] : List (Option (MB0 h).Label)).length + ls'.length + 1 = N) := by
              simp only [List.length_nil, List.length_cons] at hlen ⊢
              omega
            obtain ⟨t', obs, hrun, hequiv, hhoist⟩ :=
              seg_auxB hf hc ihmain ls' hup0 hphase hφu
                (by intro hcontra; cases hcontra) hopen_u hnoans' hlen'' hpathrest'
            have hlabel : (some (e.untimed, e.shown (fun _ => false) none s) :
                Option (MB0 h).Label) =
                some (Ev.send 0 ⟨0, 0, 0⟩ 0 false none, true) := by rw [hsend, hv]; exact rfl
            rw [hlabel]
            exact ⟨t', obs, hrun, equiv_of_map_untimed hequiv ht'', hhoist⟩
          · exact env_case hrecv rfl
              (by rw [phaseOf_append_one, hphase, ← phaseStep_untimed, hrecv]; rfl)
              (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hrecv ⊢))
          · exact env_case hspec rfl
              (by rw [phaseOf_append_one, hphase, ← phaseStep_untimed, hspec]; rfl)
              (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hspec ⊢))
          · exact env_case hcrash rfl
              (by rw [phaseOf_append_one, hphase, ← phaseStep_untimed, hcrash]; exact phaseStep_crash _)
              (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hcrash ⊢))
        · exact env_case hnoise rfl
            (by rw [phaseOf_append_one, hphase, ← phaseStep_untimed, hnoise]; rfl)
            (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hnoise ⊢))
        · exact env_case hwb rfl
            (by rw [phaseOf_append_one, hphase, ← phaseStep_untimed, hwb]; rfl)
            (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hwb ⊢))
        · exact env_case hdrain rfl
            (by rw [phaseOf_append_one, hphase, ← phaseStep_untimed, hdrain]; rfl)
            (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hdrain ⊢))
  intro ls s t hphase hnoans hpath
  exact key ls.length ls rfl hphase hnoans hpath
/-- The B leg of `GabbroGoal` holds for `M0` at `p0`: every accepted program under rows-holding hardware refines. -/
theorem implB_refines_p0 : ∀ p h, M0.accepts p → M0.rowsHold p h →
    IdealRun.RefinesIdeal (implB (M0.code p) (fun x => ∃ w, M0.execsB p
      {h with isolated := fun _ => false, wall := w} x) (M0.decl p).outside (durableOfText p)) [] := by
  intro p h hacc hrows
  have hp0 : p = p0 := (m0_accepts_iff p).mp hacc
  subst hp0
  obtain ⟨hf, hc⟩ := p0_rowsHold_faultfree hrows
  have hout : (M0.decl p0).outside = fun _ => false := funext (fun c => p0_declAt.1 c)
  have hdur : durableOfText p0 = none := p0_selections.2.2.1
  rw [hout, hdur]
  refine ⟨implB_lawful, fun ls t hpath => ?_⟩
  obtain ⟨t', obs, hrun, hequiv, hhoist⟩ :=
    refinesB_aux hf hc ls (s := []) (t := t) rfl rfl hpath
  exact ⟨t', obs, hrun, hequiv, hhoist⟩
end Gabbro.Core.Goal
