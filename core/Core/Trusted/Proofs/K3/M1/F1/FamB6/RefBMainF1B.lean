module

public import Core.Trusted.Proofs.K3.M1.F1.FamB6.RefBSegF1B

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB6

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.IdealRun

/-!
  The B leg of `RefinesIdeal` at a family program, proved positively (assignment
  K3-W1e): a run groups into the sending instruction as one unit (send, tick, touch,
  the silent jump's tick and touch, mid steps interspersed, faults among them as
  invisible error steps), environment steps, and suspended beginnings at a crash or
  the run end. The `p0` original is `Proofs/K3/BR/RefinesBPos.lean`.
  -/

/-- Every run at a family program from a prefix at phase `p0` groups into ideal
    units and environment steps. -/
theorem f1_refinesB_aux {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false) :
    ∀ (ls : List (Option (f1MB M p h).Label)) {s t : List Ev}, phaseOf s = .p0 →
      (s.any fun e => e.ctx == 0 && e.readsAnswer) = false →
      Path (f1MB M p h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (f1MB M p h) (fun c => ¬ Done (f1MB M p h) c t') [] s obs t' ∧
        (f1MB M p h).equiv t' t ∧ Hoist (f1MB M p h) obs (ls.filter (f1MB M p h).shown) := by
  have key : ∀ (N : Nat) (ls : List (Option (f1MB M p h).Label)) {s t : List Ev},
      ls.length = N → phaseOf s = .p0 → (s.any fun e => e.ctx == 0 && e.readsAnswer) = false →
      Path (f1MB M p h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (f1MB M p h) (fun c => ¬ Done (f1MB M p h) c t') [] s obs t' ∧
        (f1MB M p h).equiv t' t ∧ Hoist (f1MB M p h) obs (ls.filter (f1MB M p h).shown) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
      intro ls s t hlen hphase hnoans hpath
      rcases Path.inv hpath with ⟨rfl, rfl⟩ | ⟨l', u, ls', hls, hstep, -, hpathrest⟩
      · exact ⟨s, [], IRun.nil (M := f1MB M p h) (E := fun c => ¬ Done (f1MB M p h) c s) s
          (fun c hc => absurd hc List.not_mem_nil), implB_lawful.1 s, Hoist.refl []⟩
      · subst hls
        obtain ⟨e, x, w, rfl, rfl, hx, hstart, hformU, hor⟩ :=
          f1_mb_step_cases hInstr hentry hout hlabel hcpu hstep
        have hlen' : ls'.length < N := by
          rw [List.length_cons] at hlen
          omega
        have ihmain : ∀ (ls'' : List (Option (f1MB M p h).Label)) {s' t' : List Ev},
            ls''.length < N → phaseOf s' = .p0 →
            (s'.any fun e => e.ctx == 0 && e.readsAnswer) = false →
            Path (f1MB M p h) (fun _ _ => True) s' ls'' t' →
            ∃ t'' obs, IRun (f1MB M p h) (fun c => ¬ Done (f1MB M p h) c t'') [] s' obs t'' ∧
              (f1MB M p h).equiv t'' t' ∧ Hoist (f1MB M p h) obs (ls''.filter (f1MB M p h).shown) :=
          fun ls'' _ _ hlt hu'' hna'' hp'' => ihN ls''.length hlt ls'' rfl hu'' hna'' hp''
        have actor_none : ∀ {ev : Ev}, e.untimed = ev → ev.ofEnv (fun _ => false) = true →
            (f1MB M p h).actor s (some (e.untimed, e.shown (fun _ => false) none s)) = none := by
          intro ev hform hof
          have hh : (implB (M.code p) (f1EB M p h) (fun _ => false) none).actor s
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
            ∃ t' obs, IRun (f1MB M p h) (fun c => ¬ Done (f1MB M p h) c t') [] s obs t' ∧
              (f1MB M p h).equiv t' t ∧
              Hoist (f1MB M p h) obs
                ((((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label) :: ls')).filter
                  (f1MB M p h).shown) := by
          intro ev hform hof hφu hna
          have hactor := actor_none hform hof
          obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ := ihmain ls' hlen' hφu hna hpathrest
          refine ⟨t', _, IRun.cons (IStep.env hstep hactor) (fun c _ hc => by cases hc)
            hrun', hequiv', ?_⟩
          have stepA : (((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label) :: ls').filter
              (f1MB M p h).shown) =
              ([(some (e.untimed, e.shown (fun _ => false) none s) :
                  Option (f1MB M p h).Label)]).filter (f1MB M p h).shown ++
                (ls'.filter (f1MB M p h).shown) := by
            show ((([(some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)] :
                List (Option (f1MB M p h).Label)) ++ ls').filter (f1MB M p h).shown) =
              ([(some (e.untimed, e.shown (fun _ => false) none s) :
                  Option (f1MB M p h).Label)]).filter (f1MB M p h).shown ++
                (ls'.filter (f1MB M p h).shown)
            exact List.filter_append _ _
          exact stepA ▸ hoist_append_left hhoist'
        rcases hor with hnext | ⟨l, v, hfault⟩ | ⟨cell, wv, hnoise⟩ | ⟨lv, hwb⟩ | ⟨ld, hdrain⟩
        · rw [hphase] at hnext
          rcases hnext with hsend | ⟨m, hrecv⟩ | ⟨n, cell, wv, sc, ds, hspec⟩ | hcrash
          · have hv : e.shown (fun _ => false) none s = true := by
              rw [← shown_untimed e s, hsend]; exact f1_shown_send s lbl ch
            have hactorS : (f1MB M p h).actor s
                (some (e.untimed, e.shown (fun _ => false) none s)) = some 0 := by
              have hh : (implB (M.code p) (f1EB M p h) (fun _ => false) none).actor s
                  (some (e.untimed, e.shown (fun _ => false) none s)) = some 0 := by
                rw [actor_label, ← ofEnv_untimed, hsend]
                simp only [Ev.ofEnv, ↓reduceIte]
                rw [← ctx_untimed, hsend]
                rfl
              exact hh
            have hactorS' : (f1MB M p h).actor s
                (some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true)) = some 0 := by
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
            have hevxsend : evx = Ev.send 0 ⟨0, lbl, 0⟩ ch false none := by
              have hform_evx : f1BEventForm head lbl ch qlab evx :=
                f1_b_class (h := {h with isolated := fun _ => false, wall := w}) hInstr hentry hout
                  hlabel hcpu hx _ _ hevx
              rcases hform_evx with rfl | ⟨d, rd, rfl⟩ | ⟨cell, wv, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
                ⟨pc, nw, cell, wv, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, wv, rfl⟩ | ⟨lv, rfl⟩ |
                ⟨lv, rfl⟩
              · rfl
              all_goals
                rw [heu] at hsend
                simp only [Ev.untimed, reduceCtorEq] at hsend
            subst hevxsend
            have hmap : (s ++ [e]).map Ev.untimed =
                (s ++ [Ev.send 0 ⟨0, lbl, 0⟩ ch false none]).map Ev.untimed := by
              simp only [List.map_append, List.map_cons, List.map_nil, heu]
            obtain ⟨t'', ht'', hpathrest'⟩ := path_of_map_untimed hmap hpathrest
            have hstepS : (f1MB M p h).step s
                (some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true))
                (s ++ [Ev.send 0 ⟨0, lbl, 0⟩ ch false none]) :=
              ⟨Ev.send 0 ⟨0, lbl, 0⟩ ch false none, x, ⟨w, hx⟩,
                startsWithUntimed_of_map_eq hstart hmap, rfl,
                by rw [f1_shown_send]; exact rfl⟩
            have hup0 : UnitPath (f1MB M p h) 0 (unitPredB (f1MB M p h) 0) s
                [some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true)]
                (s ++ [Ev.send 0 ⟨0, lbl, 0⟩ ch false none]) 1 :=
              UnitPath.cons hstepS (Or.inl ⟨hactorS', f1_error_label_send true⟩) (.nil _)
            have hφu : phaseOf (s ++ [Ev.send 0 ⟨0, lbl, 0⟩ ch false none]) = .ps1 := by
              rw [phaseOf_append_one, hphase, ← phaseStep_untimed]
              exact phaseStep_send_p0
            have hopen_u : openInstr (fun _ => false)
                (s ++ [Ev.send 0 ⟨0, lbl, 0⟩ ch false none]) 0 = true :=
              openInstr_snoc_send
            have hnoans' : ((s ++ [Ev.send 0 ⟨0, lbl, 0⟩ ch false none]).any
                fun x => x.ctx == 0 && x.readsAnswer) = false := by
              rw [List.any_append, hnoans]
              rfl
            have hlen'' : (([] : List (Option (f1MB M p h).Label)).length + ls'.length + 1 = N) := by
              simp only [List.length_nil, List.length_cons] at hlen ⊢
              omega
            obtain ⟨t', obs, hrun, hequiv, hhoist⟩ :=
              f1_seg_auxB hInstr hentry hout hlabel hcpu ihmain ls' hup0 hphase hφu
                (by intro hcontra; cases hcontra) hopen_u hnoans' hlen'' hpathrest'
            have hlabel : (some (e.untimed, e.shown (fun _ => false) none s) :
                Option (f1MB M p h).Label) =
                some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) := by
              rw [hsend, hv]; exact rfl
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
        · exact env_case hfault rfl
            (by rw [phaseOf_append_one, hphase, ← phaseStep_untimed, hfault]; rfl)
            (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hfault ⊢))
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

/-- The B leg of `RefinesIdeal` at a family program, in the exact form of the second
    conjunct of `LegsGoal:38-40`. -/
theorem f1_refinesIdealB {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) (hdurable : durableOfText p = none)
    {h : Hw} (hcpu : h.cpuFaults = false) :
    IdealRun.RefinesIdeal (implB (M.code p) (fun x => ∃ w, M.execsB p
      {h with isolated := fun _ => false, wall := w} x) (M.decl p).outside (durableOfText p)) [] := by
  have hout' : (M.decl p).outside = fun _ => false := funext hout
  rw [hout', hdurable]
  refine ⟨implB_lawful, fun ls t hpath => ?_⟩
  obtain ⟨t', obs, hrun, hequiv, hhoist⟩ :=
    f1_refinesB_aux hInstr hentry hout hlabel hcpu ls (s := []) (t := t) rfl rfl hpath
  exact ⟨t', obs, hrun, hequiv, hhoist⟩

end Gabbro.Core.Goal.M1.FamB6
