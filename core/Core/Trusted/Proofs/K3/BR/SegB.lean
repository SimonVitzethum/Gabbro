module

public import Core.Trusted.Proofs.K3.BR.DoneB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The sending instruction at `p0` as one unit, from the send on: middle steps
  stand in the unit, a crash or the run end ends it suspended, and the jump's
  touch closes it. Continued by `refinesB_aux` in `BR/RefinesBPos.lean`.
-/

def SegResultB (h : Hw) (s0 s : List Ev) (lab : List (Option (MB0 h).Label)) (e : Ev)
    (ls : List (Option (MB0 h).Label)) (t : List Ev) : Prop :=
  ∃ t' obs, IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t') [] s0 obs t' ∧
    (MB0 h).equiv t' t ∧
    Hoist (MB0 h) obs
      ((lab ++ (((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) :: ls) :
          List (Option (MB0 h).Label))).filter (MB0 h).shown)
theorem unitPath_append_zero {M : IdealRun.Impl} {c : Nat}
    {P : M.State → Option M.Label → Prop} {s0 s t : M.State}
    {ls : List (Option M.Label)} {n : Nat} {l : Option M.Label}
    (h : UnitPath M c P s0 ls s n) (hstep : M.step s l t) (hp : P s l)
    (hc : (if M.visible l && !M.midCan s l c then 1 else 0) = 0) :
    UnitPath M c P s0 (ls ++ [l]) t n := by
  have h' := UnitPath.append_step h hstep hp
  rw [hc] at h'
  exact h'
/-- No answer-reading instruction of `p0` is reachable: only its send (citing none) and its jump. -/
theorem p0_not_reachReadsB : ∀ pc, ¬ ReachReadsB (M0.code p0) pc := by
  intro pc h
  induction h with
  | here hi hr =>
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := p0_code_instr_cases _ _ hi <;> exact Bool.noConfusion hr
  | step _ _ _ ih => exact ih
  | stepT _ _ ih => exact ih

/-- If no event of a list reads an answer of context `0`, the fold since the last crash is `false`. -/
theorem readsAnswerSinceCrash_eq_false_of_any {s : List Ev}
    (h : (s.any fun e => e.ctx == 0 && e.readsAnswer) = false) :
    readsAnswerSinceCrash s 0 = false := by
  have key : ∀ (t : List Ev) (st : Bool), st = false →
      (t.any fun e => e.ctx == 0 && e.readsAnswer) = false →
      t.foldl (fun st e => match e with | .crash => false | _ => st || (e.ctx == 0 && e.readsAnswer)) st = false := by
    intro t
    induction t with
    | nil =>
      intro st hst _
      exact hst
    | cons e t ih =>
      intro st hst hany
      rw [List.any_cons, Bool.or_eq_false_iff] at hany
      obtain ⟨he, ht⟩ := hany
      cases e with
      | crash => exact ih false rfl ht
      | _ => simp only [List.foldl_cons, hst, he, Bool.false_or]; exact ih false rfl ht
  unfold readsAnswerSinceCrash
  exact key s false rfl h


/-- The `midCan` test for a receipt at `p0` from an open instruction over a list none of whose
    events reads an answer of context `0`. -/
theorem midCan_recv_true_of_any {h : Hw} {s : List Ev} {m : Message} {v : Bool}
    (hopen : openInstr (fun _ => false) s 0 = true)
    (hnoans : (s.any fun e => e.ctx == 0 && e.readsAnswer) = false) :
    (MB0 h).midCan s (some (.recv 0 m, v)) 0 = true := by
  rw [midCan_label_recv]
  letI := Classical.propDecidable (ReachReadsB (M0.code p0) ((M0.code p0).entry 0))
  simp only [hopen, readsAnswerSinceCrash_eq_false_of_any hnoans,
    decide_eq_false (p0_not_reachReadsB _)]
  rfl

/-- A unit path with no labels stands at its start with count zero. -/
theorem unitPath_nil_inv {M : IdealRun.Impl} {c : Nat} {P : M.State → Option M.Label → Prop}
    {s0 s : M.State} {n : Nat} (h : UnitPath M c P s0 [] s n) : s = s0 ∧ n = 0 := by
  cases h
  exact ⟨rfl, rfl⟩

/-- One unit of `p0` from a counted prefix `lab`: a unit path of at most one counted step
    stands in one of the pre-send phases or mid-unit; middle steps stand in the unit, a crash
    ends it suspended and recurses at the main level, and the write's touch after the jump's
    touch closes it at phase `ps0`. Continued by `ihmain`. -/
theorem seg_auxB {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
    (ihmain : ∀ (ls' : List (Option (MB0 h).Label)) {s t : List Ev}, ls'.length < N →
      (phaseOf s = .p0 ∨ phaseOf s = .pc1 ∨ phaseOf s = .pc2 ∨ phaseOf s = .ps0) →
      (s.any fun e => e.ctx == 0 && e.readsAnswer) = false →
      Path (MB0 h) (fun _ _ => True) s ls' t →
      ∃ t' obs, IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t') [] s obs t' ∧
        (MB0 h).equiv t' t ∧ Hoist (MB0 h) obs (ls'.filter (MB0 h).shown)) :
    ∀ (ls : List (Option (MB0 h).Label)) {s0 s t : List Ev} {φ : BPhaseL}
      {lab : List (Option (MB0 h).Label)} {n : Nat},
      UnitPath (MB0 h) 0 (unitPredB (MB0 h) 0) s0 lab s n → n ≤ 1 →
      (n = 1 → openInstr (fun _ => false) s 0 = true) →
      (phaseOf s0 = .p0 ∨ phaseOf s0 = .pc1 ∨ phaseOf s0 = .pc2 ∨ phaseOf s0 = .ps0) →
      phaseOf s = φ → (n = 1 ∨ φ = .p0 ∨ φ = .pc1 ∨ φ = .pc2 ∨ φ = .ps0) →
      (openInstr (fun _ => false) s 0 = true ∨ lab = []) →
      (s.any fun e => e.ctx == 0 && e.readsAnswer) = false →
      lab.length + ls.length ≤ N → Path (MB0 h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t') [] s0 obs t' ∧
        (MB0 h).equiv t' t ∧ Hoist (MB0 h) obs ((lab ++ ls).filter (MB0 h).shown) := by
  intro ls
  induction ls with
  | nil =>
    intro s0 s t φ lab n hup hn hn1open hφ0 hφs hentry hopenInv hnoans hlen hpath
    rcases Path.inv hpath with ⟨-, rfl⟩ | ⟨l', u', ms, hls, -, -, -⟩
    · by_cases hlab : lab = []
      · subst hlab
        obtain ⟨rfl, rfl⟩ : s = s0 ∧ n = 0 := unitPath_nil_inv hup
        refine ⟨s, [], IRun.nil (M := MB0 h) (E := fun c => ¬ Done (MB0 h) c s) s
          (fun c hc => absurd hc List.not_mem_nil), implB_lawful.1 s, ?_⟩
        exact Hoist.refl _
      · by_cases hdone : Done (MB0 h) 0 s
        · have hunit : IsUnit (MB0 h) 0 s0 lab s :=
            ⟨hlab, ⟨n, hup, hn⟩, hdone⟩
          refine ⟨s, _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc)
            (IRun.nil (M := MB0 h) (E := fun c => ¬ Done (MB0 h) c s) s
              (fun c hc => absurd hc List.not_mem_nil)), implB_lawful.1 s, ?_⟩
          simp only [List.append_nil]
          exact Hoist.refl _
        · have htail : IRun (MB0 h) (fun c => ¬ Done (MB0 h) c s)
              (0 :: List.filter (fun d => !Releases (MB0 h) d
                (lab.filter (MB0 h).shown)) [])
              s [] s :=
            IRun.nil (M := MB0 h) (E := fun c => ¬ Done (MB0 h) c s) s
              (fun c hc => by
                simp only [List.filter_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
                rw [hc]
                exact hdone)
          refine ⟨s, _, IRun.part ⟨n, hup, hn⟩ hlab (by intro hc; cases hc) htail,
            implB_lawful.1 s, ?_⟩
          simp only [List.append_nil]
          exact Hoist.refl _
    · cases hls
  | cons l ls ih =>
    intro s0 s t φ lab n hup hn hn1open hφ0 hφs hentry hopenInv hnoans hlen hpath
    rcases Path.inv hpath with ⟨h1, -⟩ | ⟨l', u, ms, hls, hstep, -, hpathrest⟩
    · cases h1
    · injection hls with hl1 hls2
      subst hl1
      subst hls2
      obtain ⟨e, x, w, rfl, rfl, hx, hstart, hformU, hnot, hor⟩ := mb0_step_cases hf hc hstep
      have hφstep : ∀ {ev : Ev}, e.untimed = ev → phaseOf (s ++ [e]) = phaseStep φ ev :=
        fun hform => by rw [phaseOf_append_one, hφs, ← phaseStep_untimed, hform]
      have actor_none : ∀ {ev : Ev}, e.untimed = ev → ev.ofEnv (fun _ => false) = true →
          (MB0 h).actor s (some (e.untimed, e.shown (fun _ => false) none s)) = none := by
        intro ev hform hof
        have hh : (implB (M0.code p0) (EB0 h) (fun _ => false) none).actor s
            (some (e.untimed, e.shown (fun _ => false) none s)) = none := by
          rw [actor_label, ← ofEnv_untimed, hform, hof]
          rfl
        exact hh
      have actor_some : ∀ {ev : Ev}, e.untimed = ev → ev.ofEnv (fun _ => false) = false →
          ev.ctx = 0 →
          (MB0 h).actor s (some (e.untimed, e.shown (fun _ => false) none s)) = some 0 := by
        intro ev hform hof hctx
        have hh : (implB (M0.code p0) (EB0 h) (fun _ => false) none).actor s
            (some (e.untimed, e.shown (fun _ => false) none s)) = some 0 := by
          rw [actor_label, ← ofEnv_untimed, hform, hof]
          split <;> first | contradiction | rw [← ctx_untimed, hform, hctx]
        exact hh
      have hv_of_form : ∀ {ev : Ev} {b : Bool}, e.untimed = ev →
          ev.shown (fun _ => false) none s = b →
          e.shown (fun _ => false) none s = b := by
        intro ev b hform hb
        rw [← shown_untimed e s, hform]
        exact hb
      have hcr_of_form : ∀ {ev : Ev}, e.untimed = ev → ev ≠ .crash → e ≠ .crash := by
        intro ev hform hne hcr
        rw [hcr] at hform
        exact hne hform.symm
      have hnoans_snoc : (e.ctx == 0 && e.readsAnswer) = false →
          ((s ++ [e]).any fun x => x.ctx == 0 && x.readsAnswer) = false := by
        intro he
        rw [List.any_append, hnoans]
        simp only [List.any_cons, List.any_nil, he, Bool.or_false, Bool.false_or]
      have heq : (((lab ++ ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)] :
              List (Option (MB0 h).Label)))) ++ ls) =
            (lab ++ (((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) :: ls) :
              List (Option (MB0 h).Label))) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hlen' : (lab ++ [(some (e.untimed, e.shown (fun _ => false) none s) :
              Option (MB0 h).Label)]).length + ls.length ≤ N := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      have hopen_of_lab : lab ≠ [] → openInstr (fun _ => false) s 0 = true :=
        fun hlab => by
          rcases hopenInv with h | h
          · exact h
          · exact absurd h hlab
      have mid_case : ∀ {φ' : BPhaseL},
          (MB0 h).actor s ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) = none →
          (MB0 h).midCan s ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) 0 = true →
          openInstr (fun _ => false) s 0 = true →
          ((s ++ [e]).any fun x => x.ctx == 0 && x.readsAnswer) = false →
          phaseOf (s ++ [e]) = φ' →
          (n = 1 ∨ φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          e ≠ .crash → SegResultB h s0 s lab e ls t := by
        intro φ' hactor hmid hopen hnoans' hφ' hentry' hcr'
        have hup1 := unitPath_append_zero hup hstep
          (show unitPredB (MB0 h) 0 s
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) from
            Or.inr ⟨hactor, Or.inr (Or.inr (Or.inr hmid))⟩)
          (if_neg (fun hh => by
            have hh2 : ((MB0 h).visible ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) &&
                !(MB0 h).midCan s ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) 0) =
                true := hh
            rw [hmid] at hh2
            simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true] at hh2))
        obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
          ih hup1 hn (fun _ => openInstr_snoc_true hopen hcr') hφ0 hφ' hentry'
            (Or.inl (openInstr_snoc_true hopen hcr')) hnoans' hlen' hpathrest
        exact ⟨t', obs', hrun', hequiv', heq ▸ hhoist'⟩
      have append_ctx : ∀ {ev : Ev}, e.untimed = ev →
          (MB0 h).actor s ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) = some 0 →
          (MB0 h).error ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) = false →
          (MB0 h).visible ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) = false →
          UnitPath (MB0 h) 0 (unitPredB (MB0 h) 0) s0
            (lab ++ ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)] :
              List (Option (MB0 h).Label))) (s ++ [e]) n := by
        intro ev _ hactor herror hvis
        exact unitPath_append_zero hup hstep
          (show unitPredB (MB0 h) 0 s
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) from
            Or.inl ⟨hactor, herror⟩)
          (if_neg (fun hh => by
            have hh2 : ((MB0 h).visible ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) &&
                !(MB0 h).midCan s ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) 0) =
                true := hh
            rw [hvis] at hh2
            simp only [Bool.false_and, Bool.false_eq_true] at hh2))
      have tick_open : ∀ {d : Nat}, e.untimed = .tick 0 d false →
          openInstr (fun _ => false) (s ++ [e]) 0 = true := by
        intro d htick
        rw [openInstr_append]
        simp only [List.foldl_cons, List.foldl_nil]
        cases e <;> first
          | (rename_i c d0 rd
             simp only [Ev.untimed] at htick
             injection htick with hc hd hrd
             subst hc
             subst hrd
             rfl)
          | (simp only [Ev.untimed, reduceCtorEq] at htick)
      have tick_case : ∀ {φ' : BPhaseL}, (∃ d, e.untimed = .tick 0 d false) →
          phaseOf (s ++ [e]) = φ' →
          (n = 1 ∨ φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          SegResultB h s0 s lab e ls t := by
        intro φ' ⟨d, htick⟩ hφ' hentry'
        have hv : e.shown (fun _ => false) none s = false := hv_of_form htick (shown_tick_false s d)
        have hup1 := append_ctx htick (actor_some htick rfl rfl)
          (by rw [htick, hv]; exact error_label_tick d false)
          (by rw [htick, hv]; exact visible_label_tick d false)
        have hopen' : openInstr (fun _ => false) (s ++ [e]) 0 = true := tick_open htick
        obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
          ih hup1 hn (fun _ => hopen') hφ0 hφ' hentry' (Or.inl hopen')
            (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch htick)
                simp only [h1, Bool.and_false])) hlen' hpathrest
        exact ⟨t', obs', hrun', hequiv', heq ▸ hhoist'⟩
      have touch_case : ∀ {φ' : BPhaseL}, (∃ cell wv, e.untimed = .touch 0 cell wv) →
          phaseOf (s ++ [e]) = φ' →
          (n = 1 ∨ φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          openInstr (fun _ => false) s 0 = true → SegResultB h s0 s lab e ls t := by
        intro φ' ⟨cell, wv, htouch⟩ hφ' hentry' hopen
        have hv : e.shown (fun _ => false) none s = false := hv_of_form htouch (shown_touch s cell wv)
        have hup1 := append_ctx htouch (actor_some htouch rfl rfl)
          (by rw [htouch, hv]; exact error_label_touch cell wv false)
          (by rw [htouch, hv]; exact visible_label_touch cell wv false)
        have hcr' : e ≠ .crash := hcr_of_form htouch (by intro hcontra; cases hcontra)
        obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
          ih hup1 hn (fun _ => openInstr_snoc_true hopen hcr') hφ0 hφ' hentry'
            (Or.inl (openInstr_snoc_true hopen hcr'))
            (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch htouch)
                simp only [h1, Bool.and_false])) hlen' hpathrest
        exact ⟨t', obs', hrun', hequiv', heq ▸ hhoist'⟩
      have crash_case : e.untimed = .crash → phaseOf (s ++ [e]) = .p0 →
          SegResultB h s0 s lab e ls t := by
        intro hcrash hφu0
        have hv : e.shown (fun _ => false) none s = true := hv_of_form hcrash (shown_crash s)
        have hactor := actor_none hcrash rfl
        have hshown_crash : (MB0 h).shown
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) = true := by
          rw [hcrash, hv]
          exact shown_label_crash true
        have hends : (MB0 h).endsAll
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) = true := by
          rw [hcrash]
          rfl
        have hrel : Releases (MB0 h) 0
            (([((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) :
              Option (MB0 h).Label)]).filter (MB0 h).shown) =
            true := by
          rw [List.filter_cons_of_pos hshown_crash]
          simp only [Releases, List.any_cons, hends, Bool.or_true, Bool.true_or]
        have hlenlt : ls.length < N := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
          ihmain ls hlenlt (Or.inl hφu0)
            (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hcrash)
                simp only [h1, Bool.and_false])) hpathrest
        have hrun'' : IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t') ([0].filter (fun d =>
            !Releases (MB0 h) d (([(some (e.untimed, e.shown (fun _ => false) none s) :
              Option (MB0 h).Label)]).filter (MB0 h).shown))) (s ++ [e]) obs' t' := by
          rw [List.filter_cons_of_neg (fun hh => by
            rw [hrel] at hh
            simp only [Bool.not_true, Bool.false_eq_true] at hh)]
          exact hrun'
        by_cases hlab : lab = []
        · subst hlab
          obtain ⟨rfl, rfl⟩ : s = s0 ∧ n = 0 := unitPath_nil_inv hup
          refine ⟨t', _, IRun.cons (IStep.env hstep hactor) (fun c _ hc => by cases hc)
            hrun', hequiv', ?_⟩
          simp only [List.nil_append]
          have eR : (((some (e.untimed, e.shown (fun _ => false) none s) :
                Option (MB0 h).Label) :: ls).filter (MB0 h).shown) =
              ((([(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)] :
                List (Option (MB0 h).Label)).filter (MB0 h).shown) ++
                (ls.filter (MB0 h).shown)) := by
            rw [List.filter_cons_of_pos hshown_crash, List.filter_cons_of_pos hshown_crash]
            rfl
          exact eR ▸ hoist_append_left hhoist'
        · have hcrashstep : IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t') [0] s
              (([(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)]).filter (MB0 h).shown ++
                obs') t' :=
            IRun.cons (IStep.env hstep hactor) (fun c hk => by cases hk) hrun''
          refine ⟨t', _, IRun.part ⟨n, hup, hn⟩ hlab (by intro hc; cases hc) hcrashstep, hequiv', ?_⟩
          have eR : ((lab ++ (((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) :: ls) :
                List (Option (MB0 h).Label))).filter (MB0 h).shown) =
              ((lab.filter (MB0 h).shown) ++
                ((([(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)] :
                  List (Option (MB0 h).Label)).filter (MB0 h).shown) ++
                  (ls.filter (MB0 h).shown))) := by
            rw [List.filter_append, List.filter_cons_of_pos hshown_crash,
              List.filter_cons_of_pos hshown_crash]
            rfl
          exact eR ▸ hoist_append_left (hoist_append_left hhoist')
      have close_case : (∃ cell wv, e.untimed = .touch 0 cell wv) →
          phaseOf (s ++ [e]) = .ps0 → SegResultB h s0 s lab e ls t := by
        intro ⟨cell, wv, htouch⟩ hφu0
        have hv : e.shown (fun _ => false) none s = false := hv_of_form htouch (shown_touch s cell wv)
        have hup1 := append_ctx htouch (actor_some htouch rfl rfl)
          (by rw [htouch, hv]; exact error_label_touch cell wv false)
          (by rw [htouch, hv]; exact visible_label_touch cell wv false)
        have hunit : IsUnit (MB0 h) 0 s0
            (lab ++ ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)] :
              List (Option (MB0 h).Label))) (s ++ [e]) :=
          ⟨(by intro hcon; cases (List.append_eq_nil_iff.mp hcon).2), ⟨n, hup1, hn⟩, done_ps0_mb0 hf hc hφu0⟩
        have hlenlt : ls.length < N := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
          ihmain ls hlenlt (Or.inr (Or.inr (Or.inr hφu0)))
            (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch htouch)
                simp only [h1, Bool.and_false])) hpathrest
        refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc)
          hrun', hequiv', ?_⟩
        have hshown_touch : (MB0 h).shown
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) = false := by
          rw [htouch, hv]
          exact shown_label_touch cell wv
        have eL : (((lab ++ [(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)]).filter
              (MB0 h).shown) ++ obs') =
            ((lab.filter (MB0 h).shown) ++ obs') := by
          rw [List.filter_append, List.filter_cons_of_neg
            (p := (MB0 h).shown)
            (a := (some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label))
            (fun hh => by rw [hshown_touch] at hh; cases hh),
            List.filter_nil, List.append_nil]
        have eR : ((lab ++ (((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) :: ls) :
              List (Option (MB0 h).Label))).filter (MB0 h).shown) =
            ((lab.filter (MB0 h).shown) ++ (ls.filter (MB0 h).shown)) := by
          rw [List.filter_append, List.filter_cons_of_neg
            (p := (MB0 h).shown)
            (a := (some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label))
            (fun hh => by rw [hshown_touch] at hh; cases hh)]
        rw [eL]
        exact eR ▸ hoist_append_left hhoist'
      have env_case_seg : ∀ {ev : Ev} {φ' : BPhaseL},
          e.untimed = ev → ev.ofEnv (fun _ => false) = true →
          (e.ctx == 0 && e.readsAnswer) = false →
          phaseOf (s ++ [e]) = φ' →
          (φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          lab = [] → SegResultB h s0 s lab e ls t := by
        intro ev φ' hform hof hnoans_e hφ' hφ0' hlab
        subst hlab
        obtain ⟨rfl, rfl⟩ : s = s0 ∧ n = 0 := unitPath_nil_inv hup
        have hactor := actor_none hform hof
        have hentry' : (0 : Nat) = 1 ∨ φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0 := by
          rcases hφ0' with rfl | rfl | rfl | rfl <;> first
            | exact Or.inr (Or.inl rfl)
            | exact Or.inr (Or.inr (Or.inl rfl))
            | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        have hφ0'' : phaseOf (s ++ [e]) = .p0 ∨ phaseOf (s ++ [e]) = .pc1 ∨
            phaseOf (s ++ [e]) = .pc2 ∨ phaseOf (s ++ [e]) = .ps0 := by
          rw [hφ']
          exact hφ0'
        have hlen'' : ([] : List (Option (MB0 h).Label)).length + ls.length ≤ N := by
          simp only [List.length_nil, List.length_cons] at hlen ⊢
          omega
        obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
          ih (UnitPath.nil (s ++ [e])) (Nat.zero_le 1) (fun h => absurd h Nat.zero_ne_one)
            hφ0'' hφ' hentry' (Or.inr rfl)
            (hnoans_snoc hnoans_e)
            hlen'' hpathrest
        refine ⟨t', _, IRun.cons (IStep.env hstep hactor) (fun c _ hc => by cases hc)
          hrun', hequiv', ?_⟩
        simp only [List.nil_append]
        have eR : (((some (e.untimed, e.shown (fun _ => false) none s) :
              Option (MB0 h).Label) :: ls).filter (MB0 h).shown) =
            ((([(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)] :
              List (Option (MB0 h).Label)).filter (MB0 h).shown) ++
              (ls.filter (MB0 h).shown)) := by
          by_cases hsh : (MB0 h).shown
              ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) = true
          · rw [List.filter_cons_of_pos hsh, List.filter_cons_of_pos hsh]
            rfl
          · rw [List.filter_cons_of_neg (fun hh => (hsh hh).elim),
              List.filter_cons_of_neg (fun hh => (hsh hh).elim)]
            rfl
        exact eR ▸ hoist_append_left hhoist'
      have spec_case : ∀ {φ' : BPhaseL} {pc : Nat},
          (∃ nn cell wv sc ds, e.untimed = .spec 0 pc nn cell wv sc ds) →
          phaseOf (s ++ [e]) = φ' →
          (n = 1 ∨ φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          openInstr (fun _ => false) s 0 = true → SegResultB h s0 s lab e ls t := by
        intro φ' pc ⟨nn, cell, wv, sc, ds, hspec⟩ hφ' hentry' hopen
        have hv : e.shown (fun _ => false) none s = false :=
          hv_of_form hspec (shown_spec s pc nn cell wv sc ds)
        have hactor := actor_none hspec rfl
        have hprobe : (MB0 h).probe
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) = some 0 := by
          rw [hspec, hv]
          exact probe_label_spec pc nn cell wv sc ds false
        have hup1 := unitPath_append_zero hup hstep
          (show unitPredB (MB0 h) 0 s
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) from
            Or.inr ⟨hactor, Or.inr (Or.inl hprobe)⟩)
          (if_neg (fun hh => by
            have hh2 : ((MB0 h).visible
                ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) &&
                !(MB0 h).midCan s ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) 0) =
                true := hh
            rw [hspec, hv, visible_label_spec] at hh2
            simp only [Bool.false_and, Bool.false_eq_true] at hh2))
        have hcr' : e ≠ .crash := hcr_of_form hspec (by intro hcontra; cases hcontra)
        obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
          ih hup1 hn (fun _ => openInstr_snoc_true hopen hcr') hφ0 hφ' hentry'
            (Or.inl (openInstr_snoc_true hopen hcr'))
            (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hspec)
                simp only [h1, Bool.and_false])) hlen' hpathrest
        exact ⟨t', obs', hrun', hequiv', heq ▸ hhoist'⟩
      rcases hor with hnext | ⟨cell, wv, hnoise⟩ | ⟨lv, hwb⟩ | ⟨lv, hdrain⟩
      · have hnext0 : NextForm (phaseOf s) e.untimed := hnext
        rw [hφs] at hnext0
        cases φ with
        | p0 =>
          rcases hnext0 with ⟨d, htick⟩ | ⟨cell, wv, htouch⟩ | hsend | ⟨m, hrecv⟩ |
            ⟨nn, cell, wv, sc, ds, hspec⟩ | ⟨nn, cell, wv, sc, ds, hspec⟩ | hcrash
          · exact tick_case ⟨d, htick⟩
              (show phaseOf (s ++ [e]) = .pc2 by rw [hφstep htick]; exact phaseStep_tick_p0)
              (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact False.elim (hnot hφs _ (Or.inr ⟨cell, wv, rfl⟩) htouch)
          · exact False.elim (hnot hφs _ (Or.inl rfl) hsend)
          · by_cases hlab : lab = []
            · exact env_case_seg hrecv rfl (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hrecv)
                simp only [h1, Bool.and_false])
                (show phaseOf (s ++ [e]) = .p0 by rw [hφstep hrecv]; exact (phaseStep_stay .p0).1)
                (Or.inl rfl) hlab
            · have hopen := hopen_of_lab hlab
              exact mid_case (actor_none hrecv rfl)
                (by rw [hrecv]; exact midCan_recv_true_of_any hopen hnoans)
                hopen
                (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hrecv)
                simp only [h1, Bool.and_false]))
                (show phaseOf (s ++ [e]) = .p0 by rw [hφstep hrecv]; exact (phaseStep_stay .p0).1)
                hentry
                (hcr_of_form hrecv (by intro hcontra; cases hcontra))
          · by_cases hlab : lab = []
            · exact env_case_seg hspec rfl (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hspec)
                simp only [h1, Bool.and_false])
                (show phaseOf (s ++ [e]) = .p0 by rw [hφstep hspec]; exact (phaseStep_stay .p0).2.1)
                (Or.inl rfl) hlab
            · exact spec_case ⟨nn, cell, wv, sc, ds, hspec⟩
                (show phaseOf (s ++ [e]) = .p0 by rw [hφstep hspec]; exact (phaseStep_stay .p0).2.1)
                hentry (hopen_of_lab hlab)
          · by_cases hlab : lab = []
            · exact env_case_seg hspec rfl (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hspec)
                simp only [h1, Bool.and_false])
                (show phaseOf (s ++ [e]) = .p0 by rw [hφstep hspec]; exact (phaseStep_stay .p0).2.1)
                (Or.inl rfl) hlab
            · exact spec_case ⟨nn, cell, wv, sc, ds, hspec⟩
                (show phaseOf (s ++ [e]) = .p0 by rw [hφstep hspec]; exact (phaseStep_stay .p0).2.1)
                hentry (hopen_of_lab hlab)
          · exact crash_case hcrash
              (by rw [hφstep hcrash]; exact phaseStep_crash _)
        | pc1 =>
          rcases hnext0 with ⟨d, htick⟩ | ⟨m, hrecv⟩ | hcrash
          · exact tick_case ⟨d, htick⟩
              (show phaseOf (s ++ [e]) = .pc2 by rw [hφstep htick]; exact phaseStep_tick_pc1)
              (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · by_cases hlab : lab = []
            · exact env_case_seg hrecv rfl (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hrecv)
                simp only [h1, Bool.and_false])
                (show phaseOf (s ++ [e]) = .pc1 by rw [hφstep hrecv]; exact (phaseStep_stay .pc1).1)
                (Or.inr (Or.inl rfl)) hlab
            · have hopen := hopen_of_lab hlab
              exact mid_case (actor_none hrecv rfl)
                (by rw [hrecv]; exact midCan_recv_true_of_any hopen hnoans)
                hopen
                (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hrecv)
                simp only [h1, Bool.and_false]))
                (show phaseOf (s ++ [e]) = .pc1 by rw [hφstep hrecv]; exact (phaseStep_stay .pc1).1)
                hentry
                (hcr_of_form hrecv (by intro hcontra; cases hcontra))
          · exact crash_case hcrash
              (by rw [hφstep hcrash]; exact phaseStep_crash _)
        | pc2 =>
          rcases hnext0 with ⟨cell, wv, htouch⟩ | ⟨m, hrecv⟩ | hcrash
          · exact close_case ⟨cell, wv, htouch⟩
              (show phaseOf (s ++ [e]) = .ps0 by rw [hφstep htouch]; exact phaseStep_touch_pc2)
          · by_cases hlab : lab = []
            · exact env_case_seg hrecv rfl (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hrecv)
                simp only [h1, Bool.and_false])
                (show phaseOf (s ++ [e]) = .pc2 by rw [hφstep hrecv]; exact (phaseStep_stay .pc2).1)
                (Or.inr (Or.inr (Or.inl rfl))) hlab
            · have hopen := hopen_of_lab hlab
              exact mid_case (actor_none hrecv rfl)
                (by rw [hrecv]; exact midCan_recv_true_of_any hopen hnoans)
                hopen
                (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hrecv)
                simp only [h1, Bool.and_false]))
                (show phaseOf (s ++ [e]) = .pc2 by rw [hφstep hrecv]; exact (phaseStep_stay .pc2).1)
                hentry
                (hcr_of_form hrecv (by intro hcontra; cases hcontra))
          · exact crash_case hcrash
              (by rw [hφstep hcrash]; exact phaseStep_crash _)
        | ps0 =>
          rcases hnext0 with hsend | ⟨m, hrecv⟩ | ⟨nn, cell, wv, sc, ds, hspec⟩ | hcrash
          · by_cases hn1 : n = 1
            · have hlab : lab ≠ [] := by
                intro hlab0
                subst hlab0
                cases hup
                cases hn1
              have hlenlt : (l :: ls).length < N := by
                have hlablen : 1 ≤ lab.length := by
                  cases lab with
                  | nil => exact absurd rfl hlab
                  | cons a lab' => simp
                simp only [List.length_cons] at hlen ⊢
                omega
              have hunit : IsUnit (MB0 h) 0 s0 lab s :=
                ⟨hlab, ⟨n, hup, hn⟩, done_ps0_mb0 hf hc hφs⟩
              obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
                ihmain (l :: ls) hlenlt (Or.inr (Or.inr (Or.inr hφs))) hnoans hpath
              refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc)
                hrun', hequiv', ?_⟩
              rw [List.filter_append]
              exact hoist_append_left hhoist'
            · have hn0 : n = 0 := by omega
              have hv : e.shown (fun _ => false) none s = true := hv_of_form hsend (shown_send s)
              have hactorS := actor_some hsend rfl rfl
              have herr : (MB0 h).error
                  ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) = false := by
                rw [hsend, hv]
                exact error_label_send true
              have hup1 : UnitPath (MB0 h) 0 (unitPredB (MB0 h) 0) s0
                  (lab ++ ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)] :
                    List (Option (MB0 h).Label))) (s ++ [e]) 1 := by
                have h := UnitPath.append_step hup hstep (Or.inl ⟨hactorS, herr⟩)
                rw [hn0, show ((MB0 h).visible
                    ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) &&
                    !(MB0 h).midCan s
                    ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) 0) = true from by
                  rw [hsend, hv, visible_label_send, midCan_label_send]] at h
                exact h
              have hopen' : openInstr (fun _ => false) (s ++ [e]) 0 = true := by
                rw [openInstr_append]
                simp only [List.foldl_cons, List.foldl_nil]
                cases e <;> first
                  | (rename_i c m ch r a
                     simp only [Ev.untimed, Ev.send.injEq] at hsend
                     obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hsend
                     rfl)
                  | (simp only [Ev.untimed, reduceCtorEq] at hsend)
              obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
                ih hup1 (le_refl 1) (fun _ => hopen') hφ0
                  (show phaseOf (s ++ [e]) = .ps1 by rw [hφstep hsend]; exact phaseStep_send_ps0)
                  (Or.inl rfl) (Or.inl hopen')
                  (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hsend)
                simp only [h1, Bool.and_false])) hlen' hpathrest
              exact ⟨t', obs', hrun', hequiv', heq ▸ hhoist'⟩
          · by_cases hlab : lab = []
            · exact env_case_seg hrecv rfl (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hrecv)
                simp only [h1, Bool.and_false])
                (show phaseOf (s ++ [e]) = .ps0 by rw [hφstep hrecv]; exact (phaseStep_stay .ps0).1)
                (Or.inr (Or.inr (Or.inr rfl))) hlab
            · have hopen := hopen_of_lab hlab
              exact mid_case (actor_none hrecv rfl)
                (by rw [hrecv]; exact midCan_recv_true_of_any hopen hnoans)
                hopen
                (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hrecv)
                simp only [h1, Bool.and_false]))
                (show phaseOf (s ++ [e]) = .ps0 by rw [hφstep hrecv]; exact (phaseStep_stay .ps0).1)
                hentry
                (hcr_of_form hrecv (by intro hcontra; cases hcontra))
          · by_cases hlab : lab = []
            · exact env_case_seg hspec rfl (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hspec)
                simp only [h1, Bool.and_false])
                (show phaseOf (s ++ [e]) = .ps0 by rw [hφstep hspec]; exact (phaseStep_stay .ps0).2.1)
                (Or.inr (Or.inr (Or.inr rfl))) hlab
            · exact spec_case ⟨nn, cell, wv, sc, ds, hspec⟩
                (show phaseOf (s ++ [e]) = .ps0 by rw [hφstep hspec]; exact (phaseStep_stay .ps0).2.1)
                hentry (hopen_of_lab hlab)
          · exact crash_case hcrash
              (by rw [hφstep hcrash]; exact phaseStep_crash _)
        | ps1 =>
          rcases hnext0 with ⟨d, htick⟩ | ⟨m, hrecv⟩ | hcrash
          · exact tick_case ⟨d, htick⟩
              (show phaseOf (s ++ [e]) = .ps2 by rw [hφstep htick]; exact phaseStep_tick_ps1)
              (by rcases hentry with hn1 | h | h | h | h
                  · exact Or.inl hn1
                  · cases h
                  · cases h
                  · cases h
                  · cases h)
          · have hn1 : n = 1 := by
              rcases hentry with hn1 | h | h | h | h
              · exact hn1
              · cases h
              · cases h
              · cases h
              · cases h
            exact mid_case (actor_none hrecv rfl)
              (by rw [hrecv]; exact midCan_recv_true_of_any (hn1open hn1) hnoans)
              (hn1open hn1)
              (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hrecv)
                simp only [h1, Bool.and_false]))
              (show phaseOf (s ++ [e]) = .ps1 by rw [hφstep hrecv]; exact (phaseStep_stay .ps1).1)
              (Or.inl hn1)
              (hcr_of_form hrecv (by intro hcontra; cases hcontra))
          · exact crash_case hcrash
              (by rw [hφstep hcrash]; exact phaseStep_crash _)
        | ps2 =>
          rcases hnext0 with ⟨cell, wv, htouch⟩ | ⟨m, hrecv⟩ | hcrash
          · have hn1 : n = 1 := by
              rcases hentry with hn1 | h | h | h | h
              · exact hn1
              · cases h
              · cases h
              · cases h
              · cases h
            exact touch_case ⟨cell, wv, htouch⟩
              (show phaseOf (s ++ [e]) = .pj1 by rw [hφstep htouch]; exact phaseStep_touch_ps2)
              (Or.inl hn1) (hn1open hn1)
          · have hn1 : n = 1 := by
              rcases hentry with hn1 | h | h | h | h
              · exact hn1
              · cases h
              · cases h
              · cases h
              · cases h
            exact mid_case (actor_none hrecv rfl)
              (by rw [hrecv]; exact midCan_recv_true_of_any (hn1open hn1) hnoans)
              (hn1open hn1)
              (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hrecv)
                simp only [h1, Bool.and_false]))
              (show phaseOf (s ++ [e]) = .ps2 by rw [hφstep hrecv]; exact (phaseStep_stay .ps2).1)
              (Or.inl hn1)
              (hcr_of_form hrecv (by intro hcontra; cases hcontra))
          · exact crash_case hcrash
              (by rw [hφstep hcrash]; exact phaseStep_crash _)
        | pj1 =>
          rcases hnext0 with ⟨d, htick⟩ | ⟨m, hrecv⟩ |
            ⟨nn, cell, wv, sc, ds, hspec⟩ | hcrash
          · exact tick_case ⟨d, htick⟩
              (show phaseOf (s ++ [e]) = .pj2 by rw [hφstep htick]; exact phaseStep_tick_pj1)
              (by rcases hentry with hn1 | h | h | h | h
                  · exact Or.inl hn1
                  · cases h
                  · cases h
                  · cases h
                  · cases h)
          · have hn1 : n = 1 := by
              rcases hentry with hn1 | h | h | h | h
              · exact hn1
              · cases h
              · cases h
              · cases h
              · cases h
            exact mid_case (actor_none hrecv rfl)
              (by rw [hrecv]; exact midCan_recv_true_of_any (hn1open hn1) hnoans)
              (hn1open hn1)
              (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hrecv)
                simp only [h1, Bool.and_false]))
              (show phaseOf (s ++ [e]) = .pj1 by rw [hφstep hrecv]; exact (phaseStep_stay .pj1).1)
              (Or.inl hn1)
              (hcr_of_form hrecv (by intro hcontra; cases hcontra))
          · have hn1 : n = 1 := by
              rcases hentry with hn1 | h | h | h | h
              · exact hn1
              · cases h
              · cases h
              · cases h
              · cases h
            exact spec_case ⟨nn, cell, wv, sc, ds, hspec⟩
              (show phaseOf (s ++ [e]) = .pj1 by rw [hφstep hspec]; exact (phaseStep_stay .pj1).2.1)
              (Or.inl hn1) (hn1open hn1)
          · exact crash_case hcrash
              (by rw [hφstep hcrash]; exact phaseStep_crash _)
        | pj2 =>
          rcases hnext0 with ⟨cell, wv, htouch⟩ | ⟨m, hrecv⟩ | hcrash
          · have hn1 : n = 1 := by
              rcases hentry with hn1 | h | h | h | h
              · exact hn1
              · cases h
              · cases h
              · cases h
              · cases h
            exact touch_case ⟨cell, wv, htouch⟩
              (show phaseOf (s ++ [e]) = .p0 by rw [hφstep htouch]; exact phaseStep_touch_pj2)
              (Or.inr (Or.inl rfl)) (hn1open hn1)
          · have hn1 : n = 1 := by
              rcases hentry with hn1 | h | h | h | h
              · exact hn1
              · cases h
              · cases h
              · cases h
              · cases h
            exact mid_case (actor_none hrecv rfl)
              (by rw [hrecv]; exact midCan_recv_true_of_any (hn1open hn1) hnoans)
              (hn1open hn1)
              (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hrecv)
                simp only [h1, Bool.and_false]))
              (show phaseOf (s ++ [e]) = .pj2 by rw [hφstep hrecv]; exact (phaseStep_stay .pj2).1)
              (Or.inl hn1)
              (hcr_of_form hrecv (by intro hcontra; cases hcontra))
          · exact crash_case hcrash
              (by rw [hφstep hcrash]; exact phaseStep_crash _)
      · by_cases hlab : lab = []
        · exact env_case_seg hnoise rfl (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hnoise)
                simp only [h1, Bool.and_false])
            (show phaseOf (s ++ [e]) = φ by rw [hφstep hnoise]; exact (phaseStep_stay φ).2.2.1)
            (by subst hlab
                rcases hentry with hn1 | h | h | h | h
                · have hn0 : n = 0 := (unitPath_nil_inv hup).2
                  exact absurd hn1 (by rw [hn0]; exact Nat.zero_ne_one)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr h))) hlab
        · have hopen := hopen_of_lab hlab
          exact mid_case (actor_none hnoise rfl)
            (by rw [hnoise, midCan_label_noise]; exact hopen)
            hopen
            (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hnoise)
                simp only [h1, Bool.and_false]))
            (show phaseOf (s ++ [e]) = φ by rw [hφstep hnoise]; exact (phaseStep_stay φ).2.2.1)
            hentry
            (hcr_of_form hnoise (by intro hcontra; cases hcontra))
      · by_cases hlab : lab = []
        · exact env_case_seg hwb rfl (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hwb)
                simp only [h1, Bool.and_false])
            (show phaseOf (s ++ [e]) = φ by rw [hφstep hwb]; exact (phaseStep_stay φ).2.2.2)
            (by subst hlab
                rcases hentry with hn1 | h | h | h | h
                · have hn0 : n = 0 := (unitPath_nil_inv hup).2
                  exact absurd hn1 (by rw [hn0]; exact Nat.zero_ne_one)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr h))) hlab
        · have hopen := hopen_of_lab hlab
          exact mid_case (actor_none hwb rfl)
            (by rw [hwb, midCan_label_writeBack]; exact hopen)
            hopen
            (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hwb)
                simp only [h1, Bool.and_false]))
            (show phaseOf (s ++ [e]) = φ by rw [hφstep hwb]; exact (phaseStep_stay φ).2.2.2)
            hentry
            (hcr_of_form hwb (by intro hcontra; cases hcontra))
      · by_cases hlab : lab = []
        · exact env_case_seg hdrain rfl (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hdrain)
                simp only [h1, Bool.and_false])
            (show phaseOf (s ++ [e]) = φ by rw [hφstep hdrain]; cases φ <;> rfl)
            (by subst hlab
                rcases hentry with hn1 | h | h | h | h
                · have hn0 : n = 0 := (unitPath_nil_inv hup).2
                  exact absurd hn1 (by rw [hn0]; exact Nat.zero_ne_one)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr h))) hlab
        · have hopen := hopen_of_lab hlab
          exact mid_case (actor_none hdrain rfl)
            (by rw [hdrain, midCan_label_drainDev]; exact hopen)
            hopen
            (hnoans_snoc (by
                have h1 : e.readsAnswer = false := by
                  cases e <;> first
                    | rfl
                    | (exact nomatch hdrain)
                simp only [h1, Bool.and_false]))
            (show phaseOf (s ++ [e]) = φ by rw [hφstep hdrain]; cases φ <;> rfl)
            hentry
            (hcr_of_form hdrain (by intro hcontra; cases hcontra))

end Gabbro.Core.Goal
