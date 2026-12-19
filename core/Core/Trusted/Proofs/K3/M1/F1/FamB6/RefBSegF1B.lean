module

public import Core.Trusted.Proofs.K3.M1.F1.FamB6.RefBStepsF1B
public import Core.Trusted.Proofs.K3.BR.RefinesBPos
public import Core.Trusted.Proofs.K3.B.MidB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB6

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.IdealRun

/-!
  The sending instruction at a family program as one unit, from the send on
  (assignment K3-W1e): middle steps (its tick and touch, transient runs, answers,
  noise, write-backs and faults) stand in the unit, a crash or the run end ends it
  suspended, and the jump's touch closes it. A fault inside the unit is an error
  step with `visible = false`, allowed by the unit predicate without counting, so it
  forms no counted visible step. The `p0` original is `seg_auxB` in
  `Proofs/K3/BR/RefinesBPos.lean`.
  -/

/-- The result shape of the segment induction at a family program. -/
def f1SegResultB (lbl ch : Nat) (M : CodeModel) (p : String) (h : Hw) (s0 s : List Ev)
    (acc : List (Option (f1MB M p h).Label)) (e : Ev)
    (ls : List (Option (f1MB M p h).Label)) (t : List Ev) : Prop :=
  ∃ t' obs, IRun (f1MB M p h) (fun c => ¬ Done (f1MB M p h) c t') [] s0 obs t' ∧
    (f1MB M p h).equiv t' t ∧
    Hoist (f1MB M p h) obs
      ((((some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) :
        List (Option (f1MB M p h).Label)) ++
        (((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label) :: ls) :
          List (Option (f1MB M p h).Label))).filter (f1MB M p h).shown)

/-- No answer-reading instruction of a family program is reachable: only its send (citing none)
    and its jump. -/
theorem f1_not_reachReadsB {M : CodeModel} {p : String} {head lbl ch : Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head)) :
    ∀ pc, ¬ ReachReadsB (M.code p) pc := by
  intro pc h
  induction h with
  | here hi hr =>
    rcases hInstr _ _ hi with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact Bool.noConfusion hr
  | step _ _ _ ih => exact ih
  | stepT _ _ ih => exact ih

/-- The `midCan` test for a receipt at a family program from an open instruction over a list none
    of whose events reads an answer of context `0` and in which no receipt for context `0` stands. -/
theorem f1_midCan_recv_true_of_any {M : CodeModel} {p : String} {head lbl ch : Nat} {h : Hw}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    {s : List Ev} {m : Message} {v : Bool}
    (hopen : openInstr (fun _ => false) s 0 = true)
    (hnoans : (s.any fun e => e.ctx == 0 && e.readsAnswer) = false)
    (hnorecv : recvSinceCrash s 0 = false) :
    (f1MB M p h).midCan s (some (.recv 0 m, v)) 0 = true := by
  rw [f1_midCan_label_recv]
  letI := Classical.propDecidable (ReachReadsB (M.code p) ((M.code p).entry 0))
  simp only [hopen, readsAnswerSinceCrash_eq_false_of_any hnoans, hnorecv,
    decide_eq_false (f1_not_reachReadsB hInstr _)]
  rfl

/-- The sending instruction at a family program as one unit, from the send on. -/
theorem f1_seg_auxB {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false) {N : Nat}
    (ihmain : ∀ (ls' : List (Option (f1MB M p h).Label)) {s t : List Ev}, ls'.length < N →
      phaseOf s = .p0 → (s.any fun e => e.ctx == 0 && e.readsAnswer) = false →
      Path (f1MB M p h) (fun _ _ => True) s ls' t →
      ∃ t' obs, IRun (f1MB M p h) (fun c => ¬ Done (f1MB M p h) c t') [] s obs t' ∧
        (f1MB M p h).equiv t' t ∧ Hoist (f1MB M p h) obs (ls'.filter (f1MB M p h).shown)) :
    ∀ (ls : List (Option (f1MB M p h).Label)) {s0 s t : List Ev} {φ : BPhaseL}
      {acc : List (Option (f1MB M p h).Label)},
      UnitPath (f1MB M p h) 0 (unitPredB (f1MB M p h) 0) s0
        (some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) s 1 →
      phaseOf s0 = .p0 → phaseOf s = φ → φ ≠ .p0 → openInstr (fun _ => false) s 0 = true →
      (s.any fun e => e.ctx == 0 && e.readsAnswer) = false →
      acc.length + ls.length + 1 = N → Path (f1MB M p h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (f1MB M p h) (fun c => ¬ Done (f1MB M p h) c t') [] s0 obs t' ∧
        (f1MB M p h).equiv t' t ∧
        Hoist (f1MB M p h) obs
          ((((some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) :
            List (Option (f1MB M p h).Label)) ++ ls).filter (f1MB M p h).shown) := by
  intro ls
  induction ls with
  | nil =>
    intro s0 s t φ acc hup _ _ _ _ _ _ hpath
    rcases Path.inv hpath with ⟨-, rfl⟩ | ⟨l', u', ms, hls, -, -, -⟩
    · by_cases hdone : Done (f1MB M p h) 0 s
      · have hunit : IsUnit (f1MB M p h) 0 s0
            (some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) s :=
          ⟨List.cons_ne_nil _ _, ⟨1, hup, le_refl 1⟩, hdone⟩
        refine ⟨s, _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc)
          (IRun.nil (M := f1MB M p h) (E := fun c => ¬ Done (f1MB M p h) c s) s
            (fun c hc => absurd hc List.not_mem_nil)), implB_lawful.1 s, ?_⟩
        rw [List.append_nil, List.append_nil]; exact Hoist.refl _
      · have htail : IRun (f1MB M p h) (fun c => ¬ Done (f1MB M p h) c s)
            (0 :: List.filter (fun d => !Releases (f1MB M p h) d
              (((some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) :
                List (Option (f1MB M p h).Label)).filter (f1MB M p h).shown)) [])
            s [] s :=
          IRun.nil (M := f1MB M p h) (E := fun c => ¬ Done (f1MB M p h) c s) s
            (fun c hc => by rw [List.mem_singleton.mp hc]; exact hdone)
        refine ⟨s, _, IRun.part ⟨1, hup, le_refl 1⟩ (List.cons_ne_nil _ _)
          (by intro hc; cases hc) htail, implB_lawful.1 s, ?_⟩
        rw [List.append_nil, List.append_nil]; exact Hoist.refl _
    · cases hls
  | cons l ls ih =>
    intro s0 s t φ acc hup hφ0 hφs hφne hopen hnoans hlen hpath
    rcases Path.inv hpath with ⟨h1, -⟩ | ⟨l', u, ms, hls, hstep, -, hpathrest⟩
    · cases h1
    · injection hls with hl1 hls2
      subst hl1
      subst hls2
      obtain ⟨e, x, w, rfl, rfl, hx, hstart, hformU, hor⟩ :=
        f1_mb_step_cases hInstr hentry hout hlabel hcpu hstep
      have hlenlt : ls.length < N := by
        rw [List.length_cons] at hlen
        omega
      have hφstep : ∀ {ev : Ev}, e.untimed = ev → phaseOf (s ++ [e]) = phaseStep φ ev :=
        fun hform => by rw [phaseOf_append_one, hφs, ← phaseStep_untimed, hform]
      have actor_none : ∀ {ev : Ev}, e.untimed = ev → ev.ofEnv (fun _ => false) = true →
          (f1MB M p h).actor s (some (e.untimed, e.shown (fun _ => false) none s)) = none := by
        intro ev hform hof
        have hh : (implB (M.code p) (f1EB M p h) (fun _ => false) none).actor s
            (some (e.untimed, e.shown (fun _ => false) none s)) = none := by
          rw [actor_label, ← ofEnv_untimed, hform, hof]
          rfl
        exact hh
      have actor_some : ∀ {ev : Ev}, e.untimed = ev → ev.ofEnv (fun _ => false) = false →
          ev.ctx = 0 →
          (f1MB M p h).actor s (some (e.untimed, e.shown (fun _ => false) none s)) = some 0 := by
        intro ev hform hof hctx
        have hh : (implB (M.code p) (f1EB M p h) (fun _ => false) none).actor s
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
      have heq : (((some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) ::
            (acc ++ ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)] :
              List (Option (f1MB M p h).Label)))) :
            List (Option (f1MB M p h).Label)) ++ ls) =
          (((some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) :
            List (Option (f1MB M p h).Label)) ++
            (((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label) :: ls) :
              List (Option (f1MB M p h).Label))) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hlen' : (acc ++ ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)] :
              List (Option (f1MB M p h).Label))).length +
          ls.length + 1 = N := by
        rw [List.length_cons] at hlen
        have h1' : ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)] :
              List (Option (f1MB M p h).Label)).length = 1 := rfl
        rw [List.length_append, h1']
        omega
      have mid_case : ∀ {φ' : BPhaseL},
          (f1MB M p h).actor s
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) =
            none →
          (f1MB M p h).midCan s
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) 0 =
            true →
          ((s ++ [e]).any fun x => x.ctx == 0 && x.readsAnswer) = false →
          phaseOf (s ++ [e]) = φ' → φ' ≠ .p0 → e ≠ .crash →
          f1SegResultB lbl ch M p h s0 s acc e ls t := by
        intro φ' hactor hmid hnoans' hφ' hne' hcr'
        have hup1 := unitPath_append_zero hup hstep
          (show unitPredB (f1MB M p h) 0 s
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) from
            Or.inr ⟨hactor, Or.inr (Or.inr (Or.inr hmid))⟩)
          (if_neg (fun hh => by
            have hh2 : ((f1MB M p h).visible
                ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) &&
                !(f1MB M p h).midCan s
                ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) 0) =
                true := hh
            rw [hmid] at hh2
            simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true] at hh2))
        obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
          ih hup1 hφ0 hφ' hne' (openInstr_snoc_true hopen hcr') hnoans' hlen' hpathrest
        exact ⟨t', obs', hrun', hequiv', heq ▸ hhoist'⟩
      have append_ctx : ∀ {ev : Ev}, e.untimed = ev →
          (f1MB M p h).actor s
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) =
            some 0 →
          (f1MB M p h).error
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) =
            false →
          (f1MB M p h).visible
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) =
            false →
          UnitPath (f1MB M p h) 0 (unitPredB (f1MB M p h) 0) s0
            (((some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) :
              List (Option (f1MB M p h).Label)) ++
              ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)] :
                List (Option (f1MB M p h).Label))) (s ++ [e]) 1 := by
        intro ev _ hactor herror hvis
        exact unitPath_append_zero hup hstep
          (show unitPredB (f1MB M p h) 0 s
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) from
            Or.inl ⟨hactor, herror⟩)
          (if_neg (fun hh => by
            have hh2 : ((f1MB M p h).visible
                ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) &&
                !(f1MB M p h).midCan s
                ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) 0) =
                true := hh
            rw [hvis] at hh2
            simp only [Bool.false_and, Bool.false_eq_true] at hh2))
      have tick_case : ∀ {φ' : BPhaseL}, (∃ d, e.untimed = .tick 0 d false) →
          phaseOf (s ++ [e]) = φ' → φ' ≠ .p0 → f1SegResultB lbl ch M p h s0 s acc e ls t := by
        intro φ' ⟨d, htick⟩ hφ' hne'
        have hv : e.shown (fun _ => false) none s = false := hv_of_form htick (shown_tick_false s d)
        have hup1 := append_ctx htick (actor_some htick rfl rfl)
          (by rw [htick, hv]; exact f1_error_label_tick d false)
          (by rw [htick, hv]; exact f1_visible_label_tick d false)
        obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
          ih hup1 hφ0 hφ' hne'
            (openInstr_snoc_true hopen (hcr_of_form htick (by
              intro hcontra; cases hcontra))) (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at htick ⊢)) hlen' hpathrest
        exact ⟨t', obs', hrun', hequiv', heq ▸ hhoist'⟩
      have touch_case : ∀ {φ' : BPhaseL}, (∃ cell wv, e.untimed = .touch 0 cell wv) →
          phaseOf (s ++ [e]) = φ' → φ' ≠ .p0 → f1SegResultB lbl ch M p h s0 s acc e ls t := by
        intro φ' ⟨cell, wv, htouch⟩ hφ' hne'
        have hv : e.shown (fun _ => false) none s = false := hv_of_form htouch (shown_touch s cell wv)
        have hup1 := append_ctx htouch (actor_some htouch rfl rfl)
          (by rw [htouch, hv]; exact f1_error_label_touch cell wv false)
          (by rw [htouch, hv]; exact f1_visible_label_touch cell wv false)
        obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
          ih hup1 hφ0 hφ' hne'
            (openInstr_snoc_true hopen (hcr_of_form htouch (by
              intro hcontra; cases hcontra))) (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at htouch ⊢)) hlen' hpathrest
        exact ⟨t', obs', hrun', hequiv', heq ▸ hhoist'⟩
      have fault_case : ∀ {l v : Nat}, e.untimed = .fault l v →
          phaseOf (s ++ [e]) = φ → f1SegResultB lbl ch M p h s0 s acc e ls t := by
        intro l v hfault hφu'
        have hv : e.shown (fun _ => false) none s = true := hv_of_form hfault (f1_shown_fault s l v)
        have hactor := actor_none hfault rfl
        have herror : (f1MB M p h).error
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) =
            true := by
          rw [hfault, hv]
          exact f1_error_label_fault l v true
        have hvis : (f1MB M p h).visible
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) =
            false := by
          rw [hfault, hv]
          exact f1_visible_label_fault l v true
        have hup1 := unitPath_append_zero hup hstep
          (show unitPredB (f1MB M p h) 0 s
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) from
            Or.inr ⟨hactor, Or.inl herror⟩)
          (if_neg (fun hh => by
            have hh2 : ((f1MB M p h).visible
                ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) &&
                !(f1MB M p h).midCan s
                ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) 0) =
                true := hh
            rw [hvis] at hh2
            simp only [Bool.false_and, Bool.false_eq_true] at hh2))
        obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
          ih hup1 hφ0 hφu' hφne
            (openInstr_snoc_true hopen (hcr_of_form hfault (by
              intro hcontra; cases hcontra))) (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hfault ⊢)) hlen' hpathrest
        exact ⟨t', obs', hrun', hequiv', heq ▸ hhoist'⟩
      have crash_case : e.untimed = .crash → phaseOf (s ++ [e]) = .p0 →
          f1SegResultB lbl ch M p h s0 s acc e ls t := by
        intro hcrash hφu0
        obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
          ihmain ls hlenlt hφu0 (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hcrash ⊢)) hpathrest
        have hv : e.shown (fun _ => false) none s = true := hv_of_form hcrash (shown_crash s)
        have hactor := actor_none hcrash rfl
        have hshown_crash : (f1MB M p h).shown
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) = true := by
          rw [hcrash, hv]
          exact f1_shown_label_crash true
        have hends : (f1MB M p h).endsAll
            ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) = true := by
          rw [hcrash]
          rfl
        have hrel : Releases (f1MB M p h) 0
            (([((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label) :
              Option (f1MB M p h).Label)]).filter (f1MB M p h).shown) =
            true := by
          rw [List.filter_cons_of_pos hshown_crash]
          simp only [Releases, List.any_cons, hends, Bool.or_true, Bool.true_or]
        have hrun'' : IRun (f1MB M p h) (fun c => ¬ Done (f1MB M p h) c t') ([0].filter (fun d =>
            !Releases (f1MB M p h) d (([(some (e.untimed, e.shown (fun _ => false) none s) :
              Option (f1MB M p h).Label)]).filter (f1MB M p h).shown))) (s ++ [e]) obs' t' := by
          rw [List.filter_cons_of_neg (fun hh => by
            rw [hrel] at hh
            simp only [Bool.not_true, Bool.false_eq_true] at hh)]
          exact hrun'
        have hcrashstep : IRun (f1MB M p h) (fun c => ¬ Done (f1MB M p h) c t') [0] s
            (([(some (e.untimed, e.shown (fun _ => false) none s) :
                Option (f1MB M p h).Label)]).filter (f1MB M p h).shown ++
              obs') t' :=
          IRun.cons (IStep.env hstep hactor) (fun c hk => by cases hk) hrun''
        refine ⟨t', _, IRun.part ⟨1, hup, le_refl 1⟩ (List.cons_ne_nil _ _)
          (by intro hc; cases hc) hcrashstep, hequiv', ?_⟩
        have eR : ((((some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) :
              List (Option (f1MB M p h).Label)) ++
              (((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label) :: ls) :
                List (Option (f1MB M p h).Label))).filter (f1MB M p h).shown) =
            (((some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) :
              List (Option (f1MB M p h).Label)).filter (f1MB M p h).shown) ++
              ((([(some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)] :
                List (Option (f1MB M p h).Label)).filter (f1MB M p h).shown) ++
                (ls.filter (f1MB M p h).shown)) := by
          rw [List.filter_append, List.filter_cons_of_pos hshown_crash,
            List.filter_cons_of_pos hshown_crash]
          rfl
        exact eR ▸ hoist_append_left (hoist_append_left hhoist')
      rcases hor with hnext | ⟨l, v, hfault⟩ | ⟨cell, wv, hnoise⟩ | ⟨lv, hwb⟩ | ⟨ld, hdrain⟩
      · rw [hφs] at hnext
        cases φ with
        | p0 => exact absurd rfl hφne
        | ps1 =>
          rcases hnext with ⟨d, htick⟩ | ⟨m, hrecv⟩ | hcrash
          · exact tick_case ⟨d, htick⟩ (by rw [hφstep htick])
              (by intro hcontra; cases hcontra)
          · have hφu' : phaseOf (s ++ [e]) = .ps1 := by rw [hφstep hrecv]; rfl
            exact mid_case (actor_none hrecv rfl)
              (by rw [hrecv]; exact f1_midCan_recv_true_of_any hInstr hopen hnoans)
              (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hrecv ⊢)) hφu'
              (by intro hcontra; cases hcontra)
              (hcr_of_form hrecv (by intro hcontra; cases hcontra))
          · exact crash_case hcrash
              (by rw [hφstep hcrash]; exact phaseStep_crash _)
        | ps2 =>
          rcases hnext with ⟨cell, wv, htouch⟩ | ⟨m, hrecv⟩ | hcrash
          · exact touch_case ⟨cell, wv, htouch⟩ (by rw [hφstep htouch])
              (by intro hcontra; cases hcontra)
          · have hφu' : phaseOf (s ++ [e]) = .ps2 := by rw [hφstep hrecv]; rfl
            exact mid_case (actor_none hrecv rfl)
              (by rw [hrecv]; exact f1_midCan_recv_true_of_any hInstr hopen hnoans)
              (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hrecv ⊢)) hφu'
              (by intro hcontra; cases hcontra)
              (hcr_of_form hrecv (by intro hcontra; cases hcontra))
          · exact crash_case hcrash
              (by rw [hφstep hcrash]; exact phaseStep_crash _)
        | pj1 =>
          rcases hnext with ⟨d, htick⟩ | ⟨m, hrecv⟩ |
            ⟨n, cell, wv, sc, ds, hspec⟩ | hcrash
          · exact tick_case ⟨d, htick⟩ (by rw [hφstep htick])
              (by intro hcontra; cases hcontra)
          · have hφu' : phaseOf (s ++ [e]) = .pj1 := by rw [hφstep hrecv]; rfl
            exact mid_case (actor_none hrecv rfl)
              (by rw [hrecv]; exact f1_midCan_recv_true_of_any hInstr hopen hnoans)
              (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hrecv ⊢)) hφu'
              (by intro hcontra; cases hcontra)
              (hcr_of_form hrecv (by intro hcontra; cases hcontra))
          · have hv : e.shown (fun _ => false) none s = false :=
              hv_of_form hspec (shown_spec s (head + 1) n cell wv sc ds)
            have hactor := actor_none hspec rfl
            have hprobe : (f1MB M p h).probe
                ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) = some 0 := by
              rw [hspec, hv]
              exact f1_probe_label_spec (head + 1) n cell wv sc ds false
            have hup1 := unitPath_append_zero hup hstep
              (show unitPredB (f1MB M p h) 0 s
                ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) from
                Or.inr ⟨hactor, Or.inr (Or.inl hprobe)⟩)
              (if_neg (fun hh => by
                have hh2 : ((f1MB M p h).visible
                    ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) &&
                    !(f1MB M p h).midCan s
                    ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) 0) =
                    true := hh
                rw [hspec, hv, f1_visible_label_spec] at hh2
                simp only [Bool.false_and, Bool.false_eq_true] at hh2))
            have hφu' : phaseOf (s ++ [e]) = .pj1 := by rw [hφstep hspec]; rfl
            obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
              ih hup1 hφ0 hφu' (by intro hcontra; cases hcontra)
                (openInstr_snoc_true hopen (hcr_of_form hspec (by
                  intro hcontra; cases hcontra))) (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hspec ⊢)) hlen' hpathrest
            exact ⟨t', obs', hrun', hequiv', heq ▸ hhoist'⟩
          · exact crash_case hcrash
              (by rw [hφstep hcrash]; exact phaseStep_crash _)
        | pj2 =>
          rcases hnext with ⟨cell, wv, htouch⟩ | ⟨m, hrecv⟩ | hcrash
          · have hv : e.shown (fun _ => false) none s = false := hv_of_form htouch (shown_touch s cell wv)
            have hup1 := append_ctx htouch (actor_some htouch rfl rfl)
              (by rw [htouch, hv]; exact f1_error_label_touch cell wv false)
              (by rw [htouch, hv]; exact f1_visible_label_touch cell wv false)
            have hφu0 : phaseOf (s ++ [e]) = .p0 := by
              rw [hφstep htouch]
              exact phaseStep_touch_pj2
            have hunit : IsUnit (f1MB M p h) 0 s0
                (((some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) :
                  List (Option (f1MB M p h).Label)) ++
                  ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)] :
                    List (Option (f1MB M p h).Label))) (s ++ [e]) :=
              ⟨(by intro hcon; cases hcon), ⟨1, hup1, le_refl 1⟩,
                f1_done_p0 hInstr hentry hout hlabel hcpu hφu0⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
              ihmain ls hlenlt hφu0 (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at htouch ⊢)) hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc)
              hrun', hequiv', ?_⟩
            have hshown_touch : (f1MB M p h).shown
                ((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)) = false := by
              rw [htouch, hv]
              exact f1_shown_label_touch cell wv
            have eL : ((((some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) :
                  List (Option (f1MB M p h).Label)) ++
                  ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label)] :
                    List (Option (f1MB M p h).Label))).filter
                  (f1MB M p h).shown) ++ obs' =
                (((some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) :
                  List (Option (f1MB M p h).Label)).filter (f1MB M p h).shown) ++ obs' := by
              rw [List.filter_append, List.filter_cons_of_neg
                (p := (f1MB M p h).shown)
                (a := (some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label))
                (fun hh => by rw [hshown_touch] at hh; cases hh),
                List.filter_nil, List.append_nil]
            have eR : ((((some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) :
                  List (Option (f1MB M p h).Label)) ++
                  (((some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label) :: ls) :
                    List (Option (f1MB M p h).Label))).filter (f1MB M p h).shown) =
                (((some (Ev.send 0 ⟨0, lbl, 0⟩ ch false none, true) :: acc) :
                  List (Option (f1MB M p h).Label)).filter (f1MB M p h).shown) ++
                  (ls.filter (f1MB M p h).shown) := by
              rw [List.filter_append, List.filter_cons_of_neg
                (p := (f1MB M p h).shown)
                (a := (some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label))
                (fun hh => by rw [hshown_touch] at hh; cases hh)]
            rw [eL]
            exact eR ▸ hoist_append_left hhoist'
          · have hφu' : phaseOf (s ++ [e]) = .pj2 := by rw [hφstep hrecv]; rfl
            exact mid_case (actor_none hrecv rfl)
              (by rw [hrecv]; exact f1_midCan_recv_true_of_any hInstr hopen hnoans)
              (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hrecv ⊢)) hφu'
              (by intro hcontra; cases hcontra)
              (hcr_of_form hrecv (by intro hcontra; cases hcontra))
          · exact crash_case hcrash
              (by rw [hφstep hcrash]; exact phaseStep_crash _)
      · have hφu' : phaseOf (s ++ [e]) = φ := by rw [hφstep hfault]; cases φ <;> rfl
        exact fault_case hfault hφu'
      · have hφu' : phaseOf (s ++ [e]) = φ := by rw [hφstep hnoise]; cases φ <;> rfl
        exact mid_case (actor_none hnoise rfl)
          (by rw [hnoise, f1_midCan_label_noise]; exact hopen) (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hnoise ⊢)) hφu' hφne
          (hcr_of_form hnoise (by intro hcontra; cases hcontra))
      · have hφu' : phaseOf (s ++ [e]) = φ := by rw [hφstep hwb]; cases φ <;> rfl
        exact mid_case (actor_none hwb rfl)
          (by rw [hwb, f1_midCan_label_writeBack]; exact hopen) (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hwb ⊢)) hφu' hφne
          (hcr_of_form hwb (by intro hcontra; cases hcontra))
      · have hφu' : phaseOf (s ++ [e]) = φ := by rw [hφstep hdrain]; cases φ <;> rfl
        exact mid_case (actor_none hdrain rfl)
          (by rw [hdrain, f1_midCan_label_drainDev]; exact hopen) (hnoans_snoc (by cases e <;> simp only [Ev.untimed, Ev.readsAnswer, reduceCtorEq, Bool.and_false] at hdrain ⊢)) hφu' hφne
          (hcr_of_form hdrain (by intro hcontra; cases hcontra))

end Gabbro.Core.Goal.M1.FamB6
