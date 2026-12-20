module

public import Core.Trusted.Proofs.K3.BR.DoneB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The sending instruction at `p0` as one unit, step cases (assignment K3-PB): the unit path
  prefix, the result shape, and the per-phase dispatch of `seg_auxB` in `BR/SegB.lean`.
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

/-- Continuing a run untimedly depends only on the untimed lists. -/
theorem seg_startsWithUntimed_of_map_eq {x : Execution} {l l' : List Ev}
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
theorem seg_path_of_map_untimed {code : Code} {E : Execution → Prop} {outside : Ctx → Bool}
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
      exact ⟨e, x, hx, seg_startsWithUntimed_of_map_eq hstart hm, rfl,
        by rw [shown_eq_of_map_untimed hss rfl]⟩

/-- Equivalence over `implB` depends only on the untimed second list. -/
theorem seg_equiv_of_map_untimed {code : Code} {E : Execution → Prop} {outside : Ctx → Bool}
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
    refine ⟨y, hy, seg_startsWithUntimed_of_map_eq hystart (by simp only [List.map_append, hm]), ?_, ?_⟩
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
      hcont2 x hx (seg_startsWithUntimed_of_map_eq hstart hm.symm)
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

/-- The `seg_auxB` step at phase `pc1`: the classified next event is dispatched by
    the step helpers. -/
theorem seg_case_pc1 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
    (ihmain : ∀ (ls' : List (Option (MB0 h).Label)) {s t : List Ev}, ls'.length < N →
      (phaseOf s = .p0 ∨ phaseOf s = .pc1 ∨ phaseOf s = .pc2 ∨ phaseOf s = .ps0) →
      (s.any fun e => e.ctx == 0 && e.readsAnswer) = false →
      Path (MB0 h) (fun _ _ => True) s ls' t →
      ∃ t' obs, IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t') [] s obs t' ∧
        (MB0 h).equiv t' t ∧ Hoist (MB0 h) obs (ls'.filter (MB0 h).shown))
    {ls : List (Option (MB0 h).Label)} {l : Option (MB0 h).Label} {s0 s t : List Ev}
    {lab : List (Option (MB0 h).Label)} {n : Nat} {e : Ev}
    (ih : ∀ {s0 s t : List Ev} {φ : BPhaseL} {lab : List (Option (MB0 h).Label)} {n : Nat},
      UnitPath (MB0 h) 0 (unitPredB (MB0 h) 0) s0 lab s n → n ≤ 1 →
      (n = 1 → openInstr (fun _ => false) s 0 = true) →
      (phaseOf s0 = .p0 ∨ phaseOf s0 = .pc1 ∨ phaseOf s0 = .pc2 ∨ phaseOf s0 = .ps0) →
      phaseOf s = φ → (n = 1 ∨ φ = .p0 ∨ φ = .pc1 ∨ φ = .pc2 ∨ φ = .ps0) →
      (openInstr (fun _ => false) s 0 = true ∨ lab = []) →
      (s.any fun x => x.ctx == 0 && x.readsAnswer) = false →
      lab.length + ls.length ≤ N → Path (MB0 h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t') [] s0 obs t' ∧
        (MB0 h).equiv t' t ∧ Hoist (MB0 h) obs ((lab ++ ls).filter (MB0 h).shown))
    (hup : UnitPath (MB0 h) 0 (unitPredB (MB0 h) 0) s0 lab s n) (hn : n ≤ 1)
    (hn1open : n = 1 → openInstr (fun _ => false) s 0 = true)
    (hφ0 : phaseOf s0 = .p0 ∨ phaseOf s0 = .pc1 ∨ phaseOf s0 = .pc2 ∨ phaseOf s0 = .ps0)
    (hφs : phaseOf s = .pc1)
    (hentry : n = 1 ∨ BPhaseL.pc1 = .p0 ∨ BPhaseL.pc1 = .pc1 ∨ BPhaseL.pc1 = .pc2 ∨ BPhaseL.pc1 = .ps0)
    (hopenInv : openInstr (fun _ => false) s 0 = true ∨ lab = [])
    (hnoans : (s.any fun x => x.ctx == 0 && x.readsAnswer) = false)
    (hlen : lab.length + (l :: ls).length ≤ N)
    (hpath : Path (MB0 h) (fun _ _ => True) s (l :: ls) t)
    (hstep : (MB0 h).step s (some (e.untimed, e.shown (fun _ => false) none s)) (s ++ [e]))
    (hpathrest : Path (MB0 h) (fun _ _ => True) (s ++ [e]) ls t)
    (hφstep : ∀ {ev : Ev}, e.untimed = ev → phaseOf (s ++ [e]) = phaseStep .pc1 ev)
    (actor_none : ∀ {ev : Ev}, e.untimed = ev → ev.ofEnv (fun _ => false) = true →
      (MB0 h).actor s (some (e.untimed, e.shown (fun _ => false) none s)) = none)
    (actor_some : ∀ {ev : Ev}, e.untimed = ev → ev.ofEnv (fun _ => false) = false →
      ev.ctx = 0 →
      (MB0 h).actor s (some (e.untimed, e.shown (fun _ => false) none s)) = some 0)
    (hv_of_form : ∀ {ev : Ev} {b : Bool}, e.untimed = ev →
      ev.shown (fun _ => false) none s = b → e.shown (fun _ => false) none s = b)
    (hcr_of_form : ∀ {ev : Ev}, e.untimed = ev → ev ≠ .crash → e ≠ .crash)
    (hnoans_snoc : (e.ctx == 0 && e.readsAnswer) = false →
      ((s ++ [e]).any fun x => x.ctx == 0 && x.readsAnswer) = false)
    (heq : ((lab ++ ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)] :
        List (Option (MB0 h).Label))) ++ ls) =
      (lab ++ (((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) :: ls) :
        List (Option (MB0 h).Label))))
    (hlen' : (lab ++ [(some (e.untimed, e.shown (fun _ => false) none s) :
        Option (MB0 h).Label)]).length + ls.length ≤ N)
    (hopen_of_lab : lab ≠ [] → openInstr (fun _ => false) s 0 = true)
    (hnot : phaseOf s = .p0 → ∀ ev, (ev = .send 0 ⟨0, 0, 0⟩ 0 false none ∨
      ∃ cell wv, ev = .touch 0 cell wv) → e.untimed ≠ ev)
    (mid_case : ∀ {φ' : BPhaseL},
          (MB0 h).actor s ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) = none →
          (MB0 h).midCan s ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) 0 = true →
          openInstr (fun _ => false) s 0 = true →
          ((s ++ [e]).any fun x => x.ctx == 0 && x.readsAnswer) = false →
          phaseOf (s ++ [e]) = φ' →
          (n = 1 ∨ φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          e ≠ .crash → SegResultB h s0 s lab e ls t)
    (tick_case : ∀ {φ' : BPhaseL}, (∃ d, e.untimed = .tick 0 d false) →
          phaseOf (s ++ [e]) = φ' → (n = 1 ∨ φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          SegResultB h s0 s lab e ls t)
    (touch_case : ∀ {φ' : BPhaseL}, (∃ cell wv, e.untimed = .touch 0 cell wv) →
          phaseOf (s ++ [e]) = φ' → (n = 1 ∨ φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          openInstr (fun _ => false) s 0 = true → SegResultB h s0 s lab e ls t)
    (crash_case : e.untimed = .crash → phaseOf (s ++ [e]) = .p0 → SegResultB h s0 s lab e ls t)
    (close_case : (∃ cell wv, e.untimed = .touch 0 cell wv) →
      phaseOf (s ++ [e]) = .ps0 → SegResultB h s0 s lab e ls t)
    (env_case_seg : ∀ {ev : Ev} {φ' : BPhaseL},
          e.untimed = ev → ev.ofEnv (fun _ => false) = true →
          (e.ctx == 0 && e.readsAnswer) = false →
          phaseOf (s ++ [e]) = φ' →
          (φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          lab = [] → SegResultB h s0 s lab e ls t)
    (spec_case : ∀ {φ' : BPhaseL} {pc : Nat},
          (∃ nn cell wv sc ds, e.untimed = .spec 0 pc nn cell wv sc ds) →
          phaseOf (s ++ [e]) = φ' →
          (n = 1 ∨ φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          openInstr (fun _ => false) s 0 = true → SegResultB h s0 s lab e ls t)
    (hnext0 : NextForm .pc1 e.untimed) :
    SegResultB h s0 s lab e ls t := by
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
        (show phaseOf (s ++ [e]) = .pc1 by rw [hφstep hrecv]; rfl)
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
        (show phaseOf (s ++ [e]) = .pc1 by rw [hφstep hrecv]; rfl)
        hentry
        (hcr_of_form hrecv (by intro hcontra; cases hcontra))
  · exact crash_case hcrash
      (by rw [hφstep hcrash]; exact phaseStep_crash _)

/-- The `seg_auxB` step at phase `pc2`: the classified next event is dispatched by
    the step helpers. -/
theorem seg_case_pc2 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
    (ihmain : ∀ (ls' : List (Option (MB0 h).Label)) {s t : List Ev}, ls'.length < N →
      (phaseOf s = .p0 ∨ phaseOf s = .pc1 ∨ phaseOf s = .pc2 ∨ phaseOf s = .ps0) →
      (s.any fun e => e.ctx == 0 && e.readsAnswer) = false →
      Path (MB0 h) (fun _ _ => True) s ls' t →
      ∃ t' obs, IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t') [] s obs t' ∧
        (MB0 h).equiv t' t ∧ Hoist (MB0 h) obs (ls'.filter (MB0 h).shown))
    {ls : List (Option (MB0 h).Label)} {l : Option (MB0 h).Label} {s0 s t : List Ev}
    {lab : List (Option (MB0 h).Label)} {n : Nat} {e : Ev}
    (ih : ∀ {s0 s t : List Ev} {φ : BPhaseL} {lab : List (Option (MB0 h).Label)} {n : Nat},
      UnitPath (MB0 h) 0 (unitPredB (MB0 h) 0) s0 lab s n → n ≤ 1 →
      (n = 1 → openInstr (fun _ => false) s 0 = true) →
      (phaseOf s0 = .p0 ∨ phaseOf s0 = .pc1 ∨ phaseOf s0 = .pc2 ∨ phaseOf s0 = .ps0) →
      phaseOf s = φ → (n = 1 ∨ φ = .p0 ∨ φ = .pc1 ∨ φ = .pc2 ∨ φ = .ps0) →
      (openInstr (fun _ => false) s 0 = true ∨ lab = []) →
      (s.any fun x => x.ctx == 0 && x.readsAnswer) = false →
      lab.length + ls.length ≤ N → Path (MB0 h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t') [] s0 obs t' ∧
        (MB0 h).equiv t' t ∧ Hoist (MB0 h) obs ((lab ++ ls).filter (MB0 h).shown))
    (hup : UnitPath (MB0 h) 0 (unitPredB (MB0 h) 0) s0 lab s n) (hn : n ≤ 1)
    (hn1open : n = 1 → openInstr (fun _ => false) s 0 = true)
    (hφ0 : phaseOf s0 = .p0 ∨ phaseOf s0 = .pc1 ∨ phaseOf s0 = .pc2 ∨ phaseOf s0 = .ps0)
    (hφs : phaseOf s = .pc2)
    (hentry : n = 1 ∨ BPhaseL.pc2 = .p0 ∨ BPhaseL.pc2 = .pc1 ∨ BPhaseL.pc2 = .pc2 ∨ BPhaseL.pc2 = .ps0)
    (hopenInv : openInstr (fun _ => false) s 0 = true ∨ lab = [])
    (hnoans : (s.any fun x => x.ctx == 0 && x.readsAnswer) = false)
    (hlen : lab.length + (l :: ls).length ≤ N)
    (hpath : Path (MB0 h) (fun _ _ => True) s (l :: ls) t)
    (hstep : (MB0 h).step s (some (e.untimed, e.shown (fun _ => false) none s)) (s ++ [e]))
    (hpathrest : Path (MB0 h) (fun _ _ => True) (s ++ [e]) ls t)
    (hφstep : ∀ {ev : Ev}, e.untimed = ev → phaseOf (s ++ [e]) = phaseStep .pc2 ev)
    (actor_none : ∀ {ev : Ev}, e.untimed = ev → ev.ofEnv (fun _ => false) = true →
      (MB0 h).actor s (some (e.untimed, e.shown (fun _ => false) none s)) = none)
    (actor_some : ∀ {ev : Ev}, e.untimed = ev → ev.ofEnv (fun _ => false) = false →
      ev.ctx = 0 →
      (MB0 h).actor s (some (e.untimed, e.shown (fun _ => false) none s)) = some 0)
    (hv_of_form : ∀ {ev : Ev} {b : Bool}, e.untimed = ev →
      ev.shown (fun _ => false) none s = b → e.shown (fun _ => false) none s = b)
    (hcr_of_form : ∀ {ev : Ev}, e.untimed = ev → ev ≠ .crash → e ≠ .crash)
    (hnoans_snoc : (e.ctx == 0 && e.readsAnswer) = false →
      ((s ++ [e]).any fun x => x.ctx == 0 && x.readsAnswer) = false)
    (heq : ((lab ++ ([(some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)] :
        List (Option (MB0 h).Label))) ++ ls) =
      (lab ++ (((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) :: ls) :
        List (Option (MB0 h).Label))))
    (hlen' : (lab ++ [(some (e.untimed, e.shown (fun _ => false) none s) :
        Option (MB0 h).Label)]).length + ls.length ≤ N)
    (hopen_of_lab : lab ≠ [] → openInstr (fun _ => false) s 0 = true)
    (hnot : phaseOf s = .p0 → ∀ ev, (ev = .send 0 ⟨0, 0, 0⟩ 0 false none ∨
      ∃ cell wv, ev = .touch 0 cell wv) → e.untimed ≠ ev)
    (mid_case : ∀ {φ' : BPhaseL},
          (MB0 h).actor s ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) = none →
          (MB0 h).midCan s ((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label)) 0 = true →
          openInstr (fun _ => false) s 0 = true →
          ((s ++ [e]).any fun x => x.ctx == 0 && x.readsAnswer) = false →
          phaseOf (s ++ [e]) = φ' →
          (n = 1 ∨ φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          e ≠ .crash → SegResultB h s0 s lab e ls t)
    (tick_case : ∀ {φ' : BPhaseL}, (∃ d, e.untimed = .tick 0 d false) →
          phaseOf (s ++ [e]) = φ' → (n = 1 ∨ φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          SegResultB h s0 s lab e ls t)
    (touch_case : ∀ {φ' : BPhaseL}, (∃ cell wv, e.untimed = .touch 0 cell wv) →
          phaseOf (s ++ [e]) = φ' → (n = 1 ∨ φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          openInstr (fun _ => false) s 0 = true → SegResultB h s0 s lab e ls t)
    (crash_case : e.untimed = .crash → phaseOf (s ++ [e]) = .p0 → SegResultB h s0 s lab e ls t)
    (close_case : (∃ cell wv, e.untimed = .touch 0 cell wv) →
      phaseOf (s ++ [e]) = .ps0 → SegResultB h s0 s lab e ls t)
    (env_case_seg : ∀ {ev : Ev} {φ' : BPhaseL},
          e.untimed = ev → ev.ofEnv (fun _ => false) = true →
          (e.ctx == 0 && e.readsAnswer) = false →
          phaseOf (s ++ [e]) = φ' →
          (φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          lab = [] → SegResultB h s0 s lab e ls t)
    (spec_case : ∀ {φ' : BPhaseL} {pc : Nat},
          (∃ nn cell wv sc ds, e.untimed = .spec 0 pc nn cell wv sc ds) →
          phaseOf (s ++ [e]) = φ' →
          (n = 1 ∨ φ' = .p0 ∨ φ' = .pc1 ∨ φ' = .pc2 ∨ φ' = .ps0) →
          openInstr (fun _ => false) s 0 = true → SegResultB h s0 s lab e ls t)
    (hnext0 : NextForm .pc2 e.untimed) :
    SegResultB h s0 s lab e ls t := by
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
        (show phaseOf (s ++ [e]) = .pc2 by rw [hφstep hrecv]; rfl)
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
        (show phaseOf (s ++ [e]) = .pc2 by rw [hφstep hrecv]; rfl)
        hentry
        (hcr_of_form hrecv (by intro hcontra; cases hcontra))
  · exact crash_case hcrash
      (by rw [hφstep hcrash]; exact phaseStep_crash _)


end Gabbro.Core.Goal
