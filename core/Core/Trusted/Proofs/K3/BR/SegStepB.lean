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

/-- The `seg_auxB` step at phase `p0`: the classified next event is dispatched by
    the step helpers. -/
theorem seg_case_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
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
    (hφs : phaseOf s = .p0)
    (hentry : n = 1 ∨ BPhaseL.p0 = .p0 ∨ BPhaseL.p0 = .pc1 ∨ BPhaseL.p0 = .pc2 ∨ BPhaseL.p0 = .ps0)
    (hopenInv : openInstr (fun _ => false) s 0 = true ∨ lab = [])
    (hnoans : (s.any fun x => x.ctx == 0 && x.readsAnswer) = false)
    (hlen : lab.length + (l :: ls).length ≤ N)
    (hpath : Path (MB0 h) (fun _ _ => True) s (l :: ls) t)
    (hstep : (MB0 h).step s (some (e.untimed, e.shown (fun _ => false) none s)) (s ++ [e]))
    (hpathrest : Path (MB0 h) (fun _ _ => True) (s ++ [e]) ls t)
    (hφstep : ∀ {ev : Ev}, e.untimed = ev → phaseOf (s ++ [e]) = phaseStep .p0 ev)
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
    (hnext0 : NextForm .p0 e.untimed) :
    SegResultB h s0 s lab e ls t := by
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
        (show phaseOf (s ++ [e]) = .p0 by rw [hφstep hrecv]; rfl)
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
        (show phaseOf (s ++ [e]) = .p0 by rw [hφstep hrecv]; rfl)
        hentry
        (hcr_of_form hrecv (by intro hcontra; cases hcontra))
  · by_cases hlab : lab = []
    · exact env_case_seg hspec rfl (by
        have h1 : e.readsAnswer = false := by
          cases e <;> first
            | rfl
            | (exact nomatch hspec)
        simp only [h1, Bool.and_false])
        (show phaseOf (s ++ [e]) = .p0 by rw [hφstep hspec]; rfl)
        (Or.inl rfl) hlab
    · exact spec_case ⟨nn, cell, wv, sc, ds, hspec⟩
        (show phaseOf (s ++ [e]) = .p0 by rw [hφstep hspec]; rfl)
        hentry (hopen_of_lab hlab)
  · by_cases hlab : lab = []
    · exact env_case_seg hspec rfl (by
        have h1 : e.readsAnswer = false := by
          cases e <;> first
            | rfl
            | (exact nomatch hspec)
        simp only [h1, Bool.and_false])
        (show phaseOf (s ++ [e]) = .p0 by rw [hφstep hspec]; rfl)
        (Or.inl rfl) hlab
    · exact spec_case ⟨nn, cell, wv, sc, ds, hspec⟩
        (show phaseOf (s ++ [e]) = .p0 by rw [hφstep hspec]; rfl)
        hentry (hopen_of_lab hlab)
  · exact crash_case hcrash
      (by rw [hφstep hcrash]; exact phaseStep_crash _)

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
