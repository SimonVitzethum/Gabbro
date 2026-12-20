module

public import Core.Trusted.Proofs.K3.BR.DoneB
public import Core.Trusted.Proofs.K3.BR.SegStepB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The sending instruction at `p0` as one unit, step cases (assignment K3-PB): the unit path
  prefix, the result shape, and the per-phase dispatch of `seg_auxB` in `BR/SegB.lean`.
-/

/-- The `seg_auxB` step at phase `ps0`: the classified next event is dispatched by
    the step helpers. -/
theorem seg_case_ps0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
    (ihmain : ∀ (ls' : List (Option (MB0 h).Label)) {s t : List Ev}, ls'.length < N →
      (phaseOf s = .p0 ∨ phaseOf s = .pc1 ∨ phaseOf s = .pc2 ∨ phaseOf s = .ps0) →
      (s.any fun e => e.ctx == 0 && e.readsAnswer) = false →
      Path (MB0 h) (fun _ _ => True) s ls' t →
      ∃ t' obs, IRun (MB0 h) (fun c => ¬ Done (MB0 h) c t') [] s obs t' ∧
        (MB0 h).equiv t' t ∧ Hoist (MB0 h) obs (ls'.filter (MB0 h).shown))
    {ls : List (Option (MB0 h).Label)} {s0 s t : List Ev} {x : Execution} {w : List (ℕ × ℕ) → ℕ}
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
    (hφs : phaseOf s = .ps0)
    (hentry : n = 1 ∨ BPhaseL.ps0 = .p0 ∨ BPhaseL.ps0 = .pc1 ∨ BPhaseL.ps0 = .pc2 ∨ BPhaseL.ps0 = .ps0)
    (hopenInv : openInstr (fun _ => false) s 0 = true ∨ lab = [])
    (hnoans : (s.any fun x => x.ctx == 0 && x.readsAnswer) = false)
    (hlen : lab.length + (((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) :: ls)).length ≤ N)
    (hpath : Path (MB0 h) (fun _ _ => True) s (((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) :: ls)) t)
    (hstep : (MB0 h).step s (some (e.untimed, e.shown (fun _ => false) none s)) (s ++ [e]))
    (hpathrest : Path (MB0 h) (fun _ _ => True) (s ++ [e]) ls t)
    (hx : M0.execsB p0 {h with isolated := fun _ => false, wall := w} x)
    (hstart : x.StartsWithUntimed (s ++ [e]))
    (hφstep : ∀ {ev : Ev}, e.untimed = ev → phaseOf (s ++ [e]) = phaseStep .ps0 ev)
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
    (hnext0 : NextForm .ps0 e.untimed) :
    SegResultB h s0 s lab e ls t := by
  rcases hnext0 with hsend | ⟨m, hrecv⟩ | ⟨nn, cell, wv, sc, ds, hspec⟩ | hcrash
  · by_cases hn1 : n = 1
    · have hlab : lab ≠ [] := by
        intro hlab0
        subst hlab0
        have hn0 : n = 0 := (unitPath_nil_inv hup).2
        exact absurd hn1 (by rw [hn0]; exact Nat.zero_ne_one)
      have hlenlt : (((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) :: ls)).length < N := by
        have hlablen : 1 ≤ lab.length := by
          cases lab with
          | nil => exact absurd rfl hlab
          | cons a lab' => exact Nat.le_add_left 1 lab'.length
        simp only [List.length_cons] at hlen ⊢
        omega
      have hunit : IsUnit (MB0 h) 0 s0 lab s :=
        ⟨hlab, ⟨n, hup, hn⟩, done_ps0_mb0 hf hc hφs⟩
      obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
        ihmain (((some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) :: ls)) hlenlt (Or.inr (Or.inr (Or.inr hφs))) hnoans hpath
      refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc)
        hrun', hequiv', ?_⟩
      rw [List.filter_append]
      exact hoist_append_left hhoist'
    · have hn0 : n = 0 := by omega
        have hv : e.shown (fun _ => false) none s = true := hv_of_form hsend (shown_send s)
        have hmap : (s ++ [e]).map Ev.untimed =
            (s ++ [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]).map Ev.untimed := by
          simp only [List.map_append, List.map_cons, List.map_nil, hsend]
          rfl
        obtain ⟨t'', ht'', hpathrest'⟩ := seg_path_of_map_untimed hmap hpathrest
        have hstepS : (MB0 h).step s
            (some (Ev.send 0 ⟨0, 0, 0⟩ 0 false none, true))
            (s ++ [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]) :=
          ⟨Ev.send 0 ⟨0, 0, 0⟩ 0 false none, x, ⟨w, hx⟩,
            seg_startsWithUntimed_of_map_eq hstart hmap, rfl, by rw [shown_send]; exact rfl⟩
        have hactorS : (MB0 h).actor s
            (some (Ev.send 0 ⟨0, 0, 0⟩ 0 false none, true)) = some 0 := by
          have hh := actor_some hsend rfl rfl
          rw [hsend, hv] at hh
          exact hh
        have hup1 : UnitPath (MB0 h) 0 (unitPredB (MB0 h) 0) s0
            (lab ++ ([(some (Ev.send 0 ⟨0, 0, 0⟩ 0 false none, true) : Option (MB0 h).Label)] :
              List (Option (MB0 h).Label))) (s ++ [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]) 1 := by
          have hup0 := UnitPath.append_step hup hstepS (Or.inl ⟨hactorS, error_label_send true⟩)
          rw [hn0, show ((MB0 h).visible
              ((some (Ev.send 0 ⟨0, 0, 0⟩ 0 false none, true) : Option (MB0 h).Label)) &&
              !(MB0 h).midCan s
              ((some (Ev.send 0 ⟨0, 0, 0⟩ 0 false none, true) : Option (MB0 h).Label)) 0) = true from by
            rw [visible_label_send, midCan_label_send]] at hup0
          exact hup0
        have hopen' : openInstr (fun _ => false)
            (s ++ [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]) 0 = true := by
          rw [openInstr_append]
          simp only [List.foldl_cons, List.foldl_nil]
          rfl
        have hnoans' : ((s ++ [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]).any
            fun x => x.ctx == 0 && x.readsAnswer) = false := by
          rw [List.any_append, hnoans]
          rfl
        have hlen'' : (lab ++ ([(some (Ev.send 0 ⟨0, 0, 0⟩ 0 false none, true) :
              Option (MB0 h).Label)] : List (Option (MB0 h).Label))).length +
            ls.length ≤ N := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
          omega
        obtain ⟨t', obs', hrun', hequiv', hhoist'⟩ :=
          ih hup1 (le_refl 1) (fun _ => hopen') hφ0
            (show phaseOf (s ++ [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]) = .ps1 by
              rw [phaseOf_append_one, hφs]; exact phaseStep_send_ps0)
            (Or.inl rfl) (Or.inl hopen') hnoans' hlen'' hpathrest'
        have hlabel : (some (e.untimed, e.shown (fun _ => false) none s) :
            Option (MB0 h).Label) =
            some (Ev.send 0 ⟨0, 0, 0⟩ 0 false none, true) := by rw [hsend, hv]; exact rfl
        refine ⟨t', _, hrun', seg_equiv_of_map_untimed hequiv' ht'', ?_⟩
        rw [hlabel]
        have heq' : ((lab ++ ([(some (Ev.send 0 ⟨0, 0, 0⟩ 0 false none, true) :
              Option (MB0 h).Label)] : List (Option (MB0 h).Label))) ++ ls) =
            (lab ++ (((some (Ev.send 0 ⟨0, 0, 0⟩ 0 false none, true) :
              Option (MB0 h).Label) :: ls) : List (Option (MB0 h).Label))) := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact heq' ▸ hhoist'
  · by_cases hlab : lab = []
    · exact env_case_seg hrecv rfl (by
        have h1 : e.readsAnswer = false := by
          cases e <;> first
            | rfl
            | (exact nomatch hrecv)
        simp only [h1, Bool.and_false])
        (show phaseOf (s ++ [e]) = .ps0 by rw [hφstep hrecv]; rfl)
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
        (show phaseOf (s ++ [e]) = .ps0 by rw [hφstep hrecv]; rfl)
        hentry
        (hcr_of_form hrecv (by intro hcontra; cases hcontra))
  · by_cases hlab : lab = []
    · exact env_case_seg hspec rfl (by
        have h1 : e.readsAnswer = false := by
          cases e <;> first
            | rfl
            | (exact nomatch hspec)
        simp only [h1, Bool.and_false])
        (show phaseOf (s ++ [e]) = .ps0 by rw [hφstep hspec]; rfl)
        (Or.inr (Or.inr (Or.inr rfl))) hlab
    · exact spec_case ⟨nn, cell, wv, sc, ds, hspec⟩
        (show phaseOf (s ++ [e]) = .ps0 by rw [hφstep hspec]; rfl)
        hentry (hopen_of_lab hlab)
  · exact crash_case hcrash
      (by rw [hφstep hcrash]; exact phaseStep_crash _)

/-- The `seg_auxB` step at phase `ps1`: the classified next event is dispatched by
    the step helpers. -/
theorem seg_case_ps1 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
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
    (hφs : phaseOf s = .ps1)
    (hentry : n = 1 ∨ BPhaseL.ps1 = .p0 ∨ BPhaseL.ps1 = .pc1 ∨ BPhaseL.ps1 = .pc2 ∨ BPhaseL.ps1 = .ps0)
    (hopenInv : openInstr (fun _ => false) s 0 = true ∨ lab = [])
    (hnoans : (s.any fun x => x.ctx == 0 && x.readsAnswer) = false)
    (hlen : lab.length + (l :: ls).length ≤ N)
    (hpath : Path (MB0 h) (fun _ _ => True) s (l :: ls) t)
    (hstep : (MB0 h).step s (some (e.untimed, e.shown (fun _ => false) none s)) (s ++ [e]))
    (hpathrest : Path (MB0 h) (fun _ _ => True) (s ++ [e]) ls t)
    (hφstep : ∀ {ev : Ev}, e.untimed = ev → phaseOf (s ++ [e]) = phaseStep .ps1 ev)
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
    (hnext0 : NextForm .ps1 e.untimed) :
    SegResultB h s0 s lab e ls t := by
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
      (show phaseOf (s ++ [e]) = .ps1 by rw [hφstep hrecv]; rfl)
      (Or.inl hn1)
      (hcr_of_form hrecv (by intro hcontra; cases hcontra))
  · exact crash_case hcrash
      (by rw [hφstep hcrash]; exact phaseStep_crash _)

/-- The `seg_auxB` step at phase `ps2`: the classified next event is dispatched by
    the step helpers. -/
theorem seg_case_ps2 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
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
    (hφs : phaseOf s = .ps2)
    (hentry : n = 1 ∨ BPhaseL.ps2 = .p0 ∨ BPhaseL.ps2 = .pc1 ∨ BPhaseL.ps2 = .pc2 ∨ BPhaseL.ps2 = .ps0)
    (hopenInv : openInstr (fun _ => false) s 0 = true ∨ lab = [])
    (hnoans : (s.any fun x => x.ctx == 0 && x.readsAnswer) = false)
    (hlen : lab.length + (l :: ls).length ≤ N)
    (hpath : Path (MB0 h) (fun _ _ => True) s (l :: ls) t)
    (hstep : (MB0 h).step s (some (e.untimed, e.shown (fun _ => false) none s)) (s ++ [e]))
    (hpathrest : Path (MB0 h) (fun _ _ => True) (s ++ [e]) ls t)
    (hφstep : ∀ {ev : Ev}, e.untimed = ev → phaseOf (s ++ [e]) = phaseStep .ps2 ev)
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
    (hnext0 : NextForm .ps2 e.untimed) :
    SegResultB h s0 s lab e ls t := by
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
      (show phaseOf (s ++ [e]) = .ps2 by rw [hφstep hrecv]; rfl)
      (Or.inl hn1)
      (hcr_of_form hrecv (by intro hcontra; cases hcontra))
  · exact crash_case hcrash
      (by rw [hφstep hcrash]; exact phaseStep_crash _)


end Gabbro.Core.Goal
