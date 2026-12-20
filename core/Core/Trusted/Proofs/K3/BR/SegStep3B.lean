module

public import Core.Trusted.Proofs.K3.BR.DoneB
public import Core.Trusted.Proofs.K3.BR.SegStep2B

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The sending instruction at `p0` as one unit, step cases (assignment K3-PB): the unit path
  prefix, the result shape, and the per-phase dispatch of `seg_auxB` in `BR/SegB.lean`.
-/

/-- The `seg_auxB` step at phase `pj1`: the classified next event is dispatched by
    the step helpers. -/
theorem seg_case_pj1 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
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
    (hφs : phaseOf s = .pj1)
    (hentry : n = 1 ∨ BPhaseL.pj1 = .p0 ∨ BPhaseL.pj1 = .pc1 ∨ BPhaseL.pj1 = .pc2 ∨ BPhaseL.pj1 = .ps0)
    (hopenInv : openInstr (fun _ => false) s 0 = true ∨ lab = [])
    (hnoans : (s.any fun x => x.ctx == 0 && x.readsAnswer) = false)
    (hlen : lab.length + (l :: ls).length ≤ N)
    (hpath : Path (MB0 h) (fun _ _ => True) s (l :: ls) t)
    (hstep : (MB0 h).step s (some (e.untimed, e.shown (fun _ => false) none s)) (s ++ [e]))
    (hpathrest : Path (MB0 h) (fun _ _ => True) (s ++ [e]) ls t)
    (hφstep : ∀ {ev : Ev}, e.untimed = ev → phaseOf (s ++ [e]) = phaseStep .pj1 ev)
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
    (hnext0 : NextForm .pj1 e.untimed) :
    SegResultB h s0 s lab e ls t := by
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
      (show phaseOf (s ++ [e]) = .pj1 by rw [hφstep hrecv]; rfl)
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
      (show phaseOf (s ++ [e]) = .pj1 by rw [hφstep hspec]; rfl)
      (Or.inl hn1) (hn1open hn1)
  · exact crash_case hcrash
      (by rw [hφstep hcrash]; exact phaseStep_crash _)

/-- The `seg_auxB` step at phase `pj2`: the classified next event is dispatched by
    the step helpers. -/
theorem seg_case_pj2 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {N : Nat}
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
    (hφs : phaseOf s = .pj2)
    (hentry : n = 1 ∨ BPhaseL.pj2 = .p0 ∨ BPhaseL.pj2 = .pc1 ∨ BPhaseL.pj2 = .pc2 ∨ BPhaseL.pj2 = .ps0)
    (hopenInv : openInstr (fun _ => false) s 0 = true ∨ lab = [])
    (hnoans : (s.any fun x => x.ctx == 0 && x.readsAnswer) = false)
    (hlen : lab.length + (l :: ls).length ≤ N)
    (hpath : Path (MB0 h) (fun _ _ => True) s (l :: ls) t)
    (hstep : (MB0 h).step s (some (e.untimed, e.shown (fun _ => false) none s)) (s ++ [e]))
    (hpathrest : Path (MB0 h) (fun _ _ => True) (s ++ [e]) ls t)
    (hφstep : ∀ {ev : Ev}, e.untimed = ev → phaseOf (s ++ [e]) = phaseStep .pj2 ev)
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
    (hnext0 : NextForm .pj2 e.untimed) :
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
      (show phaseOf (s ++ [e]) = .pj2 by rw [hφstep hrecv]; rfl)
      (Or.inl hn1)
      (hcr_of_form hrecv (by intro hcontra; cases hcontra))
  · exact crash_case hcrash
      (by rw [hφstep hcrash]; exact phaseStep_crash _)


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


end Gabbro.Core.Goal
