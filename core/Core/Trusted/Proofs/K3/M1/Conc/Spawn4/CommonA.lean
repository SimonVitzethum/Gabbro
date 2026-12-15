module

public import Core.Trusted.Ideal

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.IdealRun

/-!
  Foreign-run prefixes for the split construction at `p_spawnjoin` and `p_preempt`
  (assignment K3-W6b): while one context's unit is open, the steps of the other
  contexts and of the environment are collected front-first into `OmRun4`, a
  cons/nil-shaped ideal run over a suspended list. `OmRun4` converts to an ideal
  run under any end-condition the suspended contexts satisfy, and composes with a
  continuation by `OmRun4.trans4`. The footprint premise of `IRun.split` is
  discharged at the use sites from the label facts of the two programs.
-/

/-- A foreign run in the making: environment steps and whole units of other
    contexts, by cons from the front, over the suspended list `susp`. -/
inductive OmRun4 (M : Impl) : List Nat → M.State → List (Option M.Label) → M.State → Prop
  | nil (susp : List Nat) (s : M.State) : OmRun4 M susp s [] s
  | cons {susp : List Nat} {k : Option Nat} {s u t : M.State} {o obs : List (Option M.Label)} :
      IStep M k s o u → (∀ c, k = some c → c ∉ susp) →
      OmRun4 M (susp.filter fun d => !Releases M d o) u obs t → OmRun4 M susp s (o ++ obs) t

/-- Filtering a suspended list through two consecutive observation lists is
    filtering through their append. -/
theorem releases_filter_append {M : Impl} (susp : List Nat) (o₁ o₂ : List (Option M.Label)) :
    (susp.filter fun d => !Releases M d o₁).filter (fun d => !Releases M d o₂) =
      susp.filter (fun d => !Releases M d (o₁ ++ o₂)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro d _
  simp only [Releases, List.any_append, Bool.not_or, Bool.and_comm]

/-- If no suspended context is released by `obs`, the filter keeps the list. -/
theorem filter_releases_self {M : Impl} {susp : List Nat} {obs : List (Option M.Label)}
    (h : ∀ d ∈ susp, Releases M d obs = false) :
    susp.filter (fun d => !Releases M d obs) = susp := by
  induction susp with
  | nil => rfl
  | cons a l ih =>
      have ha : Releases M a obs = false := h a List.mem_cons_self
      simp only [List.filter_cons, ha,
        ih (fun d hd => h d (List.mem_cons_of_mem a hd))]
      rw [if_pos (show (!false) = true from rfl)]

/-- If every suspended context is released by `obs`, the filter is empty. -/
theorem filter_releases_nil {M : Impl} {susp : List Nat} {obs : List (Option M.Label)}
    (h : ∀ d ∈ susp, Releases M d obs = true) :
    susp.filter (fun d => !Releases M d obs) = [] := by
  induction susp with
  | nil => rfl
  | cons a l ih =>
      have ha : Releases M a obs = true := h a List.mem_cons_self
      simp only [List.filter_cons, ha,
        ih (fun d hd => h d (List.mem_cons_of_mem a hd))]
      rw [if_neg (show ¬ ((!true) = true) from Bool.false_ne_true)]

/-- A foreign run stands as an ideal run, under any end-condition its suspended
    contexts satisfy at the start (the filter only shrinks the suspended list). -/
theorem OmRun4.toIRun4 {M : Impl} {E : Nat → Prop} :
    ∀ {susp : List Nat} {s t : M.State} {obs : List (Option M.Label)},
      OmRun4 M susp s obs t → (∀ c ∈ susp, E c) → IRun M E susp s obs t := by
  intro susp s t obs h
  induction h with
  | nil susp s =>
      intro hE
      exact IRun.nil s hE
  | cons hstep hk hrest ih =>
      intro hE
      exact IRun.cons hstep hk (ih (fun c hc => hE c (List.mem_filter.mp hc).1))

/-- A foreign run followed by a continuation ideal run. -/
theorem OmRun4.trans4 {M : Impl} {E : Nat → Prop} :
    ∀ {susp : List Nat} {s t : M.State} {obs : List (Option M.Label)},
      OmRun4 M susp s obs t →
      ∀ {obs₂ : List (Option M.Label)} {tfin : M.State},
        IRun M E (susp.filter fun d => !Releases M d obs) t obs₂ tfin →
        IRun M E susp s (obs ++ obs₂) tfin := by
  intro susp s t obs h
  induction h with
  | nil susp s =>
      intro obs₂ tfin hcont
      simp only [List.nil_append]
      have e : susp.filter (fun d => !Releases M d []) = susp :=
        filter_releases_self (fun d _ => rfl)
      rw [← e]
      exact hcont
  | cons hstep hk hrest ih =>
      rename_i susp₁ k₁ s₁ u₁ t₁ o₁ obs₁
      intro obs₂ tfin hcont
      have e := releases_filter_append (M := M) susp₁ o₁ obs₁
      have hcont' : IRun M E ((susp₁.filter fun d => !Releases M d o₁).filter
          (fun d => !Releases M d obs₁)) t₁ obs₂ tfin := by
        rw [e]; exact hcont
      have h1 := ih hcont'
      rw [List.append_assoc]
      exact IRun.cons hstep hk h1

/-- Appending one ideal step at the end of a foreign run. -/
theorem OmRun4.append_step {M : Impl} :
    ∀ {susp : List Nat} {s t : M.State} {obs : List (Option M.Label)},
      OmRun4 M susp s obs t →
      ∀ {k : Option Nat} {u : M.State} {o : List (Option M.Label)},
        IStep M k t o u →
        (∀ c, k = some c → c ∉ susp.filter (fun d => !Releases M d obs)) →
        OmRun4 M susp s (obs ++ o) u := by
  intro susp s t obs h
  induction h with
  | nil susp s =>
      intro k u o hstep hk
      simp only [List.nil_append]
      have e : susp.filter (fun d => !Releases M d []) = susp :=
        filter_releases_self (fun d _ => rfl)
      have hk' : ∀ c, k = some c → c ∉ susp := by
        intro c hc hmem
        exact hk c hc (by rw [e]; exact hmem)
      have hcons := OmRun4.cons hstep hk' (OmRun4.nil _ _)
      simpa only [List.append_nil] using hcons
  | cons hstep₁ hk₁ hrest ih =>
      rename_i susp₁ k₁ s₁ u₁ t₁ o₁ obs₁
      intro k u o hstep hk
      rw [List.append_assoc]
      have hk' : ∀ c, k = some c →
          c ∉ (susp₁.filter fun d => !Releases M d o₁).filter
            (fun d => !Releases M d obs₁) := by
        intro c hc hmem
        apply hk c hc
        rw [← releases_filter_append susp₁ o₁ obs₁]
        exact hmem
      exact OmRun4.cons hstep₁ hk₁ (ih hstep hk')

/-- Releasing over an append of two non-releasing lists. -/
theorem releases_append_false {M : Impl} {d : Nat} {o₁ o₂ : List (Option M.Label)}
    (h₁ : Releases M d o₁ = false) (h₂ : Releases M d o₂ = false) :
    Releases M d (o₁ ++ o₂) = false := by
  simp only [Releases] at h₁ h₂ ⊢
  simp only [List.any_append, h₁, h₂, Bool.false_or]

/-- Releasing is monotone over appends on the left. -/
theorem releases_append_left {M : Impl} {d : Nat} {o₁ o₂ : List (Option M.Label)}
    (h : Releases M d o₁ = true) : Releases M d (o₁ ++ o₂) = true := by
  simp only [Releases] at h
  simp only [Releases, List.any_append, h, Bool.true_or]

/-- Releasing over an append from the right. -/
theorem releases_append_right {M : Impl} {d : Nat} {o₁ o₂ : List (Option M.Label)}
    (h : Releases M d o₂ = true) : Releases M d (o₁ ++ o₂) = true := by
  simp only [Releases] at h
  simp only [Releases, List.any_append, h, Bool.or_true]

end Gabbro.Core.Goal.M1
