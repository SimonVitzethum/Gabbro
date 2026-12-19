module

public import Core.Trusted.Ideal

@[expose] public section

namespace Gabbro.Core.IdealRun

/-- Appending one step to a path. -/
theorem Path.append_step {M : IdealRun.Impl} {P : M.State → Option M.Label → Prop}
    {s t : M.State} {ls : List (Option M.Label)}
    (hpath : Path M P s ls t) {t' : M.State} {l : Option M.Label}
    (hstep : M.step t l t') (hp : P t l) : Path M P s (ls ++ [l]) t' := by
  revert hstep hp
  induction hpath with
  | nil s =>
      intro hstep hp
      exact Path.cons hstep hp (.nil _)
  | cons hs hp' hrest ih =>
      intro hstep hp
      exact Path.cons hs hp' (ih hstep hp)

/-- A path of environment steps (each releasing nothing) standing before an ideal run is an ideal
    run before it, with the same suspended contexts: the steps are environment steps of the run. -/
theorem path_env_irun_prepend {M : IdealRun.Impl} {E : Nat → Prop} {susp : List Nat} :
    ∀ {ls : List (Option M.Label)} {s t : M.State} {os : List (Option M.Label)} {t' : M.State},
      Path M (fun _ _ => True) s ls t →
      (∀ (x : M.State) (l : Option M.Label) (u : M.State), M.step x l u → l ∈ ls →
        M.actor x l = none) →
      (∀ l ∈ ls, ∀ c, Releases M c ([l].filter M.shown) = false) →
      IRun M E susp t os t' →
      IRun M E susp s ((ls.filter M.shown) ++ os) t' := by
  intro ls s t os t' hpath
  induction hpath with
  | nil s =>
      intro _ _ hcont
      exact hcont
  | cons hstep _ hpath ih =>
      rename_i s u l ls' t₀
      intro hactor hrel hcont
      have hactor' : ∀ (x : M.State) (l' : Option M.Label) (v : M.State),
          M.step x l' v → l' ∈ ls' → M.actor x l' = none :=
        fun x l' v hs hl' => hactor x l' v hs (List.mem_cons_of_mem l hl')
      have hrel' : ∀ l' ∈ ls', ∀ c, Releases M c ([l'].filter M.shown) = false :=
        fun l' hl' => hrel l' (List.mem_cons_of_mem l hl')
      have hrun' := ih hactor' hrel' hcont
      have hfiltr : susp.filter (fun d => !Releases M d ([l].filter M.shown)) = susp := by
        apply List.filter_eq_self.mpr
        intro d _
        rw [hrel l List.mem_cons_self d]
        rfl
      rw [← hfiltr] at hrun'
      have hobs : ((l :: ls').filter M.shown) ++ os =
          ([l].filter M.shown) ++ ((ls'.filter M.shown) ++ os) := by
        rw [List.filter_cons, List.filter_cons]
        split <;> simp only [List.cons_append, List.nil_append, List.filter_nil, List.append_assoc]
      rw [hobs]
      exact IRun.cons (IStep.env hstep (hactor _ l _ hstep List.mem_cons_self))
        (fun c hc => by cases hc) hrun'

/-- The actor and release side conditions of `path_env_irun_prepend` from the per-label facts that
    a step forces nothing out, ends nothing, and belongs to no context. -/
theorem envAcc_actor_rel {M : IdealRun.Impl} {acc : List (Option M.Label)}
    (hacc : ∀ l ∈ acc, M.forces l = none ∧ M.endsAll l = false ∧
      ∀ x, M.actor x l = none) :
    (∀ (x : M.State) (l : Option M.Label) (u : M.State), M.step x l u → l ∈ acc →
      M.actor x l = none) ∧
    (∀ l ∈ acc, ∀ c, Releases M c ([l].filter M.shown) = false) := by
  refine ⟨fun x l _ _ hl => (hacc l hl).2.2 x, fun l hl c => ?_⟩
  simp only [Releases]
  apply List.any_eq_false.mpr
  intro x hx
  have hxl : x = l := List.mem_singleton.mp (List.mem_filter.mp hx).1
  obtain ⟨hfo, hea, -⟩ := hacc l hl
  subst hxl
  intro hcon
  rw [hfo, hea] at hcon
  cases hcon

end Gabbro.Core.IdealRun
