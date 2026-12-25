module

public import Core.Trusted.Proofs.Ideal.Later.Extend
public import Core.Trusted.Proofs.Runs.Flow.Same.Steps
public import Core.Trusted.Proofs.Ideal.Later.Threads
public import Core.Trusted.Proofs.Solo.Walk

/-
  A context of B read one event at a time up to a given control (`Walks`): so a run of A beside the execution comes to
  the very control from which the context can go on (`ExecutionOfFrom.arrives`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {o : Option TCtl}

/-- What one event does to the stage of a context; at a crash it restarts with any control it may restart with. -/
def Moves (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (i : Nat) (s : ThreadStage) (e : Ev) (s' : ThreadStage) :
    Prop :=
  ThreadGo x code hw c i s e s' ∨ e = .crash ∧ ∃ t, RestartTCtlOk code c t ∧ s' = .run t

theorem Moves.go {i : Nat} {s s' : ThreadStage} {e : Ev} (h : Moves x code hw c i s e s') (hn : e ≠ .crash) :
    ThreadGo x code hw c i s e s' := h.resolve_right fun h => hn h.1

theorem Moves.answer {i : Nat} {s s' : ThreadStage} {e : Ev} (h : Moves x code hw c i s e s') (ha : e.isAnswer) :
    s' = s := by
  obtain ⟨c', m, rfl⟩ := ha
  replace h := h.go nofun
  cases h with
  | answer => rfl
  | emit _ _ _ _ _ _ _ h => cases h

/-- A context from a stage over its events, to the control `o` if it names one. -/
inductive Walks (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (o : Option TCtl) :
    ThreadStage → List (Nat × Ev) → Prop where
  | done (s : ThreadStage) : (∀ u, o = some u → s = .run u) → Walks x code hw c o s []
  | ran (t t₁ : TCtl) (evs : List (Nat × Ev)) : ThreadRan x code hw c (nextIndex x evs) t t₁ →
      Walks x code hw c o (.run t₁) evs → Walks x code hw c o (.run t) evs
  | go (s s' : ThreadStage) (i : Nat) (e : Ev) (evs : List (Nat × Ev)) : Moves x code hw c i s e s' →
      Walks x code hw c o s' evs → Walks x code hw c o s ((i, e) :: evs)

theorem ThreadSteps.walks {s : ThreadStage} {evs : List (Nat × Ev)} (h : ThreadSteps x code hw c s evs) :
    Walks x code hw c none s evs := by
  induction h with
  | done s => exact .done s nofun
  | ran t t₁ evs h1 _ _ ih => exact .ran t t₁ evs h1 ih
  | go s s' i e evs h1 _ ih => exact .go s s' i e evs (.inl h1) ih

theorem Passes.walks {s : ThreadStage} {evs : List (Nat × Ev)} {u : TCtl} (h : Passes x code hw c s evs u) :
    Walks x code hw c (some u) s evs := by
  induction h with
  | here t => exact .done _ fun u h => by cases h; rfl
  | ran t t₁ u evs h1 _ ih => exact .ran t t₁ evs h1 ih
  | go s s' i e evs u h1 _ ih => exact .go s s' i e evs (.inl h1) ih

/-- Before an event that is no answer only answers come and at most one instruction without an event, which says after
    how many of them it runs. -/
theorem Walks.strip {s : ThreadStage} {as rest : List (Nat × Ev)} {j : Nat} {h : Ev} (hh : ¬ h.isAnswer)
    (ha : ∀ p ∈ as, p.2.isAnswer) (H : Walks x code hw c o s (as ++ (j, h) :: rest)) :
    (∃ s', Moves x code hw c j s h s' ∧ Walks x code hw c o s' rest) ∨
      ∃ t t₁ a₁ a₂ s', s = .run t ∧ as = a₁ ++ a₂ ∧ ThreadRan x code hw c (nextIndex x (a₂ ++ (j, h) :: rest)) t t₁ ∧
        Moves x code hw c j (.run t₁) h s' ∧ Walks x code hw c o s' rest := by
  generalize hl : as ++ (j, h) :: rest = l at H
  induction H generalizing as with
  | done => cases as <;> cases hl
  | ran t t₁ evs h1 _ ih =>
    subst hl
    rcases ih ha rfl with ⟨s', h3, h4⟩ | ⟨u, u₁, _, _, _, h3, -, h4, -⟩
    · exact Or.inr ⟨t, t₁, [], as, s', rfl, rfl, h1, h3, h4⟩
    · cases h3
      obtain ⟨-, _, _, _, -, -, -, rfl⟩ := h1
      cases h4.1
  | go s s' i e evs h1 h2 ih =>
    cases as with
    | nil => cases hl; exact Or.inl ⟨s', h1, h2⟩
    | cons p as =>
      cases hl
      obtain rfl := h1.answer (ha _ List.mem_cons_self)
      rcases ih (fun q hq => ha q (List.mem_cons_of_mem _ hq)) rfl with h3 | ⟨t, t₁, a₁, a₂, s'', h3, h4, h5⟩
      · exact Or.inl h3
      · exact Or.inr ⟨t, t₁, _ :: a₁, a₂, s'', h3, congrArg (_ :: ·) h4, h5⟩

/-- With only answers left the context is at the control named, or an instruction without an event before it. -/
theorem Walks.rest {u : TCtl} {s : ThreadStage} {as : List (Nat × Ev)} (ha : ∀ p ∈ as, p.2.isAnswer)
    (H : Walks x code hw c (some u) s as) : ∃ t, s = .run t ∧ (t = u ∨ ∃ p, t.owed = none ∧ u.owed = some p) := by
  induction H with
  | done s h => exact ⟨u, h u rfl, .inl rfl⟩
  | ran t t₁ evs h1 _ ih =>
    obtain ⟨h2, _, _, _, -, -, -, rfl⟩ := h1
    obtain ⟨t', h3, h4⟩ := ih ha
    cases h3
    rcases h4 with rfl | ⟨p, h4, -⟩
    · exact ⟨t, rfl, .inr ⟨_, h2, rfl⟩⟩
    · cases h4
  | go s s' i e evs h1 _ ih =>
    obtain rfl := h1.answer (ha _ List.mem_cons_self)
    exact ih fun q hq => ha q (List.mem_cons_of_mem _ hq)

/-- Every context of the program walks its events, and one that has not ended to a control from which it goes on in
    every execution that agrees with `x` below its end. -/
theorem ExecutionOfFrom.arrives {outside device : Ctx → Bool} {clearance dom0 : Ctx → Nat} {t0 : Ctx → TCtl}
    {img ua0 : Nat → Nat} (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x) :
    ∃ g : Ctx → Option TCtl, ∀ c, outside c = false → ∃ evs, x.EventsOf c evs ∧
      Walks x code hw c (g c) (.run (t0 c)) evs ∧ (x.NotEnded c → ∃ u, g c = some u ∧
        ∀ {y : Execution}, Carries x y x.size → ∀ rest, Thread y code hw c u rest →
          Thread y code hw c (t0 c) (evs ++ rest)) := by
  have hx := h.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h28, _⟩ := h
  have go : ∀ c, ∃ o : Option TCtl, outside c = false → ∃ evs, x.EventsOf c evs ∧
      Walks x code hw c o (.run (t0 c)) evs ∧ (x.NotEnded c → ∃ u, o = some u ∧
        ∀ {y : Execution}, Carries x y x.size → ∀ rest, Thread y code hw c u rest →
          Thread y code hw c (t0 c) (evs ++ rest)) := by
    intro c
    cases hc : outside c with
    | true => exact ⟨none, nofun⟩
    | false =>
      obtain ⟨evs, he, h1, _⟩ := h28 c
      replace h1 := (h1 hc).1
      by_cases hn : x.NotEnded c
      · obtain ⟨u, h2, h3⟩ := (h1.pays fun p hp => hx.lt_size (he.2.1 p hp).1).2.resolve_left (not_stopped hx he hn)
        exact ⟨some u, fun _ => ⟨evs, he, h2.walks, fun _ => ⟨u, rfl, h3⟩⟩⟩
      · exact ⟨none, fun _ => ⟨evs, he, h1.steps.walks, fun h => absurd h hn⟩⟩
  exact Classical.skolem.mp go

end Gabbro.Core.Axiomatic
