module

public import Core.Trusted.Proofs.Ref.Owed

/-
  The points a context of a run knows to be marked: those it marked itself, and those the context that started it knew
  at the start. A crash forgets every point. A run that requires only points the context knows keeps the order
  obligations, for each such mark happens before everything the context does from there on.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The points each context knows to be marked after a step, from those it knew before it. -/
def Step.known (see : Ctx → List Nat) : Step → Ctx → List Nat
  | .mark c p => upd see c (p :: see c)
  | .spawn c c' _ => upd see c' (see c)
  | .crash | .crashWarm => fun _ => []
  | _ => see

/-- The points each context knows after a run. -/
def knownAfter (see : Ctx → List Nat) (run : Run) : Ctx → List Nat := run.foldl Step.known see

variable {init : State} {run : Run} {see : Ctx → List Nat} {c : Ctx} {p n : Nat}

theorem knownAfter_succ {r : Step} (h : run[n]? = some r) :
    knownAfter see (run.take (n + 1)) = r.known (knownAfter see (run.take n)) := by
  rw [List.take_succ, h, knownAfter, List.foldl_append]
  rfl

theorem knownAfter_append (see : Ctx → List Nat) (run rest : Run) :
    knownAfter see (run ++ rest) = knownAfter (knownAfter see run) rest := List.foldl_append

theorem knownAfter_stay (h : run[n]? = none) :
    knownAfter see (run.take (n + 1)) = knownAfter see (run.take n) := by
  rw [List.take_succ, h]
  exact congrArg _ (List.append_nil _)

/-- What a context knows has its mark before all it does from there on, and no crash since. -/
theorem known_marked : ∀ {n c p}, p ∈ knownAfter (fun _ => []) (run.take n) c →
    ∃ j c', j < n ∧ run[j]? = some (.mark c' p) ∧ (∀ k, j < k → k < n → run[k]? ≠ some .crash ∧ run[k]? ≠ some
        .crashWarm) ∧
      ∀ i s, n ≤ i → run[i]? = some s → s.ctx = c → s.ofHw = false → StepHb run j i := by
  intro n
  induction n with
  | zero => exact fun h => by cases h
  | succ n ih =>
    intro c p h
    have later : ∀ {c₀}, p ∈ knownAfter (fun _ => []) (run.take n) c₀ →
        (run[n]? ≠ some .crash ∧ run[n]? ≠ some .crashWarm) →
        (∀ j, (∀ i s, n ≤ i → run[i]? = some s → s.ctx = c₀ → s.ofHw = false → StepHb run j i) →
          ∀ i s, n + 1 ≤ i → run[i]? = some s → s.ctx = c → s.ofHw = false → StepHb run j i) →
        ∃ j c', j < n + 1 ∧ run[j]? = some (.mark c' p) ∧
          (∀ k, j < k → k < n + 1 → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm) ∧
          ∀ i s, n + 1 ≤ i → run[i]? = some s → s.ctx = c → s.ofHw = false → StepHb run j i := by
      intro c₀ h1 h2 h3
      obtain ⟨j, c', h6, h7, h8, h9⟩ := ih h1
      refine ⟨j, c', Nat.lt_succ_of_lt h6, h7, fun k h10 h11 => ?_, h3 j h9⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h11) with h11 | rfl
      · exact h8 k h10 h11
      · exact h2
    have same := fun h1 h2 => later (c₀ := c) h1 h2 fun _ h i s h3 => h i s (Nat.le_of_succ_le h3)
    cases hr : run[n]? with
    | none =>
      rw [knownAfter_stay hr] at h
      exact same h (by rw [hr]; exact ⟨nofun, nofun⟩)
    | some r =>
      rw [knownAfter_succ hr] at h
      cases r with
      | mark d q =>
        replace h : p ∈ upd _ d _ c := h
        rw [upd] at h
        split at h
        · rename_i hcd
          subst hcd
          rcases List.mem_cons.mp h with rfl | h
          · exact ⟨n, c, Nat.lt_succ_self n, hr, fun k h1 h2 => absurd h1 (Nat.not_lt.mpr (Nat.le_of_lt_succ h2)),
              fun i s h1 h2 h3 h4 => .po h1 hr h2 h3.symm rfl h4⟩
          · exact same h (by rw [hr]; exact ⟨nofun, nofun⟩)
        · exact same h (by rw [hr]; exact ⟨nofun, nofun⟩)
      | spawn d c' m =>
        replace h : p ∈ upd _ c' _ c := h
        rw [upd] at h
        split at h
        · rename_i hcd
          subst hcd
          refine later h (by rw [hr]; exact ⟨nofun, nofun⟩) fun j h1 i s h2 h3 h4 _ => ?_
          exact (h1 n _ (Nat.le_refl n) hr rfl rfl).trans (.sync ⟨h2, .inr (.inl ⟨d, _, m, s, hr, h3, h4⟩)⟩)
        · exact same h (by rw [hr]; exact ⟨nofun, nofun⟩)
      | crash => cases h
      | crashWarm => cases h
      | _ => exact same h (by rw [hr]; exact ⟨nofun, nofun⟩)

/-- A run in which each context requires only what it knows to be marked keeps the order of its obligations. -/
theorem required_of_known (h : ∀ i c p, run[i]? = some (.require c p) →
    p ∈ knownAfter (fun _ => []) (run.take i) c) : RequiredOrdered run := fun i c p hi => by
  obtain ⟨j, c', h1, h2, h3, h4⟩ := known_marked (h i c p hi)
  exact ⟨j, c', h2, h4 i _ (Nat.le_refl i) hi rfl rfl, h3⟩

/-- What a context knows to be marked is marked. -/
theorem Step.known_mem {s : State} {r : Step} (h : ∀ c, ∀ p ∈ see c, p ∈ s.marked)
    (hr : ∀ snap, r ≠ .restore snap) : ∀ c, ∀ p ∈ r.known see c, p ∈ (r.apply s).marked := by
  cases r with
  | mark d q =>
    intro c p hp
    replace hp : p ∈ upd see d (q :: see d) c := hp
    refine List.mem_append.mpr ?_
    rw [upd] at hp
    split at hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact .inr (.head _)
      · exact .inl (h _ p hp)
    · exact .inl (h _ p hp)
  | spawn d c' m =>
    intro c p hp
    replace hp : p ∈ upd see c' (see d) c := hp
    rw [upd] at hp
    split at hp <;> exact h _ p hp
  | crash | crashWarm => exact fun c p hp => by cases hp
  | restore => exact absurd rfl (hr _)
  | _ => exact h

theorem knownAfter_mem : ∀ {run : Run} {see : Ctx → List Nat} {s : State}, (∀ c, ∀ p ∈ see c, p ∈ s.marked) →
    (∀ r ∈ run, ∀ snap, r ≠ .restore snap) → ∀ c, ∀ p ∈ knownAfter see run c, p ∈ (s.after run).marked
  | [], _, _, h, _ => h
  | r :: rest, see, s, h, hr => knownAfter_mem (run := rest) (see := r.known see) (s := r.apply s)
      (Step.known_mem h (hr r List.mem_cons_self)) fun q hq =>
      hr q (List.mem_cons_of_mem _ hq)

/-- Each context requires only points it knows, where the contexts know `see` before the run. -/
def Knows (see : Ctx → List Nat) (run : Run) : Prop := ∀ i c p, run[i]? = some (.require c p) →
  p ∈ knownAfter see (run.take i) c

theorem Knows.append {rest : Run} (h : Knows see run) (h' : Knows (knownAfter see run) rest) :
    Knows see (run ++ rest) := fun i c p hi => by
  rcases Nat.lt_or_ge i run.length with hl | hl
  · rw [List.getElem?_append_left hl] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hl)]
    exact h i c p hi
  · rw [List.getElem?_append_right hl] at hi
    rw [List.take_append, List.take_of_length_le hl, knownAfter_append]
    exact h' _ c p hi

/-- A run that requires no point. -/
theorem Knows.of_none (h : ∀ r ∈ run, ∀ c p, r ≠ .require c p) : Knows see run := fun _ c p hi =>
  (h _ (List.mem_of_getElem? hi) c p rfl).elim

end Gabbro.Core.Ref
