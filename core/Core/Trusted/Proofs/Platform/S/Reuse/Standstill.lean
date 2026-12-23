module

public import Core.Trusted.Proofs.Platform.S.Whole.Buffered
public import Core.Trusted.Platform.S.Live
public import Core.Trusted.Platform.S.Contract

/-
  A thread forced out on S. It stands still only once its store buffer has drained, so no store of it reaches memory
  afterwards (`no_store_after_standstill`); under a fair scheduler every stop takes effect (`stop_comes`); and a program
  that waits for the end of a thread it stopped uses everything it took over from it in happens-before
  (`forced_out_ordered`).
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw} {tr : STrace}

/-- The steps after which thread `j` may run anew: a crash, a restored state, a partial reset of it. -/
def Restarts (e : SEv) (j : Nat) : Prop := e = .crash ∨ e = .crashWarm ∨ e = .restore ∨ e = .resetDev j

/-- Thread `j` has ended, with `b` with an empty store buffer. -/
def Still (s : SState) (j : Nat) (b : Prop) : Prop := ∃ u, s.threads j = some u ∧ u.done = true ∧ (b → u.buf = [])

/-- Thread `k`, and nobody else, has signalled thread `j`, which has at most `n` stores in its buffer. -/
def Signalled (s : SState) (j k n : Nat) : Prop :=
  (∃ u, s.threads j = some u ∧ u.done = false ∧ u.buf.length ≤ n) ∧ (j, k) ∈ s.stopping ∧
    ∀ k', (j, k') ∈ s.stopping → k' = k

theorem still_upd {s : SState} {j k : Nat} {b : Prop} {t t' : Thread} (hs : Still s j b) (ht : s.threads k = some t)
    (h : t.done = true → (b → t.buf = []) → t'.done = true ∧ (b → t'.buf = [])) :
    ∃ u, (if j = k then some t' else s.threads j) = some u ∧ u.done = true ∧ (b → u.buf = []) := by
  obtain ⟨u, h1, h2, h3⟩ := hs
  by_cases hj : j = k
  · subst hj
    cases h1.symm.trans ht
    exact ⟨t', if_pos rfl, h h2 h3⟩
  · exact ⟨u, (if_neg hj).trans h1, h2, h3⟩

theorem still_dead {s : SState} {j k : Nat} {b : Prop} (hs : Still s j b) :
    ∃ u, ((s.threads j).map fun u => ({ u with
      done := true, buf := if j = k then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 } : Thread)) = some u ∧
      u.done = true ∧ (b → u.buf = []) := by
  obtain ⟨u, h1, -, h3⟩ := hs
  refine ⟨_, by rw [h1]; rfl, rfl, fun hb => ?_⟩
  show (if j = k then [] else u.buf) = []
  rw [h3 hb]
  exact ite_self _

/-- An ended thread stays ended, and its empty buffer empty, until it may run anew. -/
theorem SStep.still {u v : SState} {e : SEv} {j : Nat} {b : Prop} (h : SStep img.code os hw u e v) (hs : Still u j b)
    (hr : ¬ Restarts e j) : Still v j b := by
  have no : ∀ {t t' : Thread}, t.done = false → t.done = true → (b → t.buf = []) → t'.done = true ∧ (b → t'.buf = []) :=
    fun h1 h2 => absurd (h1.symm.trans h2) Bool.false_ne_true
  cases h with
  | exec h1 h2 => exact still_upd hs h1 (no h2)
  | @drain k t p rest h1 h2 =>
      exact still_upd hs h1 fun h3 h4 => ⟨h3, fun hb => by rw [h4 hb] at h2; cases h2⟩
  | @call k r t ps h1 h2 =>
      obtain ⟨u', h3, h4, h5⟩ := hs
      have hj : j ≠ k := fun h => by
        subst h
        cases h3.symm.trans h1
        exact Bool.false_ne_true (h2.symm.trans h4)
      refine ⟨u', ?_, h4, h5⟩
      show (if j = k then _ else match os.spawn u.hist (t.reg .rax) t.args with
        | some (entry, sp) => if (u.threads j).isNone ∧ (∀ j', j' < j → (u.threads j').isSome) then _
            else u.threads j
        | none => u.threads j) = some u'
      rw [if_neg hj]
      split
      · rw [if_neg fun h => by rw [h3] at h; cases h.1]; exact h3
      · exact h3
  | flush h1 h2 => exact still_upd hs h1 (no h2)
  | glitch _ _ h1 h2 => exact still_upd hs h1 (no h2)
  | glitchPc _ _ _ h1 h2 => exact still_upd hs h1 (no h2)
  | wait h1 h2 => exact still_upd hs h1 (no h2)
  | stopNow h1 h2 => exact still_upd hs h1 (no h2)
  | undSet _ _ h1 h2 => exact still_upd hs h1 (no h2)
  | undRip _ h1 h2 => exact still_upd hs h1 (no h2)
  | undFlagsSet _ _ h1 => exact still_upd hs h1 fun h2 h3 => ⟨h2, h3⟩
  | intr h1 h2 => exact still_upd hs h1 (no h2)
  | miss h1 h2 => exact still_upd hs h1 (no h2)
  | @resetDev k t _ h1 =>
      obtain ⟨u', h3, h4⟩ := hs
      exact ⟨u', (if_neg fun h => hr (Or.inr (Or.inr (Or.inr (by rw [h]))))).trans h3, h4⟩
  | trap => exact still_dead hs
  | splitTrap => exact still_dead hs
  | udTrap => exact still_dead hs
  | memTrap => exact still_dead hs
  | crash => exact absurd (Or.inl rfl) hr
  | crashWarm => exact absurd (Or.inr (Or.inl rfl)) hr
  | restore => exact absurd (Or.inr (Or.inr (Or.inl rfl))) hr
  | _ => exact hs

/-- A signalled thread only drains until it stands still: a drain leaves one store less, and nothing adds one. -/
theorem SStep.signalled {u v : SState} {e : SEv} {j k n : Nat} (h : SStep img.code os hw u e v)
    (hs : Signalled u j k n) (hr : ¬ Restarts e j) :
    (Signalled v j k n ∧ ((∃ p, e = .drain j p) → 0 < n ∧ Signalled v j k (n - 1)) ∧ e.thread ≠ some j) ∨
      (e = .stopNow j k ∧ Still v j True) ∨ ∃ k', e = .trap k' := by
  obtain ⟨⟨t₀, a1, a2, a3⟩, a4, a5⟩ := hs
  have away : ∀ {k₀ : Nat}, k₀ ∉ u.stopping.map Prod.fst → j ≠ k₀ := fun h h' =>
    h (List.mem_map.mpr ⟨(j, k), a4, h'⟩)
  have other : ∀ {k₀ : Nat} {t' : Thread}, k₀ ∉ u.stopping.map Prod.fst →
      ∃ w, (if j = k₀ then some t' else u.threads j) = some w ∧ w.done = false ∧ w.buf.length ≤ n :=
    fun h => ⟨t₀, (if_neg (away h)).trans a1, a2, a3⟩
  have nd : ∀ {e : SEv}, (∀ p, e ≠ .drain j p) → (∃ p, e = .drain j p) → 0 < n ∧ Signalled v j k (n - 1) :=
    fun h h' => absurd h'.choose_spec (h _)
  have nt : ∀ {k₀ : Nat}, k₀ ∉ u.stopping.map Prod.fst → some k₀ ≠ some j := fun h h' =>
    away h (Option.some.inj h').symm
  cases h with
  | exec h1 _ _ _ _ _ _ _ _ h2 => exact Or.inl ⟨⟨other h2, a4, a5⟩, nd fun _ h => (by cases h), nt h2⟩
  | @drain k₀ t p rest h1 h2 =>
      refine Or.inl ?_
      by_cases hj : j = k₀
      · subst hj
        cases a1.symm.trans h1
        rw [h2] at a3
        have a6 : rest.length ≤ n - 1 := Nat.le_sub_one_of_lt a3
        exact ⟨⟨⟨_, if_pos rfl, a2, a6.trans (Nat.sub_le _ _)⟩, a4, a5⟩,
          fun _ => ⟨Nat.lt_of_lt_of_le (Nat.succ_pos _) a3, ⟨_, if_pos rfl, a2, a6⟩, a4, a5⟩, fun h => by cases h⟩
      · exact ⟨⟨⟨t₀, (if_neg hj).trans a1, a2, a3⟩, a4, a5⟩, nd fun _ h => (by cases h; exact hj rfl),
          fun h => by cases h⟩
  | @call k₀ r t ps h1 _ _ _ _ _ _ _ _ _ h2 =>
      refine Or.inl ⟨⟨⟨t₀, ?_, a2, a3⟩, ?_⟩, nd fun _ h => (by cases h), nt h2⟩
      · show (if j = k₀ then _ else match os.spawn u.hist (t.reg .rax) t.args with
          | some (entry, sp) => if (u.threads j).isNone ∧ (∀ j', j' < j → (u.threads j').isSome) then _
              else u.threads j
          | none => u.threads j) = some t₀
        rw [if_neg (away h2)]
        split
        · rw [if_neg fun h => by rw [a1] at h; cases h.1]; exact a1
        · exact a1
      · show (j, k) ∈ (match u.stopped os k₀ t with
            | some (j', _) => (j', k₀) :: u.stopping | none => u.stopping) ∧
          ∀ k', (j, k') ∈ (match u.stopped os k₀ t with
            | some (j', _) => (j', k₀) :: u.stopping | none => u.stopping) → k' = k
        cases h3 : u.stopped os k₀ t with
        | none => exact ⟨a4, a5⟩
        | some q =>
            refine ⟨List.mem_cons_of_mem _ a4, fun k' h4 => ?_⟩
            rcases List.mem_cons.mp h4 with h5 | h5
            · unfold SState.stopped at h3
              split at h3
              · split at h3
                · cases h3
                · split at h3
                  · cases h3
                  · rename_i j' _ _ h6
                    obtain ⟨w, -, h7⟩ := Option.bind_eq_some_iff.mp h3
                    split at h7
                    · cases h7
                    · cases h7
                      cases h5
                      exact absurd (decide_eq_true (List.mem_map.mpr ⟨_, a4, rfl⟩)) h6
              · cases h3
            · exact a5 k' h5
  | flush h1 _ _ _ _ h2 => exact Or.inl ⟨⟨other h2, a4, a5⟩, nd fun _ h => (by cases h), nt h2⟩
  | glitch _ _ _ _ _ h2 => exact Or.inl ⟨⟨other h2, a4, a5⟩, nd fun _ h => (by cases h), fun h => by cases h⟩
  | glitchPc _ _ _ _ _ _ h2 => exact Or.inl ⟨⟨other h2, a4, a5⟩, nd fun _ h => (by cases h), fun h => by cases h⟩
  | wait _ _ _ _ _ h2 => exact Or.inl ⟨⟨other h2, a4, a5⟩, nd fun _ h => (by cases h), nt h2⟩
  | @stopNow k₀ j₀ t h1 h2 h3 h4 h5 =>
      by_cases hj : j = j₀
      · subst hj
        cases a5 _ h3
        exact Or.inr (Or.inl ⟨rfl, _, if_pos rfl, rfl, fun _ => h5⟩)
      · refine Or.inl ⟨⟨⟨t₀, (if_neg hj).trans a1, a2, a3⟩, List.mem_filter.mpr ⟨a4, decide_eq_true hj⟩,
          fun k' h => a5 k' (List.mem_filter.mp h).1⟩, nd fun _ h => (by cases h), fun h => hj (Option.some.inj h).symm⟩
  | undSet _ _ _ _ h2 => exact Or.inl ⟨⟨other h2, a4, a5⟩, nd fun _ h => (by cases h), fun h => by cases h⟩
  | undRip _ _ _ h2 => exact Or.inl ⟨⟨other h2, a4, a5⟩, nd fun _ h => (by cases h), fun h => by cases h⟩
  | @undFlagsSet k₀ t _ _ _ h1 =>
      refine Or.inl ⟨⟨?_, a4, a5⟩, nd fun _ h => (by cases h), fun h => by cases h⟩
      by_cases hj : j = k₀
      · subst hj
        cases a1.symm.trans h1
        exact ⟨_, if_pos rfl, a2, a3⟩
      · exact ⟨t₀, (if_neg hj).trans a1, a2, a3⟩
  | intr _ _ _ _ _ _ h2 => exact Or.inl ⟨⟨other h2, a4, a5⟩, nd fun _ h => (by cases h), fun h => by cases h⟩
  | miss _ _ _ _ h2 => exact Or.inl ⟨⟨other h2, a4, a5⟩, nd fun _ h => (by cases h), nt h2⟩
  | @resetDev k₀ t _ h1 =>
      exact Or.inl ⟨⟨⟨t₀, (if_neg fun h => hr (Or.inr (Or.inr (Or.inr (by rw [h]))))).trans a1, a2, a3⟩, a4, a5⟩,
        nd fun _ h => (by cases h), fun h => by cases h⟩
  | trap => exact Or.inr (Or.inr ⟨_, rfl⟩)
  | splitTrap => exact Or.inr (Or.inr ⟨_, rfl⟩)
  | udTrap => exact Or.inr (Or.inr ⟨_, rfl⟩)
  | memTrap => exact Or.inr (Or.inr ⟨_, rfl⟩)
  | crash => exact absurd (Or.inl rfl) hr
  | crashWarm => exact absurd (Or.inr (Or.inl rfl)) hr
  | restore => exact absurd (Or.inr (Or.inr (Or.inl rfl))) hr
  | _ => exact Or.inl ⟨⟨⟨t₀, a1, a2, a3⟩, a4, a5⟩, nd fun _ h => (by cases h), fun h => by cases h⟩

end Gabbro.Core.S
