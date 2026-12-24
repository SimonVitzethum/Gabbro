module

public import Core.Trusted.Proofs.Solo.Next.Goes
public import Core.Trusted.Proofs.Solo.Next.Work

/-
  Progress of a set of executions of B with one program context (`progresses_of`): the context can go on by one event of
  its own until it has ended, and works at most a bounded number of times after the last crash.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem Execution.Extends.after {x y z : Execution} (h : x.Extends y) (h' : y.Extends z) : x.Extends z :=
  ⟨Nat.le_trans h.1 h'.1, h'.2.1.trans h.2.1,
    fun i hi => (h'.2.2.1 i (Nat.lt_of_lt_of_le hi h.1)).trans (h.2.2.1 i hi), fun i j hi hj =>
      have h1 := h'.2.2.2 i j (Nat.lt_of_lt_of_le hi h.1) (Nat.lt_of_lt_of_le hj h.1)
      have h2 := h.2.2.2 i j hi hj
      ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩⟩

theorem Execution.Extends.same (x : Execution) : x.Extends x :=
  ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩

/-- What an event the program context adds is. -/
theorem Ev.Adds.works {e : Ev} (h : e.Adds) : e.ctx = 0 ∧ (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w) := by
  refine ⟨h.ctx_eq.1, ?_⟩
  cases e <;> first | exact .inl rfl | exact h.elim | (cases h; exact .inr ⟨_, _, rfl⟩)

section
variable {E : Execution → Prop} {xs : Nat → Execution}

theorem chain_size (h : ChainB E xs) (n : Nat) : ∀ k, (xs (n + k)).size = (xs n).size + k
  | 0 => rfl
  | k + 1 => ((h (n + k)).2.2).trans (congrArg (· + 1) (chain_size h n k))

theorem chain_extends (h : ChainB E xs) (n : Nat) : ∀ k, (xs n).Extends (xs (n + k))
  | 0 => .same _
  | k + 1 => (chain_extends h n k).after (h (n + k)).2.1

/-- An event of a later execution of a chain is one the chain added. -/
theorem chain_added (h : ChainB E xs) {n m i : Nat} {e : Ev} (hw : ∀ m, (xs m).WellFormed) (hn : n ≤ m)
    (hi : (xs n).size ≤ i) (he : (xs m).event i = some e) : ∃ t, n ≤ t ∧ t < m ∧ i = (xs t).size ∧
      chainEvent xs t = some e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hlt := (hw _).lt_size he
  rw [chain_size h] at hlt
  have hj := Nat.lt_of_add_lt_add_left hlt
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hj
  refine ⟨n + j, Nat.le_add_right _ _, Nat.add_lt_add_left hj n, (chain_size h n j).symm, ?_⟩
  have h1 := (chain_extends h (n + j + 1) l).2.2.1 ((xs n).size + j) (by
    rw [Nat.add_assoc n j 1, chain_size h]; exact Nat.lt_succ_self _)
  rw [show n + j + 1 + l = n + (j + l + 1) by omega] at h1
  rw [chainEvent, chain_size h]
  exact h1.symm.trans he

theorem work_grows {x : Execution} {z n : Nat} : ∀ k, x.work z n ≤ x.work z (n + k)
  | 0 => Nat.le_refl _
  | k + 1 => Nat.le_trans (work_grows k) (Nat.le_add_right _ _)

theorem chain_work (h : ChainB E xs) (z n k : Nat) :
    (xs n).work z (xs n).size ≤ (xs (n + k)).work z (xs (n + k)).size := by
  rw [← work_same (y := xs (n + k)) (chain_extends h n k).2.2.1, chain_size h]
  exact work_grows k

/-- Progress of a set of executions in which context `0` is alone in the program, can go on until it has ended, and
    works at most `B` times after the last crash. -/
theorem progresses_of {code : Code} {hw : Hw} {outside device : Ctx → Bool} {B : Nat}
    (wf : ∀ x, E x → x.WellFormed) (alone : ∀ x, E x → ∀ i c c' d, x.event i ≠ some (.spawn c c' d))
    (free : ∀ x, E x → ∀ i c c' hs s, x.event i ≠ some (.preempt c c' hs s))
    (canon : ∀ x, E x → x.handoff = canonicalHandoff x.event)
    (next : ∀ x, E x → x.NotEnded 0 → ∃ e : Ev, e.Adds ∧ E (x.snoc 0 e))
    (bound : ∀ x, E x → x.NotEnded 0 → ∀ s, (∀ i, s ≤ i → x.event i ≠ some .crash ∧ x.event i ≠ some .crashWarm) →
      x.work s x.size ≤ B) : ProgressesB E code hw outside device := by
  have zero : ∀ {x c}, E x → x.StartedThisStart c → c = 0 := fun hx h =>
    h.elim id fun ⟨i, c0, d, h, _⟩ => (alone _ hx i c0 _ d h).elim
  constructor
  · intro x hx c _ hs y hy _ _ hn
    cases zero hx hs
    refine .inr ?_
    have main : ∀ m w, E w → y.Extends w → (∀ i e, y.size ≤ i → w.event i = some e → e.Adds) → w.NotEnded 0 →
        B < w.work y.size w.size + m → ∃ z, E z ∧ y.Extends z ∧ (∀ i e, y.size ≤ i → z.event i = some e → e.Adds) ∧
          ∃ i shp, y.size ≤ i ∧ z.event i = some (.endCtx 0 shp) := by
      intro m
      induction m with
      | zero =>
        intro w hw h1 h2 h3 h4
        refine absurd (bound w hw h3 y.size fun i hi => ⟨fun h => ?_, fun h => ?_⟩) (Nat.not_le.mpr h4) <;>
          exact (h2 i _ hi h).elim
      | succ m ih =>
        intro w hw h1 h2 h3 h4
        obtain ⟨e, ha, hz⟩ := next w hw h3
        have w' := wf w hw
        have h5 : ∀ i e', y.size ≤ i → (w.snoc 0 e).event i = some e' → e'.Adds := fun i e' hi h => by
          rcases snoc_cases w' h with ⟨-, h⟩ | ⟨-, rfl⟩
          · exact h2 i e' hi h
          · exact ha
        have h6 := h1.after (snoc_extends (c := 0) (e := e) (canon w hw))
        by_cases he : ∃ shp, e = .endCtx 0 shp
        · obtain ⟨shp, rfl⟩ := he
          exact ⟨_, hz, h6, h5, w.size, shp, h1.1, snoc_last⟩
        · refine ih _ hz h6 h5 (fun i shp h => ?_) ?_
          · rcases h with h | ⟨c₀, hs, shp, h⟩
            · rcases snoc_cases w' h with ⟨hi, h⟩ | ⟨-, h⟩
              · obtain ⟨k, h7, h8⟩ := h3 i shp (.inl h)
                have hk : k < w.size := h8.elim w'.lt_size w'.lt_size
                exact ⟨k, h7, by rw [snoc_event hk]; exact h8⟩
              · exact (he ⟨shp, h.symm⟩).elim
            · exact (free _ hz _ _ _ _ _ h).elim
          · refine Nat.lt_of_lt_of_le h4 ?_
            have h7 : (w.snoc 0 e).work y.size (w.size + 1) = w.work y.size w.size + 1 := by
              rw [work_succ h1.1 ⟨e, snoc_last, ha.works⟩, work_same (x := w) fun k hk => snoc_event hk]
            show _ ≤ (w.snoc 0 e).work y.size (w.size + 1) + m
            rw [h7]
            omega
    obtain ⟨z, h1, h2, h3, i, shp, h4, h5⟩ := main (B + 1) y hy (.same y) (fun i e hi h =>
      absurd ((wf y hy).lt_size h) (Nat.not_lt.mpr hi)) hn (by omega)
    refine ⟨z, h1, h2, fun j hj => ⟨fun h => h3 j _ hj h, fun h => h3 j _ hj h, fun _ _ h => h3 j _ hj h,
      fun _ _ _ _ _ h => h3 j _ hj h, fun _ _ _ _ _ _ h => h3 j _ hj h⟩, i, h4, _, h5, rfl, rfl, fun d h h' => ?_⟩
    rcases h' with ⟨_, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
  · intro xs hc hf _ n c _ hs hn
    cases zero (hc n).1 hs
    refine Classical.byContradiction fun no => ?_
    have wfs : ∀ m, (xs m).WellFormed := fun m => wf _ (hc m).1
    have up : ∀ m, n ≤ m → (xs m).NotEnded 0 := fun m hm =>
      Classical.byContradiction fun h => no ⟨m, hm, .inr (.inr (.inl h))⟩
    have calm : ∀ t, n ≤ t → chainEvent xs t ≠ some .crash ∧ chainEvent xs t ≠ some .crashWarm := fun t ht =>
      ⟨fun h => no ⟨t, ht, .inr (.inr (.inr ⟨t, ht, Nat.le_refl _, .inl h⟩))⟩,
        fun h => no ⟨t, ht, .inr (.inr (.inr ⟨t, ht, Nat.le_refl _, .inr h⟩))⟩⟩
    have hf := hf.2 0 (.inl rfl) fun m => ⟨max n m, Nat.le_max_right _ _, by
      obtain ⟨e, ha, hz⟩ := next _ (hc _).1 (up (max n m) (Nat.le_max_left _ _))
      exact ⟨_, e, hz, snoc_extends (canon _ (hc _).1), rfl, snoc_last, ha.works⟩⟩
    have more : ∀ j, ∃ k, j ≤ (xs (n + k)).work (xs n).size (xs (n + k)).size := by
      intro j
      induction j with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ j ih =>
        obtain ⟨k, ih⟩ := ih
        obtain ⟨m, e, h1, h2, h3⟩ := hf (n + k)
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h1
        refine ⟨k + l + 1, ?_⟩
        have h4 := chain_work hc (xs n).size (n + k) l
        have h5 := (hc (n + k + l)).2
        rw [show n + (k + l + 1) = n + k + l + 1 by omega, h5.2, work_succ (by
          rw [Nat.add_assoc n k l, chain_size hc]; exact Nat.le_add_right _ _) ⟨e, h2, h3⟩, work_same h5.1.2.2.1]
        exact Nat.succ_le_succ (Nat.le_trans ih h4)
    obtain ⟨k, hk⟩ := more (B + 1)
    refine absurd (bound _ (hc (n + k)).1 (up _ (Nat.le_add_right _ _)) (xs n).size fun i hi => ⟨fun h => ?_,
      fun h => ?_⟩) (Nat.not_le.mpr hk)
    · obtain ⟨t, h1, -, -, h2⟩ := chain_added hc wfs (Nat.le_add_right _ _) hi h
      exact (calm t h1).1 h2
    · obtain ⟨t, h1, -, -, h2⟩ := chain_added hc wfs (Nat.le_add_right _ _) hi h
      exact (calm t h1).2 h2

end
end Gabbro.Core.Axiomatic
