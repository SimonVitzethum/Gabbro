module

public import Core.Trusted.Proofs.Memory.Litmus.Build

/-
  What a word holds after a crash on machine B. A context stores `1` and then `2`, the machine crashes, and the context
  loads the word twice. No store was made durable, so each may be what the crash left; but B asks this of each load
  alone, and the first may find `2` and the second `1` (`revived_memory`). On machine A the crash leaves one word, and
  two loads with nothing between them find the same (`Ref.written_between`).
-/

public section

namespace Gabbro.Core.Axiomatic.Litmus

open Gabbro.Core.Ref

/-- Two stores, a crash, and two loads that find first the later and then the earlier store. -/
@[expose] def revived (l : Loc) : List Ev :=
  [acc 0 .write l .na 1 none, acc 0 .write l .na 2 none, .crash, acc 0 .read l .na 2 (some 1),
    acc 0 .read l .na 1 (some 0)]

variable {l : Loc} {dur : Option (Nat × Nat)} {img : Nat → Nat}

theorem revived_at {i : Nat} {e : Ev} (h : (run (revived l) dur img).event i = some e) :
    (i = 0 ∧ e = acc 0 .write l .na 1 none) ∨ (i = 1 ∧ e = acc 0 .write l .na 2 none) ∨ (i = 2 ∧ e = .crash) ∨
      (i = 3 ∧ e = acc 0 .read l .na 2 (some 1)) ∨ (i = 4 ∧ e = acc 0 .read l .na 1 (some 0)) := by
  match i, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact .inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩))
  | 3, h => exact .inr (.inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)))
  | 4, h => exact .inr (.inr (.inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)))
  | n + 5, h => cases h

/-- An event that is neither an access nor a crash. -/
@[expose] def apart : Ev → Bool
  | .access .. | .crash => false
  | _ => true

theorem revived_no {i : Nat} {e : Ev} (h : (run (revived l) dur img).event i = some e) (ha : apart e = true) :
    False := by
  rcases revived_at h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases ha

theorem revived_crash {k : Nat} (h : (run (revived l) dur img).event k = some .crash ∨
    (run (revived l) dur img).event k = some .crashWarm) : k = 2 := by
  rcases h with h | h
  · rcases revived_at h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | exact h | cases h
  · exact (revived_no h rfl).elim

/-- An access is one of the four, of the whole word, in plain order. -/
theorem revived_access {i d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hi : (run (revived l) dur img).event i = some (.access h e a d)) : e.loc = l ∧ e.order = .na ∧ e.part = {} ∧
      e.base = none ∧ ((i < 2 ∧ e.kind = .write ∧ e.rf = none ∧ e.value = i + 1) ∨
        (i = 3 ∧ e.kind = .read ∧ e.rf = some 1 ∧ e.value = 2) ∨
        (i = 4 ∧ e.kind = .read ∧ e.rf = some 0 ∧ e.value = 1)) := by
  rcases revived_at hi with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · cases h; exact ⟨rfl, rfl, rfl, rfl, .inl ⟨Nat.succ_pos _, rfl, rfl, rfl⟩⟩
  · cases h; exact ⟨rfl, rfl, rfl, rfl, .inl ⟨Nat.one_lt_two, rfl, rfl, rfl⟩⟩
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · cases h; exact ⟨rfl, rfl, rfl, rfl, .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)⟩

/-- Only the stores update a word. -/
theorem revived_updates {u m : Nat} (h : (run (revived l) dur img).Updates u m) : u < 2 := by
  rcases h with h | h | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, h⟩
  · rcases h with ⟨h, e, a, d, h1, h2, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩
    · rcases (revived_access h1).2.2.2.2 with ⟨h3, -⟩ | ⟨_, h3, -⟩ | ⟨_, h3, -⟩
      · exact h3
      · rw [h3] at h2; cases h2
      · rw [h3] at h2; cases h2
    all_goals exact (revived_no h1 rfl).elim
  · rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, h, -⟩ <;> exact (revived_no h rfl).elim
  all_goals exact (revived_no h rfl).elim

theorem revived_forward {i j : Nat} (h : Hb (run (revived l) dur img) i j) : i < j := run_forward h

/-- What a load names may be what the crash left. -/
theorem revived_survives {w j : Nat} (hw : w < 2) : (run (revived l) dur img).Survives w l j := fun k hk _ _ => by
  cases revived_crash hk
  refine .inr (.inr (.inr (.inr (.inr (.inl ⟨?_, fun m hm h1 h2 => ?_⟩)))))
  · match w, hw with
    | 0, _ => exact .inl ⟨_, _, _, _, rfl, rfl, rfl⟩
    | 1, _ => exact .inl ⟨_, _, _, _, rfl, rfl, rfl⟩
  · cases revived_crash hm
    exact Nat.lt_irrefl _ (revived_forward h2)

/-- No store is certain to be what it left. -/
theorem revived_unsure {u j : Nat} (hu : u < 2) (hj : 2 < j) (hj' : j < 5) :
    ¬ (run (revived l) dur img).SurelySurvives u l j := fun h => by
  have W : (run (revived l) dur img).WellFormed := list_wellFormed _ _
  have hc : (run (revived l) dur img).event 2 = some .crash := rfl
  obtain ⟨_, _, _, h1, -⟩ := h 2 (.inl hc) (W.crashIn _ _ (.inl hc) hu)
    (W.crashOut _ _ (.inl hc) (Option.isSome_iff_exists.mp ((W.domain j).mpr hj')) hj)
  exact revived_no h1 rfl

theorem revived_coherent (j : Nat) (h : Handle) (e : Event) (a : Option Nat) (d w : Nat)
    (hj : (run (revived l) dur img).event j = some (.access h e a d)) (hw : e.rf = some w) :
    (run (revived l) dur img).Survives w e.loc j ∧ ∀ u, (run (revived l) dur img).Updates u e.loc →
      (run (revived l) dur img).Meets u e.part → Hb (run (revived l) dur img) w u → Hb (run (revived l) dur img) u j →
        ¬ (run (revived l) dur img).SurelySurvives u e.loc j := by
  obtain ⟨h1, -, -, -, h2⟩ := revived_access hj
  rw [h1]
  rcases h2 with ⟨-, -, h3, -⟩ | ⟨rfl, -, h3, -⟩ | ⟨rfl, -, h3, -⟩
  · cases h3.symm.trans hw
  · cases h3.symm.trans hw
    exact ⟨revived_survives Nat.one_lt_two, fun u hu _ _ _ =>
      revived_unsure (revived_updates hu) (Nat.lt_succ_self _) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))⟩
  · cases h3.symm.trans hw
    exact ⟨revived_survives Nat.two_pos, fun u hu _ _ _ =>
      revived_unsure (revived_updates hu) (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) (Nat.lt_succ_self _)⟩

theorem revived_named {j d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hj : (run (revived l) dur img).event j = some (.access h e a d)) (hk : e.kind ≠ .write) : e.rf ≠ none := by
  rcases (revived_access hj).2.2.2.2 with ⟨-, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩
  · exact (hk h3).elim
  · rw [h3]; nofun
  · rw [h3]; nofun

theorem revived_plain {j d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (hj : (run (revived l) dur img).event j = some (.access h e a d)) : e.order ≠ .sc ∧ e.kind ≠ .rmw := by
  obtain ⟨-, h1, -, -, h2⟩ := revived_access hj
  refine ⟨by rw [h1]; nofun, ?_⟩
  rcases h2 with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ <;> · rw [h2]; nofun

theorem revived_parts : (run (revived l) dur img).PartsInLine := partsInLine_whole fun _ _ _ _ _ hj =>
  ⟨(revived_access hj).2.2.1, (revived_access hj).2.2.2.1⟩

theorem revived_runtime : Runtime (run (revived l) dur img) where
  disjoint := by
    refine ⟨fun a b s g o l k p h => ?_, fun a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => ?_⟩ <;>
      rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> exact (revived_no h rfl).elim
  freshGen := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => (revived_no h rfl).elim
  readsFrom := fun j h e a d i hj hw => by
    obtain ⟨h1, -, h2, -, h3⟩ := revived_access hj
    rcases h3 with ⟨-, -, h3, -⟩ | ⟨rfl, -, h3, h4⟩ | ⟨rfl, -, h3, h4⟩
    · cases h3.symm.trans hw
    · cases h3.symm.trans hw
      exact .inl ⟨_, _, _, _, rfl, rfl, h1.symm, by rw [h2]; rfl, Nat.lt_of_sub_eq_succ rfl,
        fun h => Nat.lt_asymm (revived_forward h) (Nat.lt_of_sub_eq_succ rfl), fun _ => by
          rw [h2, Bytes.keep_whole, h4]⟩
    · cases h3.symm.trans hw
      exact .inl ⟨_, _, _, _, rfl, rfl, h1.symm, by rw [h2]; rfl, Nat.succ_pos _,
        fun h => absurd (revived_forward h) (Nat.not_lt_zero _), fun _ => by rw [h2, Bytes.keep_whole, h4]⟩
  coherent := revived_coherent
  lockExclusive := fun _ _ _ _ _ _ _ h => (revived_no h rfl).elim
  fresh := fun _ _ _ _ _ hj hk hn => (revived_named hj hk hn).elim
  crashTotal := fun k i hk hi hne => by
    have W : (run (revived l) dur img).WellFormed := list_wellFormed _ _
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact .inl (W.crashIn _ _ hk h)
    · exact .inr (W.crashOut _ _ hk (Option.isSome_iff_exists.mp ((W.domain i).mpr hi)) h)
  waitsOrdered := fun _ _ _ _ _ h => (revived_no h rfl).elim
  lockFifo := fun _ _ _ _ _ _ _ h => (revived_no h rfl).elim
  scOrder := ⟨(· < ·), Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun _ _ _ _ => Nat.lt_or_gt_of_ne,
    fun _ _ _ _ => revived_forward, fun _ _ _ _ _ _ _ hj ho => ((revived_plain hj).1 ho).elim,
    fun _ _ _ _ _ _ hj ho => ((revived_plain hj).1 ho).elim⟩
  rmwAtomic := fun _ _ _ _ _ _ _ _ _ _ hi _ k₁ => ((revived_plain hi).2 k₁).elim
  joinEnded := fun _ _ _ h => (revived_no h rfl).elim
  waitBeforeAcquire := fun _ _ _ _ h => (revived_no h rfl).elim
  waitOnce := fun _ _ _ _ h => (revived_no h rfl).elim
  partsInLine := revived_parts

/-- **Machine B allows it: after one crash two loads of a word, one after the other, find first `2` and then `1`.** -/
theorem revived_memory : Memory (run (revived l) dur img) :=
  ⟨list_wellFormed _ _, revived_runtime, ⟨fun _ _ _ _ _ hj hk hn =>
    (revived_named hj (by rw [hk]; nofun) hn).elim, revived_coherent, revived_parts⟩, fun _ =>
    ⟨(· < ·), Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun _ _ _ _ => Nat.lt_or_gt_of_ne,
      fun _ _ _ _ => revived_forward, fun _ _ _ _ _ _ _ hj ho => ((revived_plain hj).1 ho).elim,
      fun _ _ _ _ _ _ hj ho => ((revived_plain hj).1 ho).elim⟩⟩

end Gabbro.Core.Axiomatic.Litmus
