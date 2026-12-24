module

public import Core.Lang.M0a.Proofs.A.Life

/-
  What a lock orders: who gives it back comes before who takes it next. So the uses of one cell are ordered whenever
    each
  is of the context that owns the cell then: its maker, or who holds the lock whose place it is.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {outside : Ctx → Bool} {cs qs : List Nat} {init : State} {run : Ref.Run} {i j n : Nat} {a b r : Step} {l :
    Lock}

theorem crash_after (hf : run[j]? = some .crash) (hi : run[i]? = some r) (h : i < j) : StepHb run i j :=
  .sync ⟨h, .inr (.inr (.inr (.inl ⟨⟨r, hi⟩, .inl hf⟩)))⟩

theorem crash_before (hf : run[i]? = some .crash) (hi : run[j]? = some r) (h : i < j) : StepHb run i j :=
  .sync ⟨h, .inr (.inr (.inr (.inr (.inl ⟨.inl hf, r, hi⟩))))⟩

/-- What a step does to a lock: it is taken while it is free, given back by its holder, forgotten in a crash, or left
    alone. -/
theorem Mild.lock {s : State} (hm : Mild outside cs qs s r) (l : Lock) :
    (∃ c n, r = .lockAcquire c l n ∧ s.locks l = none ∧ (r.apply s).locks l = some (c, n)) ∨
      (∃ c n, r = .lockRelease c l ∧ s.locks l = some (c, n) ∧ (r.apply s).locks l = none) ∨ r = .crash ∨
        (r.apply s).locks l = s.locks l ∧ (∀ c, r ≠ .lockRelease c l) ∧ ∀ c n, r ≠ .lockAcquire c l n := by
  cases r with
  | lockAcquire c k n =>
    by_cases hk : k = l
    · subst hk
      exact .inl ⟨c, n, rfl, hm.2.2.1, if_pos rfl⟩
    · exact .inr (.inr (.inr ⟨if_neg fun h => hk h.symm, nofun, fun _ _ h => by cases h; exact hk rfl⟩))
  | lockRelease c k =>
    by_cases hk : k = l
    · subst hk
      obtain ⟨n, h⟩ := hm.2
      exact .inr (.inl ⟨c, n, rfl, h, if_pos ⟨rfl, by rw [h]; rfl⟩⟩)
    · exact .inr (.inr (.inr ⟨if_neg fun h => hk h.1.symm, fun _ h => by cases h; exact hk rfl, nofun⟩))
  | crash => exact .inr (.inr (.inl rfl))
  | alloc | access | free | send | ask | grant | share | endCtx | clause | recv | allocFail | tick | touch | flushDev
  | writeBack | spec | noise | clockJump | spawn | spawnFail | join | mark | require | lockWait =>
    exact .inr (.inr (.inr ⟨rfl, nofun, nofun⟩))
  | _ => exact hm.elim

/-- How lock `l` came from the step `i` of context `c` to where it is after `n` steps. -/
def Passed (run : Ref.Run) (l : Lock) (c : Ctx) (i n : Nat) : Option (Ctx × Nat) → Prop
  | none => ∃ k d, k < n ∧ (i = k ∨ StepHb run i k) ∧ run[k]? = some (.lockRelease d l) ∧
      ∀ m, k < m → m < n → ∀ e q, run[m]? ≠ some (.lockRelease e l) ∧ run[m]? ≠ some (.lockAcquire e l q)
  | some h => h.1 = c ∨ ∃ k q, k < n ∧ StepHb run i k ∧ run[k]? = some (.lockAcquire h.1 l q)

/-- What the holder of a lock does comes before what a later holder does. -/
theorem Mildly.handover (h : Mildly outside cs qs init run) (hi : run[i]? = some a) (hj : run[j]? = some b)
    (hij : i < j) (ha : a.ofHw = false) (hb : b.ofHw = false) {q q' : Nat}
    (h1 : (init.after (run.take i)).locks l = some (a.ctx, q))
    (h2 : (init.after (run.take j)).locks l = some (b.ctx, q')) : StepHb run i j := by
  have key : ∀ n, i ≤ n → n ≤ j → (∃ k, i < k ∧ k < n ∧ run[k]? = some .crash) ∨
      Passed run l a.ctx i n ((init.after (run.take n)).locks l) := by
    intro n hn
    induction hn with
    | refl => exact fun _ => .inr (by rw [h1]; exact .inl rfl)
    | @step n hn ih =>
      intro hnj
      obtain ⟨r, hr⟩ : ∃ r, run[n]? = some r :=
        ⟨_, List.getElem?_eq_getElem (Nat.lt_trans hnj (List.getElem?_eq_some_iff.mp hj).1)⟩
      rcases ih (Nat.le_of_lt hnj) with ⟨k, g1, g2, g3⟩ | ih
      · exact .inl ⟨k, g1, Nat.lt_succ_of_lt g2, g3⟩
      rw [Nat.succ_eq_add_one, ← after_take_succ hr]
      rcases (h.steps n r hr).lock l with ⟨c, m, rfl, g1, g2⟩ | ⟨c, m, rfl, g1, g2⟩ | rfl | ⟨g1, g2, g3⟩
      · rw [g1] at ih
        obtain ⟨k, d, g3, g4, g5, g6⟩ := ih
        rw [g2]
        have g7 : StepHb run k n := .sync ⟨g3, .inl ⟨d, c, l, m, g5, hr, fun m h7 h8 e q => g6 m h7 h8 e q⟩⟩
        exact .inr (.inr ⟨n, m, Nat.lt_succ_self n, g4.elim (fun g4 => g4 ▸ g7) (·.trans g7), hr⟩)
      · rw [g1] at ih
        rw [g2]
        refine .inr ⟨n, c, Nat.lt_succ_self n, ?_, hr, fun m h7 h8 =>
          absurd (Nat.lt_of_lt_of_le h7 (Nat.le_of_lt_succ h8)) (Nat.lt_irrefl _)⟩
        rcases ih with ih | ⟨k, _, g3, g4, g5⟩
        · rcases Nat.lt_or_eq_of_le hn with hn | hn
          · exact .inr (.po hn hi hr ih.symm ha rfl)
          · exact .inl hn
        · exact .inr (g4.trans (.po g3 g5 hr rfl rfl rfl))
      · rcases Nat.lt_or_eq_of_le hn with hn | hn
        · exact .inl ⟨n, hn, Nat.lt_succ_self n, hr⟩
        · subst hn
          rw [hi] at hr
          cases hr
          cases ha
      · rw [g1]
        refine .inr ?_
        generalize (init.after (run.take n)).locks l = o at ih
        cases o with
        | none =>
          obtain ⟨k, d, g4, g5, g6, g7⟩ := ih
          refine ⟨k, d, Nat.lt_succ_of_lt g4, g5, g6, fun m h7 h8 e q => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h8) with h8 | rfl
          · exact g7 m h7 h8 e q
          · rw [hr]
            exact ⟨fun h => g2 e (Option.some.inj h), fun h => g3 e q (Option.some.inj h)⟩
        | some o =>
          exact ih.imp_right fun ⟨k, q, g4, g5⟩ => ⟨k, q, Nat.lt_succ_of_lt g4, g5⟩
  rcases key j (Nat.le_of_lt hij) (Nat.le_refl j) with ⟨k, g1, g2, g3⟩ | g
  · exact (crash_after g3 hi g1).trans (crash_before g3 hj g2)
  · rw [h2] at g
    rcases g with g | ⟨k, q, g1, g2, g3⟩
    · exact .po hij hi hj g.symm ha hb
    · exact g2.trans (.po g1 g3 hj rfl rfl hb)

/-- Two contexts that own one cell, each when it does its step, are ordered. -/
theorem Mildly.owners (h : Mildly outside cs qs init run) (hi : run[i]? = some a) (hj : run[j]? = some b) (hij : i < j)
    (ha : a.ofHw = false) (hb : b.ofHw = false) {d : Loc} {x : Ref.Cell}
    (hx : (init.after (run.take i)).cells d = some x) (h1 : owner (init.after (run.take i)) d x = .ctx a.ctx)
    (h2 : owner (init.after (run.take j)) d x = .ctx b.ctx) : StepHb run i j := by
  obtain ⟨_, _, _, h3⟩ := h.lasts hx (Nat.le_of_lt hij)
  have h3 := h3 _ (Nat.le_refl _)
  have h4 : lockOf (init.after (run.take j)) d x = lockOf (init.after (run.take i)) d x := lockOf_eq h3
  rcases owner_ctx h1 with ⟨g1, g2⟩ | ⟨l, r, g1, g2⟩ <;> rcases owner_ctx h2 with ⟨g3, g4⟩ | ⟨k, r', g3, g4⟩
  · exact .po hij hi hj (g2.symm.trans (h3.symm.trans g4)) ha hb
  · rw [h4, g1] at g3
    cases g3
  · rw [h4, g1] at g3
    cases g3
  · rw [h4, g1] at g3
    cases g3
    exact h.handover hi hj hij ha hb g2 g4

end Gabbro.Core.Lang.M0a
