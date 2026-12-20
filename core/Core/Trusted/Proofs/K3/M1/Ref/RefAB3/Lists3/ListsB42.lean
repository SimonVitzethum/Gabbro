module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists3.ListsB41
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The happens-before key facts for the race execution:
  from any index before the erasure at `13`, happens-before reaches
  past it only from the spawn at `7` or earlier; in particular the
  store at `10` and the erasure at `13` are unordered.
-/

/-- The only spawn of the race execution stands at `7`,
    spawning context `1` into domain `0`. -/
theorem raceB14_spawn {i c₀ c d : Nat} (h : evsRaceB14[i]? = some (.spawn c₀ c d)) :
    i = 9 ∧ c₀ = 0 ∧ c = 1 ∧ d = 0 := by
  have hc := evsRaceB14_cases h
  rcases hc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
    ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
    ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
    ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [allocEv16, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [spawnEvB11, Ev.spawn.injEq] at hcase
    obtain ⟨rfl, rfl, rfl⟩ := hcase
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [storeEvB14C0, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [storeEvB14, reduceCtorEq] at hcase
  · simp only [tickEvB11, reduceCtorEq] at hcase
  · simp only [touchEvB11, reduceCtorEq] at hcase

/-- Context `1` is in its starting domain `0` at the erasure. -/
theorem raceB14_dom1_13 : xRaceB14.DomainAt 1 15 0 := by
  refine Or.inr ⟨fun s d' _ hs => (raceB14_no_switch hs).elim,
    Or.inl ⟨9, 0, rfl, ?_, ?_⟩⟩
  · exact Hb.sw (Or.inr (Or.inr (Or.inl
      ⟨0, 1, 0, storeEvB14, by omega, rfl, rfl, rfl, rfl⟩)))
  · intro t c₁ d' ht h1 _
    obtain ⟨rfl, -, -, -⟩ := raceB14_spawn ht
    exact absurd (ofList_wellFormed_any.hbForward 9 9 h1) (Nat.lt_irrefl 9)

/-- Happens-before bound for the race execution: from an
    index before `13`, reaching at or past `13` starts at or before
    the spawn at `7`. -/
theorem hbRaceB14_bound : ∀ {i j : Nat}, Hb xRaceB14 i j → i < 15 →
    j < 15 ∨ i ≤ 9 := by
  intro i j h
  induction h with
  | po hpo =>
    intro hi
    obtain ⟨-, a, b, hai, hbj, hctx, -, -⟩ := hpo
    have hjc := evsRaceB14_cases hbj
    rcases hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · have ha1 : a.ctx = 1 := hctx
      have hic := evsRaceB14_cases hai
      rcases hic with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · exact absurd hi (by omega)
      · exact absurd hi (by omega)
      · exact absurd hi (by omega)
    · have ha1 : a.ctx = 1 := hctx
      have hic := evsRaceB14_cases hai
      rcases hic with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · exact absurd hi (by omega)
      · exact absurd hi (by omega)
      · exact absurd hi (by omega)
    · have ha1 : a.ctx = 1 := hctx
      have hic := evsRaceB14_cases hai
      rcases hic with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · change (0 : Nat) = 1 at ha1
        cases ha1
      · exact absurd hi (by omega)
      · exact absurd hi (by omega)
      · exact absurd hi (by omega)
  | sw hsw =>
    intro hi
    rcases hsw with h | h | h | h | h | h | h | h | h | h
    · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, -, evj, -, -, -, hrf, -, -⟩ := h
      have hjc := evsRaceB14_cases evj
      rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [allocEv16, reduceCtorEq] at hcase
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [spawnEvB11, reduceCtorEq] at hcase
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · exact Or.inl (by omega)
      · simp only [tickEvN, reduceCtorEq] at hcase
      · simp only [touchEvN, reduceCtorEq] at hcase
      · simp only [storeEvB14, Ev.access.injEq] at hcase
        obtain ⟨-, rfl, -, -⟩ := hcase
        change (none : Option Nat) = some _ at hrf
        cases hrf
      · simp only [tickEvB11, reduceCtorEq] at hcase
      · simp only [touchEvB11, reduceCtorEq] at hcase
    · obtain ⟨-, hh⟩ := h
      rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh
      · obtain ⟨c, c', l, rank, evi, -, -⟩ := hh
        have hic := evsRaceB14_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨c, c', p, evi, -⟩ := hh
        have hic := evsRaceB14_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨c, d, hh', a, shp, e, evi, -, -⟩ := hh
        have hic := evsRaceB14_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨⟨e, -⟩, evj⟩ := hh
        have hjc := evsRaceB14_cases evj
        rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨c, d, hh', shp, e, evi, -, -⟩ := hh
        have hic := evsRaceB14_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨c, hh', d, sz, a, shf, c2, b, s, g, o, l, kd, p, du, ly, evi, -, -, -, -⟩ := hh
        have hic := evsRaceB14_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨c, q, m, evi, -, -⟩ := hh
        have hic := evsRaceB14_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨evi, evj, -⟩ := hh
        exact (raceB14_no_crash evi).elim
      · obtain ⟨c, c', l, evi, -⟩ := hh
        exact (raceB14_no_lockWait evi).elim
    · obtain ⟨c, c', d, e, -, evi, -, -, -⟩ := h
      have hic := evsRaceB14_cases evi
      rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        first
          | exact Or.inr (by omega)
          | simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11,
              tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨c, c', -, evj, -⟩ := h
      have hjc := evsRaceB14_cases evj
      rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11,
          tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨-, hpre⟩ := h
      rcases hpre with hpre | hpre2
      · obtain ⟨c, c', hs, e, evj, evi, hor⟩ := hpre
        rcases hor with hor | hor | hor
        · have hjc := evsRaceB14_cases evj
          rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
            simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11,
              tickEvN, touchEvN, reduceCtorEq] at hcase
        · obtain ⟨c₁, hh', a, shp, rfl⟩ := hor
          have hic := evsRaceB14_cases evi
          rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
            simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11,
              tickEvN, touchEvN, reduceCtorEq] at hcase
        · obtain ⟨c₁, hh', shp, rfl⟩ := hor
          have hic := evsRaceB14_cases evi
          rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
            simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11,
              tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨c, c', hs, c'', evi, -⟩ := hpre2
        have hic := evsRaceB14_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨h1, e1, a1, d1, c, h2, -, evj, -, -, -, -⟩ := h
      have hjc := evsRaceB14_cases evj
      rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨h1, e1, c, h2, -, evj, -, -, -, -⟩ := h
      have hjc := evsRaceB14_cases evj
      rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨hh1, cg, ddg, ag, shpg, cg', h2, -, evj, -, -, -, -, -, -⟩ := h
      have hjc := evsRaceB14_cases evj
      rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨hh1, csh, ddsh, shpsh, csh', h2, -, evj, -, -, -, -, -⟩ := h
      have hjc := evsRaceB14_cases evj
      rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨hh1, e1, l, hnew, hdrain⟩ := h
      have hjc := evsRaceB14_cases hdrain
      rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        simp only [allocEv16, spawnEvB11, storeEvB14C0, storeEvB14, tickEvB11, touchEvB11, tickEvN, touchEvN, reduceCtorEq] at hcase
  | trans h1 h2 ih1 ih2 =>
    intro hi
    rcases ih1 hi with hk | hi7
    · rcases ih2 hk with hj | hk7
      · exact Or.inl hj
      · have hik : _ < _ := ofList_wellFormed_any.hbForward _ _ h1
        exact Or.inr (by omega)
    · exact Or.inr hi7

/-- The first store at `10` does not happen-before the second store at `13`. -/
theorem raceB14_not_hb_10_13 : ¬ Hb xRaceB14 12 15 := by
  intro h
  have hb := hbRaceB14_bound h (by omega)
  rcases hb with hb | hb <;> omega

/-- The second store at `13` does not happen-before the first store at `10`. -/
theorem raceB14_not_hb_13_10 : ¬ Hb xRaceB14 15 12 := by
  intro h
  exact absurd (ofList_wellFormed_any.hbForward 15 12 h) (by omega)

end Gabbro.Core.Goal.M1.RefAB3
