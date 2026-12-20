module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists3.ListsB34
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The happens-before key facts for the erasure-ordered execution:
  from any index before the erasure at `15`, happens-before reaches
  past it only from the spawn at `9` or earlier; in particular the
  store at `12` and the erasure at `15` are unordered.
-/

/-- The only spawn of the erasure-ordered execution stands at `9`,
    spawning context `1` into domain `0`. -/
theorem eraseB12_spawn {i c₀ c d : Nat} (h : evsEraseB12[i]? = some (.spawn c₀ c d)) :
    i = 9 ∧ c₀ = 0 ∧ c = 1 ∧ d = 0 := by
  have hc := evsEraseB12_cases h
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
  · simp only [storeEvB12, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [eraseEvB12, reduceCtorEq] at hcase
  · simp only [tickEvB11, reduceCtorEq] at hcase
  · simp only [touchEvB11, reduceCtorEq] at hcase

/-- Context `1` is in its starting domain `0` at the erasure. -/
theorem eraseB12_dom1_13 : xEraseB12.DomainAt 1 15 0 := by
  refine Or.inr ⟨fun s d' _ hs => (eraseB12_no_switch hs).elim,
    Or.inl ⟨9, 0, rfl, ?_, ?_⟩⟩
  · exact Hb.sw (Or.inr (Or.inr (Or.inl
      ⟨0, 1, 0, eraseEvB12, by omega, rfl, rfl, rfl, rfl⟩)))
  · intro t c₁ d' ht h1 _
    obtain ⟨rfl, -, -, -⟩ := eraseB12_spawn ht
    exact absurd (ofList_wellFormed_any.hbForward 9 9 h1) (Nat.lt_irrefl 9)

/-- Happens-before bound for the erasure-ordered execution: from an
    index before `15`, reaching at or past `15` starts at or before
    the spawn at `9`. -/
theorem hbEraseB12_bound : ∀ {i j : Nat}, Hb xEraseB12 i j → i < 15 →
    j < 15 ∨ i ≤ 9 := by
  intro i j h
  induction h with
  | po hpo =>
    intro hi
    obtain ⟨-, a, b, hai, hbj, hctx, -, -⟩ := hpo
    have hjc := evsEraseB12_cases hbj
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
      have hic := evsEraseB12_cases hai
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
      have hic := evsEraseB12_cases hai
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
      have hic := evsEraseB12_cases hai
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
    rcases hsw with h | h | h | h | h | h | h | h | h
    · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, -, evj, -, -, -, -, -, -⟩ := h
      have hjc := evsEraseB12_cases evj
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
      · simp only [eraseEvB12, reduceCtorEq] at hcase
      · simp only [tickEvB11, reduceCtorEq] at hcase
      · simp only [touchEvB11, reduceCtorEq] at hcase
    · obtain ⟨-, hh⟩ := h
      rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh
      · obtain ⟨c, c', l, rank, evi, -, -⟩ := hh
        have hic := evsEraseB12_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨c, c', p, evi, -⟩ := hh
        have hic := evsEraseB12_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨c, d, hh', a, shp, e, evi, -, -⟩ := hh
        have hic := evsEraseB12_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨⟨e, -⟩, evj⟩ := hh
        have hjc := evsEraseB12_cases evj
        rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨c, d, hh', shp, e, evi, -, -⟩ := hh
        have hic := evsEraseB12_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨c, hh', d, sz, a, shf, c2, b, s, g, o, l, kd, p, du, ly, evi, -, -, -, -⟩ := hh
        have hic := evsEraseB12_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨c, q, m, evi, -, -⟩ := hh
        have hic := evsEraseB12_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨evi, evj, -⟩ := hh
        exact (eraseB12_no_crash evi).elim
      · obtain ⟨c, c', l, evi, -⟩ := hh
        exact (eraseB12_no_lockWait evi).elim
    · obtain ⟨c, c', d, e, -, evi, -, -, -⟩ := h
      have hic := evsEraseB12_cases evi
      rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        first
          | exact Or.inr (by omega)
          | simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11,
              tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨c, c', -, evj, -⟩ := h
      have hjc := evsEraseB12_cases evj
      rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11,
          tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨-, hpre⟩ := h
      rcases hpre with hpre | hpre2
      · obtain ⟨c, c', hs, e, evj, evi, hor⟩ := hpre
        rcases hor with hor | hor | hor
        · have hjc := evsEraseB12_cases evj
          rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
            simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11,
              tickEvN, touchEvN, reduceCtorEq] at hcase
        · obtain ⟨c₁, hh', a, shp, rfl⟩ := hor
          have hic := evsEraseB12_cases evi
          rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
            simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11,
              tickEvN, touchEvN, reduceCtorEq] at hcase
        · obtain ⟨c₁, hh', shp, rfl⟩ := hor
          have hic := evsEraseB12_cases evi
          rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
            ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
            simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11,
              tickEvN, touchEvN, reduceCtorEq] at hcase
      · obtain ⟨c, c', hs, c'', evi, -⟩ := hpre2
        have hic := evsEraseB12_cases evi
        rcases hic with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨h1, e1, a1, d1, c, h2, -, evj, -, -, -, -⟩ := h
      have hjc := evsEraseB12_cases evj
      rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨h1, e1, c, h2, -, evj, -, -, -, -⟩ := h
      have hjc := evsEraseB12_cases evj
      rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨hh1, cg, ddg, ag, shpg, cg', h2, -, evj, -, -, -, -, -, -⟩ := h
      have hjc := evsEraseB12_cases evj
      rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨hh1, csh, ddsh, shpsh, csh', h2, -, evj, -, -, -, -, -⟩ := h |
      ⟨hh1, e1, l, hnew, hdrain⟩
      have hjc := evsEraseB12_cases evj
      rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, tickEvN, touchEvN, reduceCtorEq] at hcase
    · obtain ⟨hh1, e1, l, hnew, hdrain⟩ := h
      have hjc := evsEraseB12_cases hdrain
      rcases hjc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
        ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
        simp only [allocEv16, spawnEvB11, storeEvB12, eraseEvB12, tickEvB11, touchEvB11, tickEvN, touchEvN, reduceCtorEq] at hcase
  | trans h1 h2 ih1 ih2 =>
    intro hi
    rcases ih1 hi with hk | hi7
    · rcases ih2 hk with hj | hk7
      · exact Or.inl hj
      · have hik : _ < _ := ofList_wellFormed_any.hbForward _ _ h1
        exact Or.inr (by omega)
    · exact Or.inr hi7

/-- The store at `12` does not happen-before the erasure at `15`. -/
theorem eraseB12_not_hb_10_13 : ¬ Hb xEraseB12 12 15 := by
  intro h
  have hb := hbEraseB12_bound h (by omega)
  rcases hb with hb | hb <;> omega

/-- The erasure at `15` does not happen-before the store at `12`. -/
theorem eraseB12_not_hb_13_10 : ¬ Hb xEraseB12 15 12 := by
  intro h
  exact absurd (ofList_wellFormed_any.hbForward 15 12 h) (by omega)

end Gabbro.Core.Goal.M1.RefAB3
