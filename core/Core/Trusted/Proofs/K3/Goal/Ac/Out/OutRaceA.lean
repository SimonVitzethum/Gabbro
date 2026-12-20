module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutLegsC
public import Core.Trusted.Proofs.K3.M1.Model.Model
public import Core.Trusted.Proofs.K3.M1.Model.OutShareRun

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.OutNV

/-!
  Non-vacuity refuter for the grant/share-to-revoke synchronisation edge at
  `p_out`: the edge is narrow — an outside grant or share (a context other
  than `0` that no step before the revoke spawns) before the revoke of the
  same handle synchronises, but a grant by a context of the program (context
  `0`, or a spawned context) before a revoke of another context does not:
  two adjacent such steps are unordered, so the use (the grant, `capUsed`)
  and the end (the revoke, `capEnded`) of the same cell race. At `p_out`
  itself every grant or share before its revoke is by the outside party
  `1`, never spawned, hence ordered (`OutRaceB`); the refuter here is the
  abstract adjacent pair, showing the edge's narrowness is load-bearing.
-/

/-- Happens-before on steps goes forward in the index order. -/
theorem stepHb_le {run : Run} {a b : Nat} (h : StepHb run a b) : a ≤ b := by
  induction h with
  | po hij _ _ _ _ _ => exact Nat.le_of_lt hij
  | sync hs => exact Nat.le_of_lt hs.1
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2

/-- A grant by a context of the program (context `0`, or one a step before
    the revoke spawns), immediately followed by a revoke of the same handle
    by another context, is unordered: no program-order edge (contexts
    differ), no synchronisation edge at the two steps (the grant-to-revoke
    edge needs context other than `0` and never spawned), and no
    intermediate index for a transitive step. -/
theorem not_stepHb_adjacent_programGrant_revoke {run : Run} {i c c' dd : Nat} {cap : Cap}
    {a : Option Msg} {shp : Nat}
    (hi : run[i]? = some (.grant c dd cap a shp))
    (hj : run[i + 1]? = some (.revoke c' cap))
    (hcc' : c ≠ c')
    (hc : c = 0 ∨ ∃ s c₀ d, s < i + 1 ∧ run[s]? = some (.spawn c₀ c d))
    {x y : Nat} (h : StepHb run x y) (hx : i ≤ x) (hy : y ≤ i + 1) : False := by
  induction h with
  | @po ii jj x y hij h1 h2 hctx hof1 hof2 =>
    have hai : ii = i := by omega
    have hbj : jj = i + 1 := by omega
    subst hai
    subst hbj
    have hx1 := Option.some.inj (h1.symm.trans hi)
    have hy1 := Option.some.inj (h2.symm.trans hj)
    rw [hx1, hy1] at hctx
    simp only [Step.ctx] at hctx
    exact hcc' hctx
  | @sync ii jj hsync =>
    obtain ⟨hab, hcases⟩ := hsync
    have hai : ii = i := by omega
    have hbj : jj = i + 1 := by omega
    subst hai
    subst hbj
    rcases hcases with ⟨c0, c0', l, r, hi1, hj1, -⟩ | ⟨c0, c0', d, s, hi1, hj1⟩ |
      ⟨c0, c0', hi1, hj1, -⟩ | ⟨⟨s, hi1⟩, hj1⟩ | ⟨hi1, s, hj1⟩ |
      ⟨c0, cap0, m, hi1, hj1, -⟩ | ⟨c0, cap0, d0, shp0, b0, s0, a0, asz, hi1, hj1, -⟩ |
      ⟨c0, c0', l, hi1, hj1⟩ |
      ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hi1, hj1, -⟩ |
      ⟨c0, c0', s, hj1, hi1, -⟩ | ⟨c0, c0', c0'', hi1, hj1, -⟩ |
      ⟨c0, v, e, a0, d0, c0', hcap, hi1, hj1, -, -, -⟩ |
      ⟨c0, v, e, c0', hcap, hi1, hj1, -, -, -⟩ |
      ⟨cg, vg, ddg, ag, shpg, cg', hg, hi1, _, -, -, hne, hnospawn, -⟩ |
      ⟨csh, vsh, ddsh, shpsh, csh', hsh, hi1, hj1, -, -, -, -, -⟩ |
      ⟨c0, v0, e0, l0, hi1, hj1, -, -, -, -⟩
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · rw [hj] at hj1
      simp only [Option.some.injEq] at hj1
      cases hj1
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · exact Step.noConfusion (Option.some.inj (hj1.symm.trans hj))
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
      rcases hc with hc0 | ⟨s, c0s, ds, hsj, hsp⟩
      · exact hne hc0
      · exact hnospawn s hsj c0s ds hsp
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
  | trans h1 h2 ih1 ih2 => exact ih1 hx (Nat.le_trans (stepHb_le h2) hy)

/-- A spawned context's grant of a cell, followed by another context's
    revoke of the same cell, races: race freedom fails on that run. -/
theorem programGrant_revoke_not_raceFree :
    ¬ RaceFree (State.empty (fun _ => 0) none)
      [.spawn 0 2 0, .grant 2 1 ⟨0, 0, true⟩ none 0, .revoke 0 ⟨0, 0, true⟩] := by
  intro hr
  have hi : ([.spawn 0 2 0, .grant 2 1 ⟨0, 0, true⟩ none 0,
      .revoke 0 ⟨0, 0, true⟩] : Run)[1]? =
      some (.grant 2 1 ⟨0, 0, true⟩ none 0) := rfl
  have hj : ([.spawn 0 2 0, .grant 2 1 ⟨0, 0, true⟩ none 0,
      .revoke 0 ⟨0, 0, true⟩] : Run)[1 + 1]? =
      some (.revoke 0 ⟨0, 0, true⟩) := rfl
  have hrace : StepRace (State.empty (fun _ => 0) none)
      [.spawn 0 2 0, .grant 2 1 ⟨0, 0, true⟩ none 0, .revoke 0 ⟨0, 0, true⟩] 1 (1 + 1) :=
    Or.inr (Or.inl ⟨⟨0, 0, true⟩, ⟨0, 0, true⟩, rfl, rfl, rfl, rfl, by omega,
      fun hHb => not_stepHb_adjacent_programGrant_revoke hi hj (by decide)
        (Or.inr ⟨0, 0, 0, by omega, rfl⟩) hHb (Nat.le_refl 1) (Nat.le_refl _)⟩)
  exact hr.1 1 (1 + 1) hrace

/-- The positive counterpart: an outside grant (context other than `0`, never
    spawned before the revoke) before the revoke of the same handle does
    synchronise with it. -/
theorem outsideGrant_revoke_stepHb {run : Run} {i j c dd c' : Nat} {cap : Cap}
    {a : Option Msg} {shp : Nat} (hij : i < j)
    (hi : run[i]? = some (.grant c dd cap a shp))
    (hj : run[j]? = some (.revoke c' cap)) (hc0 : c ≠ 0)
    (hnospawn : ∀ k, k < j → ∀ c₀ d, run[k]? ≠ some (.spawn c₀ c d))
    (hnocrash : ∀ k, i < k → k < j → run[k]? ≠ some .crash) :
    StepHb run i j :=
  StepHb.sync ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, cap, dd, a, shp, c', cap, hi, hj, rfl, rfl, hc0, hnospawn, hnocrash⟩)))))))))))))⟩

end Gabbro.Core.Goal.M1.Ac
