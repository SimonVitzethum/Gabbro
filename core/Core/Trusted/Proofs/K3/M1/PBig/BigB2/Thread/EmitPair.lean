module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitCells

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The recorded pair of a cell over an interval without an allocation at its
  base, and the persistence of a freed recorded cell over an interval without
  an ending event at its base. These feed the quarantined case of
  `alloc_base_live_false'` in `EmitQuar`: with no allocation at the base, the
  recorded size and generation stay those of the creation, and a cell freed
  (or crashed) before a later quarantine of the base stays recorded freed at
  every ending event before that quarantine — which the history clause
  `CapHistEnds` excludes.
-/

/-- With no allocation at the base between its creation at `a` and index `j`,
    the recorded cell at the base at `j` still has the size and generation of
    the creation, in some state. -/
theorem cellsAt_pair_of_no_alloc {x : Execution} :
    ∀ (j a base sz g ow l pu : Nat) (kd : CellKind),
      x.Created a base sz g ow l kd pu → a < j →
      (∀ f e, x.event f = some e → a < f → f < j →
        ∀ c sz' gn' ow' lb' kd' pu' du' ly' shp',
          e = .alloc c base sz' gn' ow' lb' kd' pu' du' ly' shp' → False) →
      ∃ st, x.cellsAt j base = some (sz, g, st) := by
  intro j
  induction j with
  | zero =>
    intro a base sz g ow l pu kd _ haj _
    omega
  | succ j ih =>
    intro a base sz g ow l pu kd hcr haj hna
    by_cases haj' : a < j
    · obtain ⟨st0, hst0⟩ := ih a base sz g ow l pu kd hcr haj'
        (fun f e hf hf1 hf2 => hna f e hf hf1 (lt_trans hf2 (Nat.lt_succ_self j)))
      cases hev : x.event j with
      | none =>
        refine ⟨st0, ?_⟩
        simp only [Execution.cellsAt, Execution.cellsStep, hev]
        exact hst0
      | some e0 =>
        cases e0 with
        | alloc c b2 sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2 =>
          by_cases hb : base = b2
          · subst hb
            exact absurd rfl (hna j (.alloc c base sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2)
              hev haj' (Nat.lt_succ_self j) c sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2)
          · refine ⟨st0, ?_⟩
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte]
            exact hst0
        | free c hh d shp =>
          by_cases hb : base = hh.base
          · subst hb
            refine ⟨CellState.freed, ?_⟩
            simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte, hst0,
              Option.map_some]
          · refine ⟨st0, ?_⟩
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte]
            exact hst0
        | quarantine c hh =>
          by_cases hb : base = hh.base
          · subst hb
            refine ⟨CellState.quarantined, ?_⟩
            simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte, hst0,
              Option.map_some]
          · refine ⟨st0, ?_⟩
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte]
            exact hst0
        | revoke c hh =>
          by_cases hb : base = hh.base
          · subst hb
            refine ⟨CellState.quarantined, ?_⟩
            simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte, hst0,
              Option.map_some]
          · refine ⟨st0, ?_⟩
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte]
            exact hst0
        | crash =>
          refine ⟨CellState.freed, ?_⟩
          simp only [Execution.cellsAt, Execution.cellsStep, hev, hst0, Option.map_some]
        | _ =>
          refine ⟨st0, ?_⟩
          simp only [Execution.cellsAt, Execution.cellsStep, hev]
          exact hst0
    · have hja : j = a := by omega
      subst hja
      obtain ⟨c, du, ly, shp, hev⟩ := hcr
      refine ⟨CellState.live, ?_⟩
      simp only [Execution.cellsAt, Execution.cellsStep, hev, ↓reduceIte]

/-- A cell recorded freed at `i1` stays recorded freed at `j` when no event
    in `[i1, j)` frees, quarantines or revokes at the base or allocates at
    the base; a crash in between keeps it freed. -/
theorem cellsAt_freed_persist {x : Execution} :
    ∀ (j i1 base sz g : Nat), i1 ≤ j →
      x.cellsAt i1 base = some (sz, g, CellState.freed) →
      (∀ f e, x.event f = some e → i1 ≤ f → f < j →
        (∀ c h d shp, e = .free c h d shp → h.base ≠ base) ∧
        (∀ c h shp, e = .quarantine c h shp → h.base ≠ base) ∧
        (∀ c h shp, e = .revoke c h shp → h.base ≠ base) ∧
        (∀ c sz' gn' ow' lb' kd' pu' du' ly' shp',
          e = .alloc c base sz' gn' ow' lb' kd' pu' du' ly' shp' → False)) →
      x.cellsAt j base = some (sz, g, CellState.freed) := by
  intro j
  induction j with
  | zero =>
    intro i1 base sz g hij hi _
    have hi0 : i1 = 0 := by omega
    subst hi0
    simp only [Execution.cellsAt] at hi
    cases hi
  | succ j ih =>
    intro i1 base sz g hij hi hq
    by_cases hij' : i1 ≤ j
    · have hj := ih i1 base sz g hij' hi
        (fun f e hf hf1 hf2 => hq f e hf hf1 (lt_trans hf2 (Nat.lt_succ_self j)))
      cases hev : x.event j with
      | none =>
        simp only [Execution.cellsAt, Execution.cellsStep, hev]
        exact hj
      | some e0 =>
        have hq0 := hq j e0 hev hij' (Nat.lt_succ_self j)
        cases e0 with
        | alloc c b2 sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2 =>
          by_cases hb : base = b2
          · subst hb
            exact absurd rfl (hq0.2.2.2 c sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2)
          · simp only [Execution.cellsAt, Execution.cellsStep, hev, hb, ↓reduceIte]
            exact hj
        | free c hh d shp =>
          have hb' : ¬ (base = hh.base) := fun hh2 => hq0.1 c hh d shp rfl hh2.symm
          simp only [Execution.cellsAt, Execution.cellsStep, hev, hb', ↓reduceIte]
          exact hj
        | quarantine c hh =>
          have hb' : ¬ (base = hh.base) := fun hh2 => hq0.2.1 c hh rfl hh2.symm
          simp only [Execution.cellsAt, Execution.cellsStep, hev, hb', ↓reduceIte]
          exact hj
        | revoke c hh =>
          have hb' : ¬ (base = hh.base) := fun hh2 => hq0.2.2.1 c hh rfl hh2.symm
          simp only [Execution.cellsAt, Execution.cellsStep, hev, hb', ↓reduceIte]
          exact hj
        | crash =>
          simp only [Execution.cellsAt, Execution.cellsStep, hev, hj, Option.map_some]
        | _ =>
          simp only [Execution.cellsAt, Execution.cellsStep, hev]
          exact hj
    · have hjeq : i1 = j + 1 := by omega
      subst hjeq
      exact hi

end Gabbro.Core.Goal.M1.BigB
