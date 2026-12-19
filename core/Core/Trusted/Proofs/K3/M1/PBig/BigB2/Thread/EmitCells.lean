module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Emit

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The last allocation at a base in the recorded cells of an execution: a cell
  recorded at index `i` was created by the last allocation at its base before
  `i`, and when the recorded state is `live` no event between that allocation
  and `i` frees, quarantines or revokes at the base, crashes, or allocates at
  the base. These are facts about `cellsStep` alone; they feed
  `alloc_base_live_false'` in `EmitQuar`.
-/

/-- A recorded cell was created by the last allocation at its base: no later
    allocation at the base stands before the index. -/
theorem cellsAt_last_alloc {x : Execution} :
    ∀ (i base sz g : Nat) (st : CellState),
      x.cellsAt i base = some (sz, g, st) →
      ∃ a ow l kd pu, x.Created a base sz g ow l kd pu ∧ a < i ∧
        ∀ f e, x.event f = some e → a < f → f < i →
          ∀ c sz' gn' ow' lb' kd' pu' du' ly' shp',
            e = .alloc c base sz' gn' ow' lb' kd' pu' du' ly' shp' → False := by
  intro i
  induction i with
  | zero =>
    intro base sz g st h
    simp only [Execution.cellsAt] at h
    cases h
  | succ i ih =>
    intro base sz g st h
    simp only [Execution.cellsAt] at h
    cases hev : x.event i with
    | none =>
      simp only [Execution.cellsStep, hev] at h
      obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih base sz g st h
      refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
      intro f e hf hf1 hf2 c sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
      by_cases hfi : f < i
      · exact hna f e hf hf1 hfi c sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
      · have hfeq : f = i := by omega
        subst hfeq
        rw [hev] at hf
        cases hf
    | some e0 =>
      cases e0 with
      | alloc c b2 sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2 =>
        by_cases hb : base = b2
        · subst hb
          simp only [Execution.cellsStep, hev, ↓reduceIte] at h
          injection h with h1
          simp only [Prod.mk.injEq] at h1
          obtain ⟨h1, h2, -⟩ := h1
          subst h1
          subst h2
          refine ⟨i, ow2, lb2, kd2, pu2, ⟨c, du2, ly2, shp2, hev⟩, by omega, ?_⟩
          intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
          omega
        · simp only [Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih base sz g st h
          refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
          intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
          by_cases hfi : f < i
          · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
          · have hfeq : f = i := by omega
            subst hfeq
            have hee := Option.some.inj (hev.symm.trans hf)
            subst hee
            cases hcon
            exact absurd rfl hb
      | free c hh d shp =>
        by_cases hb : base = hh.base
        · subst hb
          simp only [Execution.cellsStep, hev, ↓reduceIte] at h
          cases hci : x.cellsAt i hh.base with
          | none => simp only [hci, Option.map_none] at h; cases h
          | some c0 =>
            obtain ⟨sz0, gn0, st0⟩ := c0
            simp only [hci, Option.map_some] at h
            injection h with h1
            simp only [Prod.mk.injEq] at h1
            obtain ⟨h1, h2, -⟩ := h1
            subst h1
            subst h2
            obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih hh.base sz0 gn0 st0 hci
            refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
            intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            by_cases hfi : f < i
            · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            · have hfeq : f = i := by omega
              subst hfeq
              have hee := Option.some.inj (hev.symm.trans hf)
              subst hee
              cases hcon
        · simp only [Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih base sz g st h
          refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
          intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
          by_cases hfi : f < i
          · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
          · have hfeq : f = i := by omega
            subst hfeq
            have hee := Option.some.inj (hev.symm.trans hf)
            subst hee
            cases hcon
      | quarantine c hh =>
        by_cases hb : base = hh.base
        · subst hb
          simp only [Execution.cellsStep, hev, ↓reduceIte] at h
          cases hci : x.cellsAt i hh.base with
          | none => simp only [hci, Option.map_none] at h; cases h
          | some c0 =>
            obtain ⟨sz0, gn0, st0⟩ := c0
            simp only [hci, Option.map_some] at h
            injection h with h1
            simp only [Prod.mk.injEq] at h1
            obtain ⟨h1, h2, -⟩ := h1
            subst h1
            subst h2
            obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih hh.base sz0 gn0 st0 hci
            refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
            intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            by_cases hfi : f < i
            · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            · have hfeq : f = i := by omega
              subst hfeq
              have hee := Option.some.inj (hev.symm.trans hf)
              subst hee
              cases hcon
        · simp only [Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih base sz g st h
          refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
          intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
          by_cases hfi : f < i
          · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
          · have hfeq : f = i := by omega
            subst hfeq
            have hee := Option.some.inj (hev.symm.trans hf)
            subst hee
            cases hcon
      | revoke c hh =>
        by_cases hb : base = hh.base
        · subst hb
          simp only [Execution.cellsStep, hev, ↓reduceIte] at h
          cases hci : x.cellsAt i hh.base with
          | none => simp only [hci, Option.map_none] at h; cases h
          | some c0 =>
            obtain ⟨sz0, gn0, st0⟩ := c0
            simp only [hci, Option.map_some] at h
            injection h with h1
            simp only [Prod.mk.injEq] at h1
            obtain ⟨h1, h2, -⟩ := h1
            subst h1
            subst h2
            obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih hh.base sz0 gn0 st0 hci
            refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
            intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            by_cases hfi : f < i
            · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            · have hfeq : f = i := by omega
              subst hfeq
              have hee := Option.some.inj (hev.symm.trans hf)
              subst hee
              cases hcon
        · simp only [Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih base sz g st h
          refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
          intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
          by_cases hfi : f < i
          · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
          · have hfeq : f = i := by omega
            subst hfeq
            have hee := Option.some.inj (hev.symm.trans hf)
            subst hee
            cases hcon
      | crash =>
        simp only [Execution.cellsStep, hev] at h
        cases hci : x.cellsAt i base with
        | none => simp only [hci, Option.map_none] at h; cases h
        | some c0 =>
          obtain ⟨sz0, gn0, st0⟩ := c0
          simp only [hci, Option.map_some] at h
          injection h with h1
          simp only [Prod.mk.injEq] at h1
          obtain ⟨h1, h2, -⟩ := h1
          subst h1
          subst h2
          obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih base sz0 gn0 st0 hci
          refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
          intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
          by_cases hfi : f < i
          · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
          · have hfeq : f = i := by omega
            subst hfeq
            have hee := Option.some.inj (hev.symm.trans hf)
            subst hee
            cases hcon
      | _ =>
        simp only [Execution.cellsStep, hev] at h
        obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih base sz g st h
        refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
        intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
        by_cases hfi : f < i
        · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
        · have hfeq : f = i := by omega
          subst hfeq
          have hee := Option.some.inj (hev.symm.trans hf)
          subst hee
          cases hcon

/-- A cell recorded `live` at `i` was created by an allocation at its base
    before `i`, and no event between that allocation and `i` frees,
    quarantines or revokes at the base, crashes, or allocates at the base. -/
theorem cellsAt_live {x : Execution} :
    ∀ (i base sz g : Nat),
      x.cellsAt i base = some (sz, g, CellState.live) →
      ∃ a ow l kd pu, x.Created a base sz g ow l kd pu ∧ a < i ∧
        ∀ f e, x.event f = some e → a < f → f < i →
          (∀ c h d shp, e = .free c h d shp → h.base ≠ base) ∧
          (∀ c h shp, e = .quarantine c h shp → h.base ≠ base) ∧
          (∀ c h shp, e = .revoke c h shp → h.base ≠ base) ∧ e ≠ .crash ∧
          (∀ c sz' gn' ow' lb' kd' pu' du' ly' shp',
            e = .alloc c base sz' gn' ow' lb' kd' pu' du' ly' shp' → False) := by
  intro i
  induction i with
  | zero =>
    intro base sz g h
    simp only [Execution.cellsAt] at h
    cases h
  | succ i ih =>
    intro base sz g h
    simp only [Execution.cellsAt] at h
    cases hev : x.event i with
    | none =>
      simp only [Execution.cellsStep, hev] at h
      obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih base sz g h
      refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
      intro f e hf hf1 hf2
      by_cases hfi : f < i
      · exact hna f e hf hf1 hfi
      · have hfeq : f = i := by omega
        subst hfeq
        rw [hev] at hf
        cases hf
    | some e0 =>
      cases e0 with
      | alloc c b2 sz2 gn2 ow2 lb2 kd2 pu2 du2 ly2 shp2 =>
        by_cases hb : base = b2
        · subst hb
          simp only [Execution.cellsStep, hev, ↓reduceIte] at h
          injection h with h1
          simp only [Prod.mk.injEq] at h1
          obtain ⟨h1, h2, -⟩ := h1
          subst h1
          subst h2
          refine ⟨i, ow2, lb2, kd2, pu2, ⟨c, du2, ly2, shp2, hev⟩, by omega, ?_⟩
          intro f e hf hf1 hf2
          omega
        · simp only [Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih base sz g h
          refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
          intro f e hf hf1 hf2
          by_cases hfi : f < i
          · exact hna f e hf hf1 hfi
          · have hfeq : f = i := by omega
            subst hfeq
            have hee := Option.some.inj (hev.symm.trans hf)
            subst hee
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro c2 h2 d2 shp2 hcon; cases hcon
            · intro c2 h2 hcon; cases hcon
            · intro c2 h2 hcon; cases hcon
            · intro hcon; cases hcon
            · intro c2 sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
              cases hcon
              exact absurd rfl hb
      | free c hh d shp =>
        by_cases hb : base = hh.base
        · subst hb
          simp only [Execution.cellsStep, hev, ↓reduceIte] at h
          cases hci : x.cellsAt i hh.base with
          | none => simp only [hci, Option.map_none] at h; cases h
          | some c0 =>
            obtain ⟨sz0, gn0, st0⟩ := c0
            simp only [hci, Option.map_some] at h
            injection h with h1
            simp only [Prod.mk.injEq] at h1
            obtain ⟨h1, h2, h3⟩ := h1
            cases h3
        · simp only [Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih base sz g h
          refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
          intro f e hf hf1 hf2
          by_cases hfi : f < i
          · exact hna f e hf hf1 hfi
          · have hfeq : f = i := by omega
            subst hfeq
            have hee := Option.some.inj (hev.symm.trans hf)
            subst hee
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro c2 h2 d2 shp2 hcon
              cases hcon
              exact fun hb2 => hb hb2.symm
            · intro c2 h2 hcon; cases hcon
            · intro c2 h2 hcon; cases hcon
            · intro hcon; cases hcon
            · intro c2 sz' gn' ow' lb' kd' pu' du' ly' shp' hcon; cases hcon
      | quarantine c hh =>
        by_cases hb : base = hh.base
        · subst hb
          simp only [Execution.cellsStep, hev, ↓reduceIte] at h
          cases hci : x.cellsAt i hh.base with
          | none => simp only [hci, Option.map_none] at h; cases h
          | some c0 =>
            obtain ⟨sz0, gn0, st0⟩ := c0
            simp only [hci, Option.map_some] at h
            injection h with h1
            simp only [Prod.mk.injEq] at h1
            obtain ⟨h1, h2, h3⟩ := h1
            cases h3
        · simp only [Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih base sz g h
          refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
          intro f e hf hf1 hf2
          by_cases hfi : f < i
          · exact hna f e hf hf1 hfi
          · have hfeq : f = i := by omega
            subst hfeq
            have hee := Option.some.inj (hev.symm.trans hf)
            subst hee
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro c2 h2 d2 shp2 hcon; cases hcon
            · intro c2 h2 hcon
              cases hcon
              exact fun hb2 => hb hb2.symm
            · intro c2 h2 hcon; cases hcon
            · intro hcon; cases hcon
            · intro c2 sz' gn' ow' lb' kd' pu' du' ly' shp' hcon; cases hcon
      | revoke c hh =>
        by_cases hb : base = hh.base
        · subst hb
          simp only [Execution.cellsStep, hev, ↓reduceIte] at h
          cases hci : x.cellsAt i hh.base with
          | none => simp only [hci, Option.map_none] at h; cases h
          | some c0 =>
            obtain ⟨sz0, gn0, st0⟩ := c0
            simp only [hci, Option.map_some] at h
            injection h with h1
            simp only [Prod.mk.injEq] at h1
            obtain ⟨h1, h2, h3⟩ := h1
            cases h3
        · simp only [Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih base sz g h
          refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
          intro f e hf hf1 hf2
          by_cases hfi : f < i
          · exact hna f e hf hf1 hfi
          · have hfeq : f = i := by omega
            subst hfeq
            have hee := Option.some.inj (hev.symm.trans hf)
            subst hee
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro c2 h2 d2 shp2 hcon; cases hcon
            · intro c2 h2 hcon; cases hcon
            · intro c2 h2 hcon
              cases hcon
              exact fun hb2 => hb hb2.symm
            · intro hcon; cases hcon
            · intro c2 sz' gn' ow' lb' kd' pu' du' ly' shp' hcon; cases hcon
      | crash =>
        simp only [Execution.cellsStep, hev] at h
        cases hci : x.cellsAt i base with
        | none => simp only [hci, Option.map_none] at h; cases h
        | some c0 =>
          obtain ⟨sz0, gn0, st0⟩ := c0
          simp only [hci, Option.map_some] at h
          injection h with h1
          simp only [Prod.mk.injEq] at h1
          obtain ⟨h1, h2, h3⟩ := h1
          cases h3
      | _ =>
        simp only [Execution.cellsStep, hev] at h
        obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ := ih base sz g h
        refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_⟩
        intro f e hf hf1 hf2
        by_cases hfi : f < i
        · exact hna f e hf hf1 hfi
        · have hfeq : f = i := by omega
          subst hfeq
          have hee := Option.some.inj (hev.symm.trans hf)
          subst hee
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro c2 h2 d2 shp2 hcon; cases hcon
          · intro c2 h2 hcon; cases hcon
          · intro c2 h2 hcon; cases hcon
          · intro hcon; cases hcon
          · intro c2 sz' gn' ow' lb' kd' pu' du' ly' shp' hcon; cases hcon

end Gabbro.Core.Goal.M1.BigB
