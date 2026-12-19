module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitPair

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  A cell recorded `quarantined` at index `i` was created by the last allocation
  at its base before `i`, and the last event affecting the base before `i` is a
  quarantine or revoke at the base, after which nothing affecting the base
  stands. With `cellsAt_live` this gives `alloc_base_live_false'`: an allocation
  at `i` at the base of a cell recorded not freed at `i` contradicts
  disjointness together with the thread history `CapHistEnds` (the free or
  crash between the creations would end the recorded cell, a free of the cell
  before its creation names a handle the history says was created before that
  free, and freshness of generations identifies the creations). Temporal
  safety of the whole execution is not used: it is a guarantee to be proved
  for `p_big`, where this lemma is applied inside that proof.
-/

/-- A cell recorded `quarantined` at `i`: created by the last allocation at its
    base, and the last affecting event at the base is a quarantine or revoke
    there, with no affecting event after it. -/
theorem cellsAt_quarantined {x : Execution} :
    ∀ (i base sz g : Nat),
      x.cellsAt i base = some (sz, g, CellState.quarantined) →
      ∃ a ow l kd pu, x.Created a base sz g ow l kd pu ∧ a < i ∧
        (∀ f e, x.event f = some e → a < f → f < i →
          ∀ c sz' gn' ow' lb' kd' pu' du' ly' shp',
            e = .alloc c base sz' gn' ow' lb' kd' pu' du' ly' shp' → False) ∧
        ∃ q cq hq shp, a < q ∧ q < i ∧ hq.base = base ∧
          (x.event q = some (.quarantine cq hq shp) ∨ x.event q = some (.revoke cq hq shp)) ∧
          ∀ f e, x.event f = some e → q < f → f < i →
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
      obtain ⟨a, ow, l, kd, pu, hcr, hai, hna, q, cq, hq, haq, hqi, hhbase, hqev, hqno⟩ :=
        ih base sz g h
      refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_, q, cq, hq, haq, by omega, hhbase, hqev, ?_⟩
      · intro f e hf hf1 hf2 c sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
        by_cases hfi : f < i
        · exact hna f e hf hf1 hfi c sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
        · have hfeq : f = i := by omega
          subst hfeq
          rw [hev] at hf
          cases hf
      · intro f e hf hf1 hf2
        by_cases hfi : f < i
        · exact hqno f e hf hf1 hfi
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
          obtain ⟨h1, h2, h3⟩ := h1
          cases h3
        · simp only [Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, ow, l, kd, pu, hcr, hai, hna, q, cq, hq, haq, hqi, hhbase, hqev, hqno⟩ :=
            ih base sz g h
          refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_, q, cq, hq, haq, by omega, hhbase, hqev, ?_⟩
          · intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            by_cases hfi : f < i
            · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            · have hfeq : f = i := by omega
              subst hfeq
              have hee := Option.some.inj (hev.symm.trans hf)
              subst hee
              cases hcon
              exact absurd rfl hb
          · intro f e hf hf1 hf2
            by_cases hfi : f < i
            · exact hqno f e hf hf1 hfi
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
          obtain ⟨a, ow, l, kd, pu, hcr, hai, hna, q, cq, hq, haq, hqi, hhbase, hqev, hqno⟩ :=
            ih base sz g h
          refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_, q, cq, hq, haq, by omega, hhbase, hqev, ?_⟩
          · intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            by_cases hfi : f < i
            · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            · have hfeq : f = i := by omega
              subst hfeq
              have hee := Option.some.inj (hev.symm.trans hf)
              subst hee
              cases hcon
          · intro f e hf hf1 hf2
            by_cases hfi : f < i
            · exact hqno f e hf hf1 hfi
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
            obtain ⟨h1, h2, -⟩ := h1
            subst h1
            subst h2
            obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ :=
              cellsAt_last_alloc i hh.base sz0 gn0 st0 hci
            refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_, i, c, hh, by omega, by omega, rfl,
              Or.inl hev, ?_⟩
            · intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
              by_cases hfi : f < i
              · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
              · have hfeq : f = i := by omega
                subst hfeq
                have hee := Option.some.inj (hev.symm.trans hf)
                subst hee
                cases hcon
            · intro f e hf hf1 hf2
              omega
        · simp only [Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, ow, l, kd, pu, hcr, hai, hna, q, cq, hq, haq, hqi, hhbase, hqev, hqno⟩ :=
            ih base sz g h
          refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_, q, cq, hq, haq, by omega, hhbase, hqev, ?_⟩
          · intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            by_cases hfi : f < i
            · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            · have hfeq : f = i := by omega
              subst hfeq
              have hee := Option.some.inj (hev.symm.trans hf)
              subst hee
              cases hcon
          · intro f e hf hf1 hf2
            by_cases hfi : f < i
            · exact hqno f e hf hf1 hfi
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
            obtain ⟨h1, h2, -⟩ := h1
            subst h1
            subst h2
            obtain ⟨a, ow, l, kd, pu, hcr, hai, hna⟩ :=
              cellsAt_last_alloc i hh.base sz0 gn0 st0 hci
            refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_, i, c, hh, by omega, by omega, rfl,
              Or.inr hev, ?_⟩
            · intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
              by_cases hfi : f < i
              · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
              · have hfeq : f = i := by omega
                subst hfeq
                have hee := Option.some.inj (hev.symm.trans hf)
                subst hee
                cases hcon
            · intro f e hf hf1 hf2
              omega
        · simp only [Execution.cellsStep, hev, hb, ↓reduceIte] at h
          obtain ⟨a, ow, l, kd, pu, hcr, hai, hna, q, cq, hq, haq, hqi, hhbase, hqev, hqno⟩ :=
            ih base sz g h
          refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_, q, cq, hq, haq, by omega, hhbase, hqev, ?_⟩
          · intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            by_cases hfi : f < i
            · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
            · have hfeq : f = i := by omega
              subst hfeq
              have hee := Option.some.inj (hev.symm.trans hf)
              subst hee
              cases hcon
          · intro f e hf hf1 hf2
            by_cases hfi : f < i
            · exact hqno f e hf hf1 hfi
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
        obtain ⟨a, ow, l, kd, pu, hcr, hai, hna, q, cq, hq, haq, hqi, hhbase, hqev, hqno⟩ :=
          ih base sz g h
        refine ⟨a, ow, l, kd, pu, hcr, by omega, ?_, q, cq, hq, haq, by omega, hhbase, hqev, ?_⟩
        · intro f e hf hf1 hf2 c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
          by_cases hfi : f < i
          · exact hna f e hf hf1 hfi c' sz' gn' ow' lb' kd' pu' du' ly' shp' hcon
          · have hfeq : f = i := by omega
            subst hfeq
            have hee := Option.some.inj (hev.symm.trans hf)
            subst hee
            cases hcon
        · intro f e hf hf1 hf2
          by_cases hfi : f < i
          · exact hqno f e hf hf1 hfi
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

/-- No allocation at `i` at the base of a cell recorded not freed at `i`:
    disjointness puts a free of one of the two cells or a crash between the
    creations. A free or crash after the recorded cell's creation would have
    set its recorded state (by `cellsAt_live` in the live case, and in the
    quarantined case by the history clause at the last quarantine: a free or
    crash of the cell before that quarantine, with no allocation at the base
    in between, leaves it recorded freed at the quarantine or at the first
    ending event at the base after it, against `CapHistEnds`), and a free
    before the creation is a use of a handle the history says was created
    before that free, identified with the recorded creation by freshness of
    generations. The case of a freed and quarantined cell with a fresh
    generation `g + 1` is the quarantined case: the recorded state is
    quarantined, not live. -/
theorem alloc_base_live_false' {x : Execution} (hdisj : Disjoint x)
    (hwf : x.WellFormed)
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) →
      False)
    {i base sz g sz2 gn2 ow2 l2 pu2 : Nat} {kd2 : CellKind} {st : CellState}
    (hhist : CapHistEnds x i)
    (hcri : x.Created i base sz2 gn2 ow2 l2 kd2 pu2)
    (hcell : x.cellsAt i base = some (sz, g, st)) (hne : st ≠ CellState.freed) :
    False := by
  have key : ∃ a ow l kd pu, x.Created a base sz g ow l kd pu ∧ a < i ∧
      (∀ f cf hh df shpf, x.event f = some (.free cf hh df shpf) →
        hh.base = base → hh.gen = g → a < f → f < i → False) ∧
      (∀ k, x.event k = some .crash → Hb x a k → a < k → k < i → False) := by
    cases st with
    | freed => exact absurd rfl hne
    | live =>
      obtain ⟨a, ow, l, kd, pu, hcr, hai, hno⟩ := cellsAt_live i base sz g hcell
      refine ⟨a, ow, l, kd, pu, hcr, hai, ?_, ?_⟩
      · intro f cf hh df shpf hf hhb hhg haf hfi
        exact (hno f (.free cf hh df shpf) hf haf hfi).1 cf hh df shpf rfl hhb
      · intro k hk hHb hak hki
        -- the crash index is past `a` by `hwf.hbForward` through `hHb`, and
        -- before `i` by `hki`; `cellsAt_live` excludes it between `a` and `i`
        have hkgt : a < k := hwf.hbForward a k hHb
        exact (hno k .crash hk hkgt hki).2.2.2.1 rfl
    | quarantined =>
      obtain ⟨a, ow, l, kd, pu, hcr, hai, hna, q, cq, hq, haq, hqi, hhbase, hqev, hqno⟩ :=
        cellsAt_quarantined i base sz g hcell
      -- The first ending event at the base at or after a freed index `f0`
      -- (past the creation `a`), up to the quarantine at `q`, contradicts the
      -- history clause: before it the cell stays recorded freed, by
      -- `cellsAt_freed_persist`.
      have firstEnd : ∀ f', f' ≤ q → ∀ f0, a < f0 →
          x.cellsAt f0 base = some (sz, g, CellState.freed) → f0 ≤ f' →
          ∀ e' h', x.event f' = some e' → EndsCapForm e' h' → h'.base = base →
          False := by
        intro f'
        induction f' using Nat.strong_induction_on with
        | _ f' ihf =>
          intro hf'q f0 haf0 hf0cell hf0le e' h' hev' hends' hh'b
          obtain ⟨-, sz', st', hcell', hne'⟩ :=
            hhist f' e' h' (lt_of_le_of_lt hf'q hqi) hev' hends'
          rw [hh'b] at hcell'
          obtain ⟨stq', hpair'⟩ := cellsAt_pair_of_no_alloc f' a base sz g ow l pu kd hcr
            (by omega) (fun f e hf hf1 hf2 =>
              hna f e hf hf1 (lt_trans (lt_of_lt_of_le hf2 hf'q) hqi))
          by_cases hex : ∃ f'' e'' h'', f0 ≤ f'' ∧ f'' < f' ∧
              x.event f'' = some e'' ∧ EndsCapForm e'' h'' ∧ h''.base = base
          · obtain ⟨f'', e'', h'', hf0'', hff'', hev'', hends'', hh''b⟩ := hex
            exact ihf f'' hff'' (le_trans (le_of_lt hff'') hf'q) f0 haf0 hf0cell
              hf0'' e'' h'' hev'' hends'' hh''b
          · have hpersist : x.cellsAt f' base = some (sz, g, CellState.freed) :=
              cellsAt_freed_persist f' f0 base sz g hf0le hf0cell (by
                intro f e hf hf1 hf2
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro c h d shp hcon hhb2
                  exact hex ⟨f, e, h, hf1, hf2, hf, Or.inl ⟨c, d, shp, hcon⟩, hhb2⟩
                · intro c h hcon hhb2
                  exact hex ⟨f, e, h, hf1, hf2, hf, Or.inr (Or.inl ⟨c, hcon⟩), hhb2⟩
                · intro c h hcon hhb2
                  exact hex ⟨f, e, h, hf1, hf2, hf, Or.inr (Or.inr ⟨c, hcon⟩), hhb2⟩
                · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                  exact hna f e hf (by omega)
                    (lt_trans (lt_of_lt_of_le hf2 hf'q) hqi) c sz3 gn3 ow3 lb3 kd3 pu3
                    du3 ly3 shp3 hcon)
            have he := Option.some.inj (hpersist.symm.trans hcell')
            simp only [Prod.mk.injEq] at he
            obtain ⟨-, -, hst⟩ := he
            exact hne' hst.symm
      refine ⟨a, ow, l, kd, pu, hcr, hai, ?_, ?_⟩
      · intro f cf hh df shpf hf hhb hhg haf hfi
        rcases lt_trichotomy f q with hfq | hfq | hfq
        · obtain ⟨stf, hcellf⟩ := cellsAt_pair_of_no_alloc f a base sz g ow l pu kd hcr
            haf (fun f2 e2 hf2 hf21 hf22 => hna f2 e2 hf2 hf21 (lt_trans hf22 hfi))
          have hfree1 : x.cellsAt (f + 1) base = some (sz, g, CellState.freed) := by
            simp only [Execution.cellsAt, Execution.cellsStep, hf, hhb, ↓reduceIte, hcellf,
              Option.map_some]
          rcases hqev with hqe | hqe
          · exact firstEnd q le_rfl (f + 1) (by omega) hfree1 (by omega)
              (.quarantine cq hq shp) hq hqe (Or.inr (Or.inl ⟨cq, rfl⟩)) hhbase
          · exact firstEnd q le_rfl (f + 1) (by omega) hfree1 (by omega)
              (.revoke cq hq shp) hq hqe (Or.inr (Or.inr ⟨cq, rfl⟩)) hhbase
        · subst hfq
          rcases hqev with hqe | hqe <;> rw [hqe] at hf <;> cases hf
        · exact (hqno f (.free cf hh df shpf) hf hfq hfi).1 cf hh df shpf rfl hhb
      · intro k hk hHb hak hki
        rcases lt_trichotomy k q with hkq | hkq | hkq
        · obtain ⟨stk, hcellk⟩ := cellsAt_pair_of_no_alloc k a base sz g ow l pu kd hcr
            hak (fun f2 e2 hf2 hf21 hf22 => hna f2 e2 hf2 hf21 (lt_trans hf22 hki))
          have hcrash1 : x.cellsAt (k + 1) base = some (sz, g, CellState.freed) := by
            simp only [Execution.cellsAt, Execution.cellsStep, hk, hcellk, Option.map_some]
          rcases hqev with hqe | hqe
          · exact firstEnd q le_rfl (k + 1) (by omega) hcrash1 (by omega)
              (.quarantine cq hq shp) hq hqe (Or.inr (Or.inl ⟨cq, rfl⟩)) hhbase
          · exact firstEnd q le_rfl (k + 1) (by omega) hcrash1 (by omega)
              (.revoke cq hq shp) hq hqe (Or.inr (Or.inr ⟨cq, rfl⟩)) hhbase
        · subst hkq
          rcases hqev with hqe | hqe <;> rw [hqe] at hk <;> cases hk
        · exact (hqno k .crash hk hkq hki).2.2.2.1 rfl
  obtain ⟨a, ow, l, kd, pu, hcrA, hai, hfree_gt, hcrash_gt⟩ := key
  have hsz : 0 < sz := (hdisj.1 a base sz g ow l kd pu hcrA).1
  have hsz2 : 0 < sz2 := (hdisj.1 i base sz2 gn2 ow2 l2 kd2 pu2 hcri).1
  obtain ⟨-, -, hc⟩ := hdisj.2 a i base sz g ow l kd pu base sz2 gn2 ow2 l2 kd2 pu2
    hcrA hcri (by omega) (by omega) (by omega)
  rcases hc with ⟨f, ⟨cf, hh, df, shpf, hfev, hhb, hhg⟩, hHb⟩
    | ⟨f, ⟨cf, hh, df, shpf, hfev, hhb, hhg⟩, hHb⟩ | hcrash | hcrash
  · have hfi : f < i := hwf.hbForward f i hHb
    by_cases haf : a < f
    · exact hfree_gt f cf hh df shpf hfev hhb hhg haf hfi
    · obtain ⟨a', sz', ow', l', kd', pu', hcr', ha'f⟩ :=
        (hhist f (.free cf hh df shpf) hh hfi hfev (Or.inl ⟨cf, df, shpf, rfl⟩)).1
      rw [hhb, hhg] at hcr'
      obtain ⟨c1, du1, ly1, shp1, he1⟩ := hcr'
      obtain ⟨c2, du2, ly2, shp2, he2⟩ := hcrA
      have haa : a' = a := alloc_eq_of_sameGen hfresh he1 he2
      omega
  · have hfa : f < a := hwf.hbForward f a hHb
    obtain ⟨a', sz', ow', l', kd', pu', hcr', ha'f⟩ :=
      (hhist f (.free cf hh df shpf) hh (by omega) hfev (Or.inl ⟨cf, df, shpf, rfl⟩)).1
    rw [hhb, hhg] at hcr'
    obtain ⟨c1, du1, ly1, shp1, he1⟩ := hcr'
    obtain ⟨c2, du2, ly2, shp2, he2⟩ := hcri
    have haa : a' = i := alloc_eq_of_sameGen hfresh he1 he2
    omega
  · obtain ⟨k, hk, h1k, h2k⟩ := hcrash
    exact hcrash_gt k hk h1k (hwf.hbForward a k h1k) (hwf.hbForward k i h2k)
  · obtain ⟨k, -, h1k, h2k⟩ := hcrash
    have := hwf.hbForward i k h1k
    have := hwf.hbForward k a h2k
    omega

end Gabbro.Core.Goal.M1.BigB
