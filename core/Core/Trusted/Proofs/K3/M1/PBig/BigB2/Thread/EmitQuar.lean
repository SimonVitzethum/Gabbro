module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitCells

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
  disjointness together with temporal safety (the free or crash between the
  creations would end the recorded cell, and a use of a cell before its
  creation is exactly what temporal safety excludes). Disjointness and the
  recorded cells alone do not exclude a free of the cell's generation before
  its creation (see the report of this round).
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
        ∃ q cq hq, a < q ∧ q < i ∧ hq.base = base ∧
          (x.event q = some (.quarantine cq hq) ∨ x.event q = some (.revoke cq hq)) ∧
          ∀ f e, x.event f = some e → q < f → f < i →
            (∀ c h d shp, e = .free c h d shp → h.base ≠ base) ∧
            (∀ c h, e = .quarantine c h → h.base ≠ base) ∧
            (∀ c h, e = .revoke c h → h.base ≠ base) ∧ e ≠ .crash ∧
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
    creations; a free or crash after the recorded cell's creation would have
    set its recorded state (by `cellsAt_live` and `cellsAt_quarantined`, the
    latter with temporal safety at the last quarantine), and a free before it
    is a use of the cell before its creation, which temporal safety excludes.
    The case of a freed and quarantined cell with a fresh generation `g + 1`
    is the quarantined case: the recorded state is quarantined, not live. -/
theorem alloc_base_live_false' {x : Execution} (hdisj : Disjoint x)
    (hwf : x.WellFormed) (htemp : Temporal x)
    {i base sz g sz2 gn2 ow2 l2 pu2 : Nat} {kd2 : CellKind} {st : CellState}
    (hcri : x.Created i base sz2 gn2 ow2 l2 kd2 pu2)
    (hcell : x.cellsAt i base = some (sz, g, st)) (hne : st ≠ CellState.freed) :
    False := by
  have hsz2 : 0 < sz2 := (hdisj.1 i base sz2 gn2 ow2 l2 kd2 pu2 hcri).1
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
        exact (hno k .crash hk hak hki).2.2.2.1 rfl
    | quarantined =>
      obtain ⟨a, ow, l, kd, pu, hcr, hai, hna, q, cq, hq, haq, hqi, hhbase, hqev, hqno⟩ :=
        cellsAt_quarantined i base sz g hcell
      have hqsome : ∃ e, x.event q = some e := by
        rcases hqev with h | h
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      have hLiveQ : x.LiveAt q hq.base hq.gen := by
        rcases hqev with h | h
        · exact (htemp.1 q (.quarantine cq hq) cq hq h ⟨rfl, rfl⟩).2
        · exact (htemp.1 q (.revoke cq hq) cq hq h ⟨rfl, rfl⟩).2
      obtain ⟨a', sz', ow', l', kd', pu', hcr', hHb', hNoCrash', hEnds'⟩ := hLiveQ
      rw [hhbase] at hcr'
      have ha'q : a' < q := hwf.hbForward a' q hHb'
      have ha'le : a' ≤ a := by
        by_contra hgt
        push_neg at hgt
        obtain ⟨c', du', ly', shp', he'⟩ := hcr'
        exact hna a' (.alloc c' base sz' hq.gen ow' l' kd' pu' du' ly' shp') he' hgt
          (lt_trans ha'q hqi) c' sz' hq.gen ow' l' kd' pu' du' ly' shp' rfl
      have hgeng : hq.gen = g := by
        by_cases haa : a' = a
        · subst haa
          obtain ⟨c1, du1, ly1, shp1, he1⟩ := hcr'
          obtain ⟨c2, du2, ly2, shp2, he2⟩ := hcr
          rw [he1] at he2
          have hee := Option.some.inj he2
          cases hee
          rfl
        · exfalso
          have haa' : a' < a := by omega
          have hsz' : 0 < sz' := (hdisj.1 a' base sz' hq.gen ow' l' kd' pu' hcr').1
          have hsz : 0 < sz := (hdisj.1 a base sz g ow l kd pu hcr).1
          obtain ⟨-, -, hc'⟩ := hdisj.2 a' a base sz' hq.gen ow' l' kd' pu'
            base sz g ow l kd pu hcr' hcr (by omega) (by omega) (by omega)
          rcases hc' with ⟨f1, ⟨cf1, hh1, df1, shpf1, hf1ev, hhb1, hhg1⟩, hHb1⟩
            | ⟨f1, ⟨cf1, hh1, df1, shpf1, hf1ev, hhb1, hhg1⟩, hHb1⟩ | hcrash | hcrash
          · have hf1a : f1 < a := hwf.hbForward f1 a hHb1
            rcases hEnds' f1 (Or.inl ⟨cf1, hh1, df1, shpf1, hf1ev, hhb1.trans hhbase.symm, hhg1⟩) with h1 | h1
            · omega
            · have := hwf.hbForward q f1 h1
              omega
          · have hf1a' : f1 < a' := hwf.hbForward f1 a' hHb1
            have hLive1 := (htemp.1 f1 (.free cf1 hh1 df1 shpf1) cf1 hh1 hf1ev
              ⟨rfl, rfl⟩).2
            obtain ⟨a'', sz'', ow'', l'', kd'', pu'', hcr'', hHb'', -, -⟩ := hLive1
            rw [hhb1, hhg1] at hcr''
            have haa2 : a'' = a := htemp.2.2.2.2 a'' a base sz'' sz g ow'' ow l'' l kd'' kd
              pu'' pu hcr'' hcr
            have := hwf.hbForward a'' f1 hHb''
            omega
          · obtain ⟨k, hk, h1k, h2k⟩ := hcrash
            have hka : k < a := hwf.hbForward k a h2k
            have hak : a' < k := hwf.hbForward a' k h1k
            exact hNoCrash' ⟨k, hk, h1k, hwf.crashOut k q hk hqsome (by omega)⟩
          · obtain ⟨k, -, h1k, h2k⟩ := hcrash
            have := hwf.hbForward a k h1k
            have := hwf.hbForward k a' h2k
            omega
      rw [hgeng] at hcr'
      have haa : a' = a := htemp.2.2.2.2 a' a base sz' sz g ow' ow l' l kd' kd pu' pu hcr' hcr
      rw [haa] at hNoCrash'
      refine ⟨a, ow, l, kd, pu, hcr, hai, ?_, ?_⟩
      · intro f cf hh df shpf hf hhb hhg haf hfi
        have hfq : f ≤ q ∨ q < f := by omega
        rcases hfq with hfql | hfql
        · by_cases hfq2 : f = q
          · subst hfq2
            rcases hqev with h | h <;> rw [h] at hf <;> cases hf
          · rcases hEnds' f (Or.inl ⟨cf, hh, df, shpf, hf, hhb.trans hhbase.symm,
              hhg.trans hgeng.symm⟩) with h1 | h1
            · exact absurd h1 hfq2
            · have := hwf.hbForward q f h1
              omega
        · exact (hqno f (.free cf hh df shpf) hf hfql hfi).1 cf hh df shpf rfl hhb
      · intro k hk hHb hak hki
        have hkq : k ≤ q ∨ q < k := by omega
        rcases hkq with hkql | hkql
        · by_cases hkq2 : k = q
          · subst hkq2
            rcases hqev with h | h <;> rw [h] at hk <;> cases hk
          · have hkq' : k < q := by omega
            exact hNoCrash' ⟨k, hk, hHb, hwf.crashOut k q hk hqsome hkq'⟩
        · exact (hqno k .crash hk hkql hki).2.2.2.1 rfl
  obtain ⟨a, ow, l, kd, pu, hcrA, hai, hfree_gt, hcrash_gt⟩ := key
  have hsz : 0 < sz := (hdisj.1 a base sz g ow l kd pu hcrA).1
  obtain ⟨-, -, hc⟩ := hdisj.2 a i base sz g ow l kd pu base sz2 gn2 ow2 l2 kd2 pu2
    hcrA hcri (by omega) (by omega) (by omega)
  rcases hc with ⟨f, ⟨cf, hh, df, shpf, hfev, hhb, hhg⟩, hHb⟩
    | ⟨f, ⟨cf, hh, df, shpf, hfev, hhb, hhg⟩, hHb⟩ | hcrash | hcrash
  · have hfi : f < i := hwf.hbForward f i hHb
    by_cases haf : a < f
    · exact hfree_gt f cf hh df shpf hfev hhb hhg haf hfi
    · have hLiveF := (htemp.1 f (.free cf hh df shpf) cf hh hfev ⟨rfl, rfl⟩).2
      obtain ⟨a', sz', ow', l', kd', pu', hcr', hHb', -, -⟩ := hLiveF
      rw [hhb, hhg] at hcr'
      have haa : a' = a := htemp.2.2.2.2 a' a base sz' sz g ow' ow l' l kd' kd pu' pu
        hcr' hcrA
      have := hwf.hbForward a' f hHb'
      omega
  · have hfa : f < a := hwf.hbForward f a hHb
    have hLiveF := (htemp.1 f (.free cf hh df shpf) cf hh hfev ⟨rfl, rfl⟩).2
    obtain ⟨a', sz', ow', l', kd', pu', hcr', hHb', -, -⟩ := hLiveF
    rw [hhb, hhg] at hcr'
    have haa : a' = i := htemp.2.2.2.2 a' i base sz' sz2 gn2 ow' ow2 l' l2 kd' kd2 pu' pu2
      hcr' hcri
    have := hwf.hbForward a' f hHb'
    omega
  · obtain ⟨k, hk, h1k, h2k⟩ := hcrash
    exact hcrash_gt k hk h1k (hwf.hbForward a k h1k) (hwf.hbForward k i h2k)
  · obtain ⟨k, -, h1k, h2k⟩ := hcrash
    have := hwf.hbForward i k h1k
    have := hwf.hbForward k a h2k
    omega

end Gabbro.Core.Goal.M1.BigB
