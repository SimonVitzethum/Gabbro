module

public import Core.Trusted.Proofs.AB.Agree.Held

/-
  The fate of an allocated cell in a run of A and the creation of a handle B finds held:
  allocation records the cell, later end steps or a crash end it, its creator stays recorded,
  and no handle is given for it after a crash that follows its creation. The leak-freedom
  agreement in `Agree/NoLeak.lean` rests on these facts at a context's end and domain switch.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- After its allocation a cell of A stays live in its place, or a later step ends it. -/
theorem alloc_fate {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {a : Nat} {c : Ctx} {base size lb : Nat} {kd : Kind} {p du : Nat} {ly : Nat → Option (Nat × Nat)} {ex : Bool}
    (ha : run[a]? = some (.alloc c base size lb kd p du ly ex shp)) :
    ∀ d, a + 1 + d ≤ run.length →
      (∃ cell, ((State.empty dom dR).after (run.take (a + 1 + d))).cells base = some cell ∧
        cell.gen = (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) ∧
        cell.state = .live) ∨
      (∃ f e, a < f ∧ f < a + 1 + d ∧ (run[f]?).bind Step.capEnded = some e ∧ e.loc = base ∧
        e.gen = (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1)) ∨
      ∃ f, a < f ∧ f < a + 1 + d ∧ run[f]? = some .crash := by
  have hal : a < run.length := (List.getElem?_eq_some_iff.mp ha).1
  intro d
  induction d with
  | zero =>
    intro _
    left
    refine ⟨⟨size, ((State.empty dom dR).after (run.take a)).dom c,
      (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1), lb, kd, p, .live, ly, ex⟩,
      ?_, rfl, rfl⟩
    rw [show a + 1 + 0 = a + 1 from rfl, after_succ _ run hal]
    rw [List.getElem?_eq_getElem hal] at ha
    rw [Option.some.inj ha, apply_alloc_cells, if_pos rfl]
  | succ d ih =>
    intro hd
    have hk : a + 1 + d < run.length := by omega
    rcases ih (by omega) with ⟨cell, hcell, hgen, hlive⟩ | ⟨f, e, h1, h2, h3, h4, h5⟩ | ⟨f, h1, h2, h3⟩
    · rw [show a + 1 + (d + 1) = a + 1 + d + 1 from rfl, after_succ _ run hk]
      have hms := allSteps_at hR.guar.memorySafe hk
      have hget : run[a + 1 + d]? = some run[a + 1 + d] := List.getElem?_eq_getElem hk
      cases hr : run[a + 1 + d] with
      | alloc c' b' s' l' k' p' d' y' x' shp =>
        rw [apply_alloc_cells]
        split
        · next hb =>
          rw [hr] at hms
          have := hms.2.1 cell (by rw [← hb]; exact hcell)
          rw [hlive] at this
          cases this
        · exact Or.inl ⟨cell, hcell, hgen, hlive⟩
      | free c' via d' shp =>
        rw [apply_free_cells]
        split
        · next hb =>
          rw [hr] at hms
          obtain ⟨_, cell', hcell', _, hg'⟩ := hms.1
          rw [← hb, hcell] at hcell'
          cases hcell'
          exact Or.inr (Or.inl ⟨a + 1 + d, via, by omega, by omega, by rw [hget, hr]; rfl, hb.symm, hg'.trans hgen⟩)
        · exact Or.inl ⟨cell, hcell, hgen, hlive⟩
      | quarantine c' via =>
        rw [apply_quarantine_cells]
        split
        · next hb =>
          rw [hr] at hms
          obtain ⟨_, cell', hcell', _, hg'⟩ := hms
          rw [← hb, hcell] at hcell'
          cases hcell'
          exact Or.inr (Or.inl ⟨a + 1 + d, via, by omega, by omega, by rw [hget, hr]; rfl, hb.symm, hg'.trans hgen⟩)
        · exact Or.inl ⟨cell, hcell, hgen, hlive⟩
      | revoke c' via =>
        rw [apply_revoke_cells]
        split
        · next hb =>
          rw [hr] at hms
          obtain ⟨_, cell', hcell', _, hg'⟩ := hms
          rw [← hb, hcell] at hcell'
          cases hcell'
          exact Or.inr (Or.inl ⟨a + 1 + d, via, by omega, by omega, by rw [hget, hr]; rfl, hb.symm, hg'.trans hgen⟩)
        · exact Or.inl ⟨cell, hcell, hgen, hlive⟩
      | crash => exact Or.inr (Or.inr ⟨a + 1 + d, by omega, by omega, by rw [hget, hr]⟩)
      | _ =>
        rw [apply_cells_other _ _ rfl]
        exact Or.inl ⟨cell, hcell, hgen, hlive⟩
    · exact Or.inr (Or.inl ⟨f, e, h1, by omega, h3, h4, h5⟩)
    · exact Or.inr (Or.inr ⟨f, h1, by omega, h3⟩)

/-- The cell of a handle B finds held at `i` was created before `i`. -/
theorem created_of_holds {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} {h : Handle} {i : Nat} (hh : (readX dom dR run).Holds c h i) :
    ∃ a size o lb kd p, (readX dom dR run).Created a h.base size h.gen o lb kd p ∧ a < i := by
  obtain ⟨s, hsi, hg, _⟩ := hh
  have hsi' := hR.hb _ _ hsi
  rcases hg with ⟨size, o, lb, kd, p, du, ly, shp, hes, _⟩ | ⟨d, a, hes⟩ | ⟨d, hes⟩ | ⟨h0, hes, hb0, hg0, _⟩ |
    ⟨c3, hs3, hes, _, hm3⟩
  rotate_left 4
  · obtain ⟨hsl, hst⟩ := reading_at (hes : (readRun (State.empty dom dR) [] run)[s]? = _)
    obtain ⟨hrr, hhs⟩ := readStep_preempt_inv hst.symm
    rw [hhs] at hm3
    obtain ⟨cap0, hcap0, hch⟩ := List.mem_map.mp hm3
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_preempt hR s
      (fun k _ r cap hr hu => created_hb hR (k + 1) k (Nat.lt_succ_self k) r cap hr hu) s (Nat.le_refl s) _ c3 cap0
      (by rw [List.getElem?_eq_getElem hsl, hrr]) hcap0
    rw [show cap0.loc = h.base from congrArg Handle.base hch, show cap0.gen = h.gen from congrArg Handle.gen hch] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩
  · exact ⟨s, size, o, lb, kd, p, ⟨c, du, ly, shp, hes⟩, hsi'⟩
  · obtain ⟨cap, a', hrs, hcap⟩ := run_grant_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap hrs rfl
    rw [show cap.loc = h.base from congrArg Handle.base hcap, show cap.gen = h.gen from congrArg Handle.gen hcap] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩
  · obtain ⟨cap, hrs, hcap⟩ := run_share_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap hrs rfl
    rw [show cap.loc = h.base from congrArg Handle.base hcap, show cap.gen = h.gen from congrArg Handle.gen hcap] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩
  · obtain ⟨via, hrs, hvia⟩ := run_protect_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ via hrs rfl
    rw [show via.loc = h.base from (congrArg Handle.base hvia).trans hb0,
      show via.gen = h.gen from (congrArg Handle.gen hvia).trans hg0] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩

/-- One step leaves the creator of a creation recorded, unless it creates the cell at that base and generation. -/
theorem apply_creator (s : State) (r : Step) (base g : Nat) :
    (Step.apply s r).creator base g = s.creator base g ∨ ∃ c₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂,
      r = .alloc c₂ base s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ ∧ (s.cells base).elim 0 (fun cell => cell.gen + 1) = g := by
  cases r with
  | alloc c₂ b₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ =>
    show (if base = b₂ ∧ g = (s.cells b₂).elim 0 (fun cell => cell.gen + 1) then c₂ else s.creator base g) = _ ∨ _
    by_cases h : base = b₂ ∧ g = (s.cells b₂).elim 0 (fun cell => cell.gen + 1)
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨_, _, _, _, _, _, _, _, shp₂, rfl, rfl⟩
    · rw [if_neg h]
      exact Or.inl rfl
  | _ => exact Or.inl rfl

/-- After a creation at step `a`, its creator stays recorded for its base and generation, unless a later step
    creates a cell at that base with that generation. -/
theorem creator_until {s₀ : State} {run : Run} {a : Nat} {c : Ctx} {base size lb : Nat} {kd : Kind} {p du : Nat}
    {ly : Nat → Option (Nat × Nat)} {ex : Bool} (ha : run[a]? = some (.alloc c base size lb kd p du ly ex shp)) :
    ∀ d, a + 1 + d ≤ run.length →
      (s₀.after (run.take (a + 1 + d))).creator base
          (((s₀.after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1)) = c ∨
      ∃ k c₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂, a < k ∧ k < a + 1 + d ∧
        run[k]? = some (.alloc c₂ base s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂) ∧
        ((s₀.after (run.take k)).cells base).elim 0 (fun cell => cell.gen + 1) =
          ((s₀.after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) := by
  have hal : a < run.length := (List.getElem?_eq_some_iff.mp ha).1
  have hra : run[a] = .alloc c base size lb kd p du ly ex shp := by
    rw [List.getElem?_eq_getElem hal] at ha
    exact Option.some.inj ha
  intro d
  induction d with
  | zero =>
    intro _
    left
    rw [show a + 1 + 0 = a + 1 from rfl, after_succ s₀ run hal, hra]
    show (if base = base ∧ _ = _ then c else _) = c
    rw [if_pos ⟨rfl, rfl⟩]
  | succ d ih =>
    intro hd
    have hkl : a + 1 + d < run.length := by omega
    rcases ih (by omega) with h | ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, h1, h2, h3, h4⟩
    · rw [show a + 1 + (d + 1) = a + 1 + d + 1 by omega, after_succ s₀ run hkl]
      rcases apply_creator (s₀.after (run.take (a + 1 + d))) run[a + 1 + d] base
          (((s₀.after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1)) with h' |
          ⟨c₃, s₃, lb₃, kd₃, p₃, du₃, ly₃, ex₃, shp₃, hr3, hg3⟩
      · exact Or.inl (h'.trans h)
      · exact Or.inr ⟨a + 1 + d, c₃, s₃, lb₃, kd₃, p₃, du₃, ly₃, ex₃, shp₃, by omega, by omega,
          by rw [List.getElem?_eq_getElem hkl, hr3], hg3⟩
    · exact Or.inr ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, h1, by omega, h3, h4⟩

/-- No event of the reading gives a handle of a cell after a crash that follows the creation of the cell: a
    crash ends every cell and every handle, and a forced exit passes on only handles held since the crash. -/
theorem gives_noCrash {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {a size o lb : Nat} {kd : CellKind} {p : Nat} {base gen : Nat}
    (hcr : (readX dom dR run).Created a base size gen o lb kd p) :
    ∀ s c h, h.base = base → h.gen = gen → (readX dom dR run).Gives c h s →
      ¬ (readX dom dR run).CrashBetween a s := by
  have hsome : ∀ n, n < run.length → ((readRun (State.empty dom dR) [] run)[n]?).isSome = true :=
    fun n hn => isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro c h hb hg hgv hcrs
  obtain ⟨f, hfB, hf1, hf2⟩ := hcrs
  have haf := hR.hb _ _ hf1
  have hfs := hR.hb _ _ hf2
  rcases hgv with ⟨size', o', lb', kd', p', du', ly', shp', hes, _⟩ | ⟨d, a', hes⟩ | ⟨d, hes⟩ | ⟨h0, hes, hb0, hg0, _⟩ |
    ⟨c'', hs, hes, _, hmem⟩
  · obtain ⟨c0, du0, ly0, shp0, hea⟩ := hcr
    rw [hb, hg] at hes
    exact reading_freshGen _ run dom a s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hea hes
  · obtain ⟨cap', a'', hrs, hcap'⟩ := run_grant_of hes
    refine noCrash_of_use hR hrs rfl (a := a) (size := size) (o := o) (lb := lb) (kd := kd) (p := p) ?_ ⟨f, hfB, hf1, hf2⟩
    rw [show cap'.loc = base from (congrArg Handle.base hcap').trans hb,
      show cap'.gen = gen from (congrArg Handle.gen hcap').trans hg]
    exact hcr
  · obtain ⟨cap', hrs, hcap'⟩ := run_share_of hes
    refine noCrash_of_use hR hrs rfl (a := a) (size := size) (o := o) (lb := lb) (kd := kd) (p := p) ?_ ⟨f, hfB, hf1, hf2⟩
    rw [show cap'.loc = base from (congrArg Handle.base hcap').trans hb,
      show cap'.gen = gen from (congrArg Handle.gen hcap').trans hg]
    exact hcr
  · obtain ⟨via, hrs, hvia⟩ := run_protect_of hes
    refine noCrash_of_use hR hrs rfl (a := a) (size := size) (o := o) (lb := lb) (kd := kd) (p := p) ?_ ⟨f, hfB, hf1, hf2⟩
    rw [show via.loc = base from ((congrArg Handle.base hvia).trans hb0).trans hb,
      show via.gen = gen from ((congrArg Handle.gen hvia).trans hg0).trans hg]
    exact hcr
  · obtain ⟨hsl, hst⟩ := reading_at (hes : (readRun (State.empty dom dR) [] run)[s]? = _)
    obtain ⟨_, hhs⟩ := readStep_preempt_inv hst.symm
    rw [hhs] at hmem
    obtain ⟨cap, hcap, hch⟩ := List.mem_map.mp hmem
    obtain ⟨g, hgs, hgive, hnone⟩ := held_inv' dom run dom s (Nat.le_of_lt hsl) c'' cap hcap
    rcases Nat.lt_trichotomy g f with hgf | hgf | hgf
    · exact hnone f hgf hfs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfB)))))))
    · subst hgf
      rcases hgive with ⟨_, _, _, _, _, _, _, shp, hes', _⟩ | ⟨_, _, hes'⟩ | ⟨_, hes'⟩ | ⟨_, hes', _⟩ | ⟨_, _, hes', _⟩ <;>
        exact absurd (hes'.symm.trans hfB) (fun h => by cases h)
    · exact ih g hgs c'' (toHandle cap) (by rw [hch]; exact hb) (by rw [hch]; exact hg) hgive
        ⟨f, hfB, hf1, hb_from_crash hgf hfB (hsome g (by omega))⟩

end Gabbro.Core.AB
