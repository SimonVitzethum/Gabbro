module

public import Core.Trusted.Proofs.AB.Agree.Held
public import Core.Trusted.Platform.Start

/-
  A and B agree on leak freedom. A handle B finds a context holding at its end is in A's list of the
  context's handles; its cell was created, and after its creation it is either still live in A's state or
  some step ended it. At the end of the context A forbids a live cell among its handles, so a step ended
  the cell before, and A orders that end before the end of the context, in happens-before.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- After its allocation a cell of A stays live in its place, or a later step ends it. -/
theorem alloc_fate {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {a : Nat} {c : Ctx} {base size lb : Nat} {kd : Kind} {p du : Nat} {ly : Nat → Option (Nat × Nat)} {ex : Bool}
    (ha : run[a]? = some (.alloc c base size lb kd p du ly ex shp) ∨
      ∃ content, run[a]? = some (.allocFresh c base size lb kd p du ly ex shp content)) :
    ∀ d, a + 1 + d ≤ run.length →
      (∃ cell, ((State.empty dom dR).after (run.take (a + 1 + d))).cells base = some cell ∧
        cell.gen = (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) ∧
        cell.state = .live) ∨
      (∃ f e, a < f ∧ f < a + 1 + d ∧ (run[f]?).bind Step.capEnded = some e ∧ e.loc = base ∧
        e.gen = (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1)) ∨
      ∃ f, a < f ∧ f < a + 1 + d ∧ (run[f]? = some .crash ∨ run[f]? = some .crashWarm) := by
  have hal : a < run.length := by
    rcases ha with ha | ⟨content, ha⟩ <;> exact (List.getElem?_eq_some_iff.mp ha).1
  intro d
  induction d with
  | zero =>
    intro _
    left
    refine ⟨⟨size, ((State.empty dom dR).after (run.take a)).dom c,
      (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1), lb, kd, p, .live, ly, ex⟩,
      ?_, rfl, rfl⟩
    rw [show a + 1 + 0 = a + 1 from rfl, after_succ _ run hal]
    rcases ha with ha | ⟨content, ha⟩ <;> rw [List.getElem?_eq_getElem hal] at ha
    · rw [Option.some.inj ha, apply_alloc_cells, if_pos rfl]
    · rw [Option.some.inj ha, apply_allocFresh_cells, if_pos rfl]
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
      | allocFresh c' b' s' l' k' p' d' y' x' shp content =>
        rw [apply_allocFresh_cells]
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
      | crash => exact Or.inr (Or.inr ⟨a + 1 + d, by omega, by omega, Or.inl (by rw [hget, hr])⟩)
      | crashWarm => exact Or.inr (Or.inr ⟨a + 1 + d, by omega, by omega, Or.inr (by rw [hget, hr])⟩)
      | restore snap =>
        exact absurd (hr ▸ List.getElem_mem hk) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap)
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
  rcases hg with ⟨size, o, lb, kd, p, du, ly, shp, hes, _⟩ |
    ⟨size, o, lb, kd, p, du, ly, shp, content, hes, _⟩ | ⟨d, a, shp2, hes⟩ | ⟨d, shp2, hes⟩ |
    ⟨h0, _, hes, hb0, hg0, _⟩ | ⟨c3, hs3, _shp, hes, _, hm3⟩
  rotate_left 5
  · obtain ⟨hsl, hst⟩ := reading_at (hes : (readRun (State.empty dom dR) [] run)[s]? = _)
    obtain ⟨hrr, hhs⟩ := readStep_preempt_inv hst.symm
    rw [hhs] at hm3
    obtain ⟨cap0, hcap0, hch⟩ := List.mem_map.mp hm3
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_preempt hR s
      (fun k _ r cap hr hu => created_hb hR (k + 1) k (Nat.lt_succ_self k) r cap hr hu) s (Nat.le_refl s) _ c3 cap0 _
      (by rw [List.getElem?_eq_getElem hsl, hrr]) hcap0
    rw [show cap0.loc = h.base from congrArg Handle.base hch, show cap0.gen = h.gen from congrArg Handle.gen hch] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩
  · exact ⟨s, size, o, lb, kd, p, Or.inl ⟨c, du, ly, shp, hes⟩, hsi'⟩
  · exact ⟨s, size, o, lb, kd, p, Or.inr ⟨c, du, ly, shp, content, hes⟩, hsi'⟩
  · obtain ⟨cap, a', _, hrs, hcap⟩ := run_grant_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap hrs rfl
    rw [show cap.loc = h.base from congrArg Handle.base hcap, show cap.gen = h.gen from congrArg Handle.gen hcap] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩
  · obtain ⟨cap, _, hrs, hcap⟩ := run_share_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap hrs rfl
    rw [show cap.loc = h.base from congrArg Handle.base hcap, show cap.gen = h.gen from congrArg Handle.gen hcap] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩
  · obtain ⟨via, hrs, hvia⟩ := run_protect_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ via hrs rfl
    rw [show via.loc = h.base from (congrArg Handle.base hvia).trans hb0,
      show via.gen = h.gen from (congrArg Handle.gen hvia).trans hg0] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩

/-- One step leaves the creator of a creation recorded, unless it creates the cell at that base and generation. -/
theorem apply_creator (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (base g : Nat) :
    (Step.apply s r).creator base g = s.creator base g ∨
    (∃ c₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂,
      r = .alloc c₂ base s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ ∧ (s.cells base).elim 0 (fun cell => cell.gen + 1) = g) ∨
    ∃ c₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ content₂,
      r = .allocFresh c₂ base s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ content₂ ∧
        (s.cells base).elim 0 (fun cell => cell.gen + 1) = g := by
  cases r with
  | alloc c₂ b₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ =>
    show (if base = b₂ ∧ g = (s.cells b₂).elim 0 (fun cell => cell.gen + 1) then c₂ else s.creator base g) = _ ∨ _
    by_cases h : base = b₂ ∧ g = (s.cells b₂).elim 0 (fun cell => cell.gen + 1)
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, shp₂, rfl, rfl⟩)
    · rw [if_neg h]
      exact Or.inl rfl
  | allocFresh c₂ b₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ content₂ =>
    show (if base = b₂ ∧ g = (s.cells b₂).elim 0 (fun cell => cell.gen + 1) then c₂ else s.creator base g) = _ ∨ _
    by_cases h : base = b₂ ∧ g = (s.cells b₂).elim 0 (fun cell => cell.gen + 1)
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, shp₂, content₂, rfl, rfl⟩)
    · rw [if_neg h]
      exact Or.inl rfl
  | restore snap => exact absurd rfl (hr snap)
  | _ => exact Or.inl rfl

/-- After a creation at step `a`, its creator stays recorded for its base and generation, unless a later step
    creates a cell at that base with that generation. -/
theorem creator_until {s₀ : State} {run : Run} {a : Nat} {c : Ctx} {base size lb : Nat} {kd : Kind} {p du : Nat}
    {ly : Nat → Option (Nat × Nat)} {ex : Bool}
    (ha : run[a]? = some (.alloc c base size lb kd p du ly ex shp) ∨
      ∃ content, run[a]? = some (.allocFresh c base size lb kd p du ly ex shp content))
    (hres : ∀ snap : Snap, Step.restore snap ∉ run) :
    ∀ d, a + 1 + d ≤ run.length →
      (s₀.after (run.take (a + 1 + d))).creator base
          (((s₀.after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1)) = c ∨
      (∃ k c₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂, a < k ∧ k < a + 1 + d ∧
        run[k]? = some (.alloc c₂ base s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂) ∧
        ((s₀.after (run.take k)).cells base).elim 0 (fun cell => cell.gen + 1) =
          ((s₀.after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1)) ∨
      ∃ k c₂ s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ content₂, a < k ∧ k < a + 1 + d ∧
        run[k]? = some (.allocFresh c₂ base s₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ content₂) ∧
        ((s₀.after (run.take k)).cells base).elim 0 (fun cell => cell.gen + 1) =
          ((s₀.after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) := by
  have hal : a < run.length := by
    rcases ha with ha | ⟨content, ha⟩ <;> exact (List.getElem?_eq_some_iff.mp ha).1
  have hra : run[a] = .alloc c base size lb kd p du ly ex shp ∨
      ∃ content, run[a] = .allocFresh c base size lb kd p du ly ex shp content := by
    rcases ha with ha | ⟨content, ha⟩
    · rw [List.getElem?_eq_getElem hal] at ha
      exact Or.inl (Option.some.inj ha)
    · rw [List.getElem?_eq_getElem hal] at ha
      exact Or.inr ⟨content, Option.some.inj ha⟩
  intro d
  induction d with
  | zero =>
    intro _
    left
    rw [show a + 1 + 0 = a + 1 from rfl, after_succ s₀ run hal]
    rcases hra with hra | ⟨content, hra⟩ <;> rw [hra]
    · show (if base = base ∧ _ = _ then c else _) = c
      rw [if_pos ⟨rfl, rfl⟩]
    · show (if base = base ∧ _ = _ then c else _) = c
      rw [if_pos ⟨rfl, rfl⟩]
  | succ d ih =>
    intro hd
    have hkl : a + 1 + d < run.length := by omega
    rcases ih (by omega) with h | ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, h1, h2, h3, h4⟩ |
      ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, content₂, h1, h2, h3, h4⟩
    · rw [show a + 1 + (d + 1) = a + 1 + d + 1 by omega, after_succ s₀ run hkl]
      rcases apply_creator (s₀.after (run.take (a + 1 + d))) run[a + 1 + d]
          (fun snap heq => hres snap (heq ▸ List.getElem_mem hkl)) base
          (((s₀.after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1)) with h' |
          ⟨c₃, s₃, lb₃, kd₃, p₃, du₃, ly₃, ex₃, shp₃, hr3, hg3⟩ |
          ⟨c₃, s₃, lb₃, kd₃, p₃, du₃, ly₃, ex₃, shp₃, content₃, hr3, hg3⟩
      · exact Or.inl (h'.trans h)
      · exact Or.inr (Or.inl ⟨a + 1 + d, c₃, s₃, lb₃, kd₃, p₃, du₃, ly₃, ex₃, shp₃, by omega, by omega,
          by rw [List.getElem?_eq_getElem hkl, hr3], hg3⟩)
      · exact Or.inr (Or.inr ⟨a + 1 + d, c₃, s₃, lb₃, kd₃, p₃, du₃, ly₃, ex₃, shp₃, content₃, by omega, by omega,
          by rw [List.getElem?_eq_getElem hkl, hr3], hg3⟩)
    · exact Or.inr (Or.inl ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, h1, by omega, h3, h4⟩)
    · exact Or.inr (Or.inr ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, content₂, h1, by omega, h3, h4⟩)

/-- On a run from an admissible start, the creator field names the allocating context of
    every live cell: the default `0` at unallocated generations never satisfies the
    creator clause of `memorySafeAt .free` for a live cell. -/
theorem creator_live {s₀ : State} (hs : AdmissibleStart s₀) {run : Run} (hres : ∀ snap : Snap, Step.restore snap ∉ run) :
    ∀ {i : Nat}, i ≤ run.length → ∀ {loc : Nat} {cell : Cell},
      ((s₀.after (run.take i)).cells loc = some cell) → cell.state = .live →
      ∃ a c' sz lb kd p du ly ex shp, a < i ∧
        (run[a]? = some (.alloc c' loc sz lb kd p du ly ex shp) ∨
          ∃ content, run[a]? = some (.allocFresh c' loc sz lb kd p du ly ex shp content)) ∧
        ((s₀.after (run.take i)).creator loc cell.gen = c') := by
  intro i
  induction i with
  | zero =>
    intro _ loc cell hcell _
    have hc : s₀.cells loc = some cell := hcell
    rw [hs.1] at hc
    cases hc
  | succ i ih =>
    intro hi loc cell hcell hlive
    have hnl : i < run.length := by omega
    have hcreator : ∀ {c' : Ctx} {sz : Nat} {lb : Label} {kd : Kind} {p du : Nat}
        {ly : Nat → Option (Nat × Nat)} {ex : Bool} {shp : Nat},
        run[i]? = some (.alloc c' loc sz lb kd p du ly ex shp) →
        (((s₀.after (run.take i)).cells loc).elim 0 (fun c0 => c0.gen + 1) = cell.gen) →
        ((s₀.after (run.take (i + 1))).creator loc cell.gen = c') := by
      intro c' sz lb kd p du ly ex shp hri helim
      have hr : run[i] = Step.alloc c' loc sz lb kd p du ly ex shp := by
        rw [List.getElem?_eq_getElem hnl] at hri
        exact Option.some.inj hri
      rw [after_succ _ run hnl, hr]
      show (if loc = loc ∧ cell.gen =
          (((s₀.after (run.take i)).cells loc).elim 0 (fun c0 => c0.gen + 1)) then c' else _) = c'
      rw [if_pos ⟨rfl, helim.symm⟩]
    rw [after_succ _ run hnl] at hcell
    have hcreatorFresh : ∀ {c' : Ctx} {sz : Nat} {lb : Label} {kd : Kind} {p du : Nat}
        {ly : Nat → Option (Nat × Nat)} {ex : Bool} {shp : Nat} {content : Loc → Nat},
        run[i]? = some (.allocFresh c' loc sz lb kd p du ly ex shp content) →
        (((s₀.after (run.take i)).cells loc).elim 0 (fun c0 => c0.gen + 1) = cell.gen) →
        ((s₀.after (run.take (i + 1))).creator loc cell.gen = c') := by
      intro c' sz lb kd p du ly ex shp content hri helim
      have hr : run[i] = Step.allocFresh c' loc sz lb kd p du ly ex shp content := by
        rw [List.getElem?_eq_getElem hnl] at hri
        exact Option.some.inj hri
      rw [after_succ _ run hnl, hr]
      show (if loc = loc ∧ cell.gen =
          (((s₀.after (run.take i)).cells loc).elim 0 (fun c0 => c0.gen + 1)) then c' else _) = c'
      rw [if_pos ⟨rfl, helim.symm⟩]
    rcases cells_before_of_after (fun snap heq => hres snap (heq ▸ List.getElem_mem hnl)) hcell hlive with ⟨cell0, hc0, hg0, hl0⟩ |
      ⟨c₂, sz, lb, kd, p, du, ly, ex, shp, hr, helim⟩ |
      ⟨c₂, sz, lb, kd, p, du, ly, ex, shp, cv, hr, helim⟩
    · obtain ⟨a, c', sz, lb, kd, p, du, ly, ex, shp, ha, hra, hcr⟩ := ih (by omega) hc0 hl0
      refine ⟨a, c', sz, lb, kd, p, du, ly, ex, shp, by omega, hra, ?_⟩
      rw [after_succ _ run hnl]
      rcases apply_creator ((s₀.after (run.take i))) run[i] (fun snap heq => hres snap (heq ▸ List.getElem_mem hnl)) loc cell.gen with
        hleft | ⟨c₃, s₃, lb₃, kd₃, p₃, du₃, ly₃, ex₃, shp₃, hr3, helim3⟩ |
        ⟨c₃, s₃, lb₃, kd₃, p₃, du₃, ly₃, ex₃, shp₃, cv₃, hr3, helim3⟩
      · rw [hg0] at hcr
        exact hleft.trans hcr
      · exfalso
        rw [hc0] at helim3
        have h3 : cell0.gen + 1 = cell.gen := helim3
        omega
      · exfalso
        rw [hc0] at helim3
        have h3 : cell0.gen + 1 = cell.gen := helim3
        omega
    · refine ⟨i, c₂, sz, lb, kd, p, du, ly, ex, shp, by omega, Or.inl ?_, ?_⟩
      · rw [List.getElem?_eq_getElem hnl, hr]
      · exact hcreator (by rw [List.getElem?_eq_getElem hnl, hr]) helim
    · refine ⟨i, c₂, sz, lb, kd, p, du, ly, ex, shp, by omega, Or.inr ⟨cv, by rw [List.getElem?_eq_getElem hnl, hr]⟩, ?_⟩
      exact hcreatorFresh (by rw [List.getElem?_eq_getElem hnl, hr]) helim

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
  rcases hgv with ⟨size', o', lb', kd', p', du', ly', shp', hes, _⟩ |
    ⟨size', o', lb', kd', p', du', ly', shp', content, hes, _⟩ | ⟨d, a', shp2, hes⟩ | ⟨d, shp2, hes⟩ |
    ⟨h0, _, hes, hb0, hg0, _⟩ | ⟨c'', hs, _shp, hes, _, hmem⟩
  · rcases hcr with ⟨c0, du0, ly0, shp0, hea⟩ | ⟨c0, du0, ly0, shp0, cv0, hea⟩
    · rw [hb, hg] at hes
      exact reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) (by omega) (Or.inl hea) (Or.inl hes)
    · rw [hb, hg] at hes
      exact reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv0 (fun _ => 0) (by omega) (Or.inr hea) (Or.inl hes)
  · rcases hcr with ⟨c0, du0, ly0, shp0, hea⟩ | ⟨c0, du0, ly0, shp0, cv0, hea⟩
    · rw [hb, hg] at hes
      exact reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) content (by omega) (Or.inl hea) (Or.inr hes)
    · rw [hb, hg] at hes
      exact reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv0 content (by omega) (Or.inr hea) (Or.inr hes)
  · obtain ⟨cap', a'', _, hrs, hcap'⟩ := run_grant_of hes
    refine noCrash_of_use hR hrs rfl (a := a) (size := size) (o := o) (lb := lb) (kd := kd) (p := p) ?_ ⟨f, hfB, hf1, hf2⟩
    rw [show cap'.loc = base from (congrArg Handle.base hcap').trans hb,
      show cap'.gen = gen from (congrArg Handle.gen hcap').trans hg]
    exact hcr
  · obtain ⟨cap', _, hrs, hcap'⟩ := run_share_of hes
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
    obtain ⟨g, hgs, hgive, hnone⟩ := held_inv' dom run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) s (Nat.le_of_lt hsl) c'' cap hcap
    rcases Nat.lt_trichotomy g f with hgf | hgf | hgf
    · rcases hfB with hfB | hfB
      · exact hnone f hgf hfs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfB)))))))
      · exact hnone f hgf hfs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfB))))))))
    · subst hgf
      rcases hfB with hfB | hfB <;>
        rcases hgive with ⟨_, _, _, _, _, _, _, shp, hes', _⟩ | ⟨_, _, _, _, _, _, _, _, _, hes', _⟩ | ⟨_, _, _, hes'⟩ |
          ⟨_, _, hes'⟩ | ⟨_, _, hes', _, _⟩ | ⟨_, _, _shp, hes', _, _⟩ <;>
        exact absurd (hes'.symm.trans hfB) (fun h => by cases h)
    · rcases hfB with hfB | hfB
      · exact ih g hgs c'' (toHandle cap) (by rw [hch]; exact hb) (by rw [hch]; exact hg) hgive
          ⟨f, Or.inl hfB, hf1, hb_from_crash hgf hfB (hsome g (by omega))⟩
      · exact ih g hgs c'' (toHandle cap) (by rw [hch]; exact hb) (by rw [hch]; exact hg) hgive
          ⟨f, Or.inr hfB, hf1, hb_from_crashWarm hgf hfB (hsome g (by omega))⟩

/-- The cell component of `NoLeak` at a step of `c` (an end or a domain switch) whose leak and race
facts are given: every cell whose handle `c` holds there has ended before, in happens-before. -/
theorem noLeak_cell {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {c : Ctx} {e : Ev} {r : Step}
    (he : (readX dom dR run).event i = some e) (hctx : e.ctx = c) (hof : e.ofHw = false)
    (hri : run[i]? = some r)
    (hnend : ((State.empty dom dR).after (run.take i)).ended c = false)
    (hleak1 : ∀ cap ∈ ((State.empty dom dR).after (run.take i)).held c, ∀ cell,
      ((State.empty dom dR).after (run.take i)).cells cap.loc = some cell → cap.gen = cell.gen →
        ((State.empty dom dR).after (run.take i)).started
          (((State.empty dom dR).after (run.take i)).creator cap.loc cap.gen) = true →
        cell.state ≠ .live)
    (hrace : ∀ f cap e, cap ∈ ((State.empty dom dR).after (run.take i)).held c →
      (run[f]?).bind Step.capEnded = some e → e.loc = cap.loc → e.gen = cap.gen → f < i →
        StepHb run f i) :
    ∀ h, (readX dom dR run).Holds c h i →
      (∀ n c' size o lb k pu du ly shp, ((readX dom dR run).event n =
        some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∨
        ∃ content, (readX dom dR run).event n =
          some (.allocFresh c' h.base size h.gen o lb k pu du ly shp content)) →
        c' = 0 ∨ ∃ s c₀ d, (readX dom dR run).event s = some (.spawn c₀ c' d) ∧ s < i ∧
          ∀ k, s < k → k < i → (readX dom dR run).event k ≠ some .crash ∧
            (readX dom dR run).event k ≠ some .crashWarm) →
      ∃ f, (readX dom dR run).Ends f h.base h.gen ∧ Hb (readX dom dR run) f i := by
  intro h hh hprog
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
  obtain ⟨cap, hcap, hch⟩ := holds_to_held hR he hctx hof hh hnend
  obtain ⟨a, size, o, lb, kd, p, hcr0, hai⟩ := created_of_holds hR hh
  obtain ⟨c', du, ly, shp', kd', ex, shp₂, hcr, hea, hra, hgen⟩ :
      ∃ c' du ly shp' kd' ex shp₂, (readX dom dR run).Created a h.base size h.gen o lb kd p ∧
        ((readX dom dR run).event a = some (.alloc c' h.base size h.gen o lb kd p du ly shp') ∨
          ∃ content, (readX dom dR run).event a = some (.allocFresh c' h.base size h.gen o lb kd p du ly shp' content)) ∧
        (run[a]? = some (.alloc c' h.base size lb kd' p du ly ex shp₂) ∨
          ∃ content, run[a]? = some (.allocFresh c' h.base size lb kd' p du ly ex shp₂ content)) ∧
        h.gen = (((State.empty dom dR).after (run.take a)).cells h.base).elim 0 (fun cell => cell.gen + 1) := by
    rcases hcr0 with ⟨c', du, ly, shp', hea⟩ | ⟨c', du, ly, shp', cv', hea⟩
    · obtain ⟨kd', ex, shp₂, hra, hgen, _⟩ := run_alloc_of hea
      exact ⟨c', du, ly, shp', kd', ex, shp₂, Or.inl ⟨c', du, ly, shp', hea⟩, Or.inl hea, Or.inl hra, hgen⟩
    · obtain ⟨kd', ex, shp₂, content₂, hra, hgen, _⟩ := run_allocFresh_of hea
      exact ⟨c', du, ly, shp', kd', ex, shp₂, Or.inr ⟨c', du, ly, shp', cv', hea⟩, Or.inr ⟨cv', hea⟩, Or.inr ⟨content₂, hra⟩, hgen⟩
  have hloc : cap.loc = h.base := congrArg Handle.base hch
  have hgn : cap.gen = h.gen := congrArg Handle.gen hch
  rcases alloc_fate hR hra (i - (a + 1)) (by omega) with ⟨cell, hcell, hcg, hlive⟩ | ⟨f, e, h1, h2, h3, h4, h5⟩ |
    ⟨f, h1, h2, h3⟩
  rotate_left 2
  · exfalso
    rw [show a + 1 + (i - (a + 1)) = i by omega] at h2
    have hsome : ∀ n, n < run.length → ((readRun (State.empty dom dR) [] run)[n]?).isSome = true :=
      fun n hn => isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
    obtain ⟨s, hsi, hg, hnl⟩ := hh
    have hsi' := hR.hb _ _ hsi
    rcases h3 with h3 | h3
    · have hfB := (crash_reading (dR := dR) (dom := dom)).mp h3
      by_cases hsf : s < f
      · exact hnl f (hb_to_crash hsf (hsome s (by omega)) hfB) (hb_from_crash h2 hfB (hsome i hil))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfB)))))))
      · have hfs : f < s := by
          rcases Nat.lt_or_ge f s with h | h
          · exact h
          · exfalso
            have hfs' : f = s := by omega
            subst hfs'
            rcases hg with ⟨_, _, _, _, _, _, _, shp, hes, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hes, _⟩ | ⟨_, _, _, hes⟩ | ⟨_, _, hes⟩ | ⟨_, _, hes, _, _⟩ | ⟨_, _, _shp, hes, _, _⟩ <;>
              exact absurd (hes.symm.trans hfB) (fun h => by cases h)
        have hcrs : (readX dom dR run).CrashBetween a s :=
          ⟨f, Or.inl hfB, hb_to_crash h1 (hsome a (by omega)) hfB, hb_from_crash hfs hfB (hsome s (by omega))⟩
        exact gives_noCrash hR hcr s c h rfl rfl hg hcrs
    · have hfB := (crashWarm_reading (dR := dR) (dom := dom)).mp h3
      by_cases hsf : s < f
      · exact hnl f (hb_to_crashWarm hsf (hsome s (by omega)) hfB) (hb_from_crashWarm h2 hfB (hsome i hil))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfB))))))))
      · have hfs : f < s := by
          rcases Nat.lt_or_ge f s with h | h
          · exact h
          · exfalso
            have hfs' : f = s := by omega
            subst hfs'
            rcases hg with ⟨_, _, _, _, _, _, _, shp, hes, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hes, _⟩ | ⟨_, _, _, hes⟩ | ⟨_, _, hes⟩ | ⟨_, _, hes, _, _⟩ | ⟨_, _, _shp, hes, _, _⟩ <;>
              exact absurd (hes.symm.trans hfB) (fun h => by cases h)
        have hcrs : (readX dom dR run).CrashBetween a s :=
          ⟨f, Or.inr hfB, hb_to_crashWarm h1 (hsome a (by omega)) hfB, hb_from_crashWarm hfs hfB (hsome s (by omega))⟩
        exact gives_noCrash hR hcr s c h rfl rfl hg hcrs
  · rw [show a + 1 + (i - (a + 1)) = i by omega] at hcell
    exfalso
    refine hleak1 cap hcap cell (by rw [hloc]; exact hcell) (by rw [hgn, hcg, hgen]) ?_ hlive
    have hcr : ((State.empty dom dR).after (run.take i)).creator cap.loc cap.gen = c' := by
      rw [hloc, hgn, hgen]
      rcases creator_until (s₀ := State.empty dom dR) hra (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (i - (a + 1)) (by omega) with hc' |
          ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, h1, h2, h3, h4⟩ |
          ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, cv₂, h1, h2, h3, h4⟩
      · rw [show a + 1 + (i - (a + 1)) = i by omega] at hc'
        exact hc'
      · exfalso
        have hek : (readX dom dR run).event k = some (.alloc c₂ h.base s₂
            ((((State.empty dom dR).after (run.take k)).cells h.base).elim 0 (fun cell => cell.gen + 1)) _ _ _ _ _ _ shp₂) :=
          reading_at_step (s₀ := State.empty dom dR) h3
        rw [h4] at hek
        rw [hgen] at hea
        rcases hea with hea | ⟨cv', hea⟩
        · exact reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) (by omega) (Or.inl hea) (Or.inl hek)
        · exact reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv' (fun _ => 0) (by omega) (Or.inr hea) (Or.inl hek)
      · exfalso
        have hek : (readX dom dR run).event k = some (.allocFresh c₂ h.base s₂
            ((((State.empty dom dR).after (run.take k)).cells h.base).elim 0 (fun cell => cell.gen + 1)) _ _ _ _ _ _ shp₂ cv₂) :=
          reading_at_step (s₀ := State.empty dom dR) h3
        rw [h4] at hek
        rw [hgen] at hea
        rcases hea with hea | ⟨cv', hea⟩
        · exact reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) cv₂ (by omega) (Or.inl hea) (Or.inr hek)
        · exact reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv' cv₂ (by omega) (Or.inr hea) (Or.inr hek)
    rw [hcr]
    rcases hprog a c' size o lb kd p du ly shp' hea with h0 | ⟨s, c₀, d, hs, hsi, hnc⟩
    · rw [h0]
      exact started_zero dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (by omega)
    · obtain ⟨hsl, hsr⟩ := reading_at (hs : (readRun (State.empty dom dR) [] run)[s]? = _)
      have hrs : run[s] = .spawn c₀ c' d := by
        revert hsr
        generalize run[s] = st
        intro hsr
        cases st <;> cases hsr
        rfl
      have hst : ((State.empty dom dR).after (run.take (s + 1))).started c' = true := by
        rw [after_succ _ run hsl, hrs]
        exact apply_spawn_started _ _ _ _
      rcases started_until (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hst i (by omega) (by omega) with h' | ⟨k, h1, h2, h3⟩
      · exact h'
      · rcases h3 with h3 | h3
        · exact absurd ((crash_reading (dR := dR) (dom := dom)).mp h3) ((hnc k (by omega) h2).1)
        · exact absurd ((crashWarm_reading (dR := dR) (dom := dom)).mp h3) ((hnc k (by omega) h2).2)
  · rw [show a + 1 + (i - (a + 1)) = i by omega] at h2
    rw [← hgen] at h5
    have hsh := hrace f cap e hcap h3 (h4.trans hloc.symm) (h5.trans hgn.symm) h2
    refine ⟨f, ?_, stepHb_read hR hsh⟩
    have hfl : f < run.length := by omega
    have hget : run[f]? = some run[f] := List.getElem?_eq_getElem hfl
    rw [hget] at h3
    revert hget h3
    generalize run[f] = st
    intro h3 hget
    cases st with
    | free c'' via d shp =>
      have h3' : via = e := Option.some.inj (h3 : some via = some e)
      subst h3'
      exact Or.inl ⟨c'', toHandle via, d, shp, ev_of_run hget, h4, h5⟩
    | quarantine c'' via shp =>
      have h3' : via = e := Option.some.inj (h3 : some via = some e)
      subst h3'
      exact Or.inr (Or.inl ⟨c'', toHandle via, shp, ev_of_run hget, h4, h5⟩)
    | revoke c'' via shp =>
      have h3' : via = e := Option.some.inj (h3 : some via = some e)
      subst h3'
      exact Or.inr (Or.inr ⟨c'', toHandle via, shp, ev_of_run hget, h4, h5⟩)
    | _ => exact absurd (h3 : none = some e) (by intro h; cases h)

/-- The lock component of `NoLeak` at a step of `c` (an end or a domain switch) whose lock and ticket
facts are given: an acquisition before it is released before it, a wait before it is answered by an
acquisition before it, unless a crash intervenes. -/
theorem noLeak_locks {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {c : Ctx} {r : Step} (hri : run[i]? = some r) (hctx : r.ctx = c) (hof : r.ofHw = false)
    (hlock : ∀ l r', ((State.empty dom dR).after (run.take i)).locks l ≠ some (c, r'))
    (htick : ∀ l, ((State.empty dom dR).after (run.take i)).ticket c l = none) :
    ∀ l r', (∀ a, (readX dom dR run).event a = some (.lockAcquire c l r') →
        Hb (readX dom dR run) a i →
        (readX dom dR run).CrashBetween a i ∨ ∃ t, Hb (readX dom dR run) a t ∧
          Hb (readX dom dR run) t i ∧ (readX dom dR run).event t = some (.lockRelease c l)) ∧
      ∀ w, (readX dom dR run).event w = some (.lockWait c l) → Hb (readX dom dR run) w i →
        (readX dom dR run).CrashBetween w i ∨ ∃ a r'', (readX dom dR run).event a =
          some (.lockAcquire c l r'') ∧ Hb (readX dom dR run) w a ∧ Hb (readX dom dR run) a i := by
  intro l r'
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
  have hss : ∀ {k : Nat} {s : Step}, run[k]? = some s →
      ((readRun (State.empty dom dR) [] run)[k]?).isSome = true :=
    fun {k s} h => by rw [reading_at_step h]; exact rfl
  refine ⟨fun a ha hai => ?_, fun w hw hwi => ?_⟩
  · by_cases hcr : (readX dom dR run).CrashBetween a i
    · exact Or.inl hcr
    · right
      by_contra hno
      push_neg at hno
      have hai' : a < i := hR.hb _ _ hai
      have hacq : run[a]? = some (.lockAcquire c l r') := run_acquire_of ha
      have hnc : ∀ t, a < t → t < i → run[t]? ≠ some .crash ∧ run[t]? ≠ some .crashWarm := by
        intro t ht1 ht2
        constructor
        · intro htc
          apply hcr
          have hkB : (readX dom dR run).event t = some .crash :=
            (crash_reading (dR := dR) (dom := dom)).mp htc
          exact ⟨t, Or.inl hkB, hb_to_crash ht1 (hss hacq) hkB, hb_from_crash ht2 hkB (hss hri)⟩
        · intro htc
          apply hcr
          have hkB : (readX dom dR run).event t = some .crashWarm :=
            (crashWarm_reading (dR := dR) (dom := dom)).mp htc
          exact ⟨t, Or.inr hkB, hb_to_crashWarm ht1 (hss hacq) hkB, hb_from_crashWarm ht2 hkB (hss hri)⟩
      have hnrel : ∀ t, a < t → t < i → run[t]? ≠ some (.lockRelease c l) := by
        intro t ht1 ht2 htr
        have htB : (readX dom dR run).event t = some (.lockRelease c l) := ev_of_run htr
        have hb1 : Hb (readX dom dR run) a t :=
          stepHb_read hR (StepHb.po ht1 hacq htr rfl rfl rfl)
        have hb2 : Hb (readX dom dR run) t i :=
          stepHb_read hR (StepHb.po ht2 htr hri hctx.symm rfl hof)
        exact hno t hb1 hb2 htB
      exact hlock l r' (held_forward hR.guar.lockDiscipline (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hacq hai' (Nat.le_of_lt hil) hnc hnrel)
  · have hwi' : w < i := hR.hb _ _ hwi
    have hrw : run[w]? = some (.lockWait c l) := by
      obtain ⟨hk, hs⟩ := reading_at (hw : (readRun (State.empty dom dR) [] run)[w]? = _)
      rw [List.getElem?_eq_getElem hk]
      revert hs
      generalize run[w] = st
      intro hs
      cases st <;> cases hs
      rfl
    obtain ⟨k, hk1, hk2, hk3⟩ := ticket_none_between dom run c l (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hil) (htick l) w hwi' hrw
    rcases hk3 with hcrash | hcrash | ⟨rk, hacq⟩
    · exact Or.inl ⟨k, Or.inl ((crash_reading (dR := dR) (dom := dom)).mp hcrash),
        hb_to_crash hk1 (hss hrw) ((crash_reading (dR := dR) (dom := dom)).mp hcrash),
        hb_from_crash hk2 ((crash_reading (dR := dR) (dom := dom)).mp hcrash) (hss hri)⟩
    · exact Or.inl ⟨k, Or.inr ((crashWarm_reading (dR := dR) (dom := dom)).mp hcrash),
        hb_to_crashWarm hk1 (hss hrw) ((crashWarm_reading (dR := dR) (dom := dom)).mp hcrash),
        hb_from_crashWarm hk2 ((crashWarm_reading (dR := dR) (dom := dom)).mp hcrash) (hss hri)⟩
    · exact Or.inr ⟨k, rk, ev_of_run hacq, stepHb_read hR (StepHb.po hk1 hrw hacq rfl rfl rfl),
        stepHb_read hR (StepHb.po hk2 hacq hri hctx.symm rfl hof)⟩

end Gabbro.Core.AB
