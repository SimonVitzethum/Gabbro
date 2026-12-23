module

public import Core.Trusted.Proofs.AB.Runtime.Reads

/-
  Two runtime axioms of B about memory hold for the reading of a crash-free code run that keeps A's
  guarantees: two allocations never create the same cell (`freshGen`: the generation recorded at a base only
  grows, and a new allocation there takes the next one), and of two overlapping cells one is freed before the
  other is created (`Disjoint`: a cell that is not freed stays recorded with its generation and extent, and
  memory safety allocates neither over it nor at its base).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem readStep_alloc_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx}
    {base size gen owner label shp : Nat} {kind : CellKind} {purpose dur : Nat} {ly : (Nat → Option (Nat × Nat))}
    (hr : readStep s evs r = .alloc c base size gen owner label kind purpose dur ly shp) :
    ∃ label' kind' layout exec shp', r = .alloc c base size label' kind' purpose dur layout exec shp' ∧
      gen = (s.cells base).elim 0 fun cell => cell.gen + 1 := by
  cases r with
  | alloc c' b sz lb kd pp du layout exec shp =>
    cases hr
    exact ⟨_, _, _, _, _, rfl, rfl⟩
  | _ => cases hr

theorem readStep_allocFresh_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx}
    {base size gen owner label shp : Nat} {kind : CellKind} {purpose dur : Nat} {ly : (Nat → Option (Nat × Nat))}
    {content : Loc → Nat}
    (hr : readStep s evs r = .allocFresh c base size gen owner label kind purpose dur ly shp content) :
    ∃ label' kind' layout exec shp' content', r = .allocFresh c base size label' kind' purpose dur layout exec shp' content' ∧
      gen = (s.cells base).elim 0 fun cell => cell.gen + 1 := by
  cases r with
  | allocFresh c' b sz lb kd pp du layout exec shp content' =>
    cases hr
    exact ⟨_, _, _, _, _, _, rfl, rfl⟩
  | _ => cases hr

theorem readStep_free {s : State} {evs : List Ev} {c : Ctx} {via : Cap} {d shp : Nat} :
    readStep s evs (.free c via d shp) = .free c (toHandle via) d shp := rfl

theorem apply_alloc_cells (s : State) (c : Ctx) (b size : Nat) (label : Label) (kind : Kind) (purpose dur : Nat)
    (layout : Nat → Option (Nat × Nat)) (exec : Bool) (x shp : Nat) :
    (Step.apply s (.alloc c b size label kind purpose dur layout exec shp)).cells x =
      if x = b then some ⟨size, s.dom c, (s.cells b).elim 0 (fun cell => cell.gen + 1), label, kind, purpose,
        .live, layout, exec⟩
      else s.cells x := rfl

theorem apply_allocFresh_cells (s : State) (c : Ctx) (b size : Nat) (label : Label) (kind : Kind) (purpose dur : Nat)
    (layout : Nat → Option (Nat × Nat)) (exec : Bool) (x shp : Nat) (content : Loc → Nat) :
    (Step.apply s (.allocFresh c b size label kind purpose dur layout exec shp content)).cells x =
      if x = b then some ⟨size, s.dom c, (s.cells b).elim 0 (fun cell => cell.gen + 1), label, kind, purpose,
        .live, layout, exec⟩
      else s.cells x := rfl

theorem apply_free_cells (s : State) (c : Ctx) (via : Cap) (dur x shp : Nat) :
    (Step.apply s (.free c via dur shp)).cells x =
      if x = via.loc then (s.cells via.loc).map fun (cell : Cell) => { cell with state := .freed } else s.cells x :=
  rfl

theorem apply_quarantine_cells (s : State) (c : Ctx) (via : Cap) (x : Nat) :
    (Step.apply s (.quarantine c via shp)).cells x =
      if x = via.loc then (s.cells via.loc).map fun (cell : Cell) => { cell with state := .quarantined }
      else s.cells x := rfl

theorem apply_revoke_cells (s : State) (c : Ctx) (via : Cap) (x : Nat) :
    (Step.apply s (.revoke c via shp)).cells x =
      if x = via.loc then (s.cells via.loc).map fun (cell : Cell) => { cell with state := .quarantined }
      else s.cells x := rfl

theorem apply_crash_cells (s : State) (x : Nat) :
    (Step.apply s .crash).cells x = (s.cells x).map fun (cell : Cell) => { cell with state := .freed } := rfl

theorem apply_crashWarm_cells (s : State) (x : Nat) :
    (Step.apply s .crashWarm).cells x = (s.cells x).map fun (cell : Cell) => { cell with state := .freed } := rfl

/-- Whether a step changes the cell table. -/
def touchesCells : Step → Bool
  | .alloc .. | .allocFresh .. | .free .. | .quarantine .. | .revoke .. | .crash | .crashWarm | .restore .. => true
  | _ => false

theorem apply_cells_other (s : State) (r : Step) (h : touchesCells r = false) : (Step.apply s r).cells = s.cells := by
  cases r <;> first | rfl | cases h

/-- The cell recorded at `base` carries generation `g` or a newer one. -/
def GenAtLeast (base g : Nat) (s : State) : Prop := ∃ cell, s.cells base = some cell ∧ g ≤ cell.gen

theorem apply_genAtLeast {base g : Nat} (s : State) (r : Step)
    (hr : ∀ snap : Snap, r ≠ .restore snap) (h : GenAtLeast base g s) :
    GenAtLeast base g (Step.apply s r) := by
  obtain ⟨cell, hc, hg⟩ := h
  cases ht : touchesCells r with
  | false => exact ⟨cell, by rw [apply_cells_other s r ht]; exact hc, hg⟩
  | true =>
    cases r with
    | alloc c b size label kind purpose dur layout exec shp =>
      unfold GenAtLeast
      rw [apply_alloc_cells]
      split
      · next hb =>
        subst hb
        refine ⟨_, rfl, ?_⟩
        rw [hc]
        show g ≤ cell.gen + 1
        omega
      · exact ⟨cell, hc, hg⟩
    | allocFresh c b size label kind purpose dur layout exec shp content =>
      unfold GenAtLeast
      rw [apply_allocFresh_cells]
      split
      · next hb =>
        subst hb
        refine ⟨_, rfl, ?_⟩
        rw [hc]
        show g ≤ cell.gen + 1
        omega
      · exact ⟨cell, hc, hg⟩
    | free c via dur shp =>
      unfold GenAtLeast
      rw [apply_free_cells]
      split
      · next hb =>
        subst hb
        rw [hc]
        exact ⟨_, rfl, hg⟩
      · exact ⟨cell, hc, hg⟩
    | quarantine c via =>
      unfold GenAtLeast
      rw [apply_quarantine_cells]
      split
      · next hb =>
        subst hb
        rw [hc]
        exact ⟨_, rfl, hg⟩
      · exact ⟨cell, hc, hg⟩
    | revoke c via =>
      unfold GenAtLeast
      rw [apply_revoke_cells]
      split
      · next hb =>
        subst hb
        rw [hc]
        exact ⟨_, rfl, hg⟩
      · exact ⟨cell, hc, hg⟩
    | crash =>
      unfold GenAtLeast
      rw [apply_crash_cells, hc]
      exact ⟨_, rfl, hg⟩
    | crashWarm =>
      unfold GenAtLeast
      rw [apply_crashWarm_cells, hc]
      exact ⟨_, rfl, hg⟩
    | restore snap => exact absurd rfl (hr snap)
    | _ => cases ht

/-- The cell `(base, gen)` of extent `size` is recorded and not freed. -/
def Alive (base gen size : Nat) (s : State) : Prop :=
  ∃ cell, s.cells base = some cell ∧ cell.gen = gen ∧ cell.size = size ∧ cell.state ≠ .freed

/-- A memory-safe step keeps a cell that is not freed, unless it is the free of that cell or a crash. -/
theorem apply_alive {base g sz : Nat} {s : State} {r : Step} (h : Alive base g sz s)
    (hr : ∀ snap : Snap, r ≠ .restore snap) (hms : memorySafeAt s r) :
    Alive base g sz (Step.apply s r) ∨ (∃ c via d shp, r = .free c via d shp ∧ via.loc = base ∧ via.gen = g) ∨
      (r = .crash ∨ r = .crashWarm) := by
  obtain ⟨cell, hc, hg, hsz, hst⟩ := h
  cases ht : touchesCells r with
  | false => exact Or.inl ⟨cell, by rw [apply_cells_other s r ht]; exact hc, hg, hsz, hst⟩
  | true =>
    cases r with
    | alloc c b size label kind purpose dur layout exec shp =>
      left
      unfold Alive
      rw [apply_alloc_cells]
      split
      · next hb =>
        subst hb
        exact absurd (hms.2.1 cell hc) hst
      · exact ⟨cell, hc, hg, hsz, hst⟩
    | allocFresh c b size label kind purpose dur layout exec shp content =>
      left
      unfold Alive
      rw [apply_allocFresh_cells]
      split
      · next hb =>
        subst hb
        exact absurd (hms.2.1 cell hc) hst
      · exact ⟨cell, hc, hg, hsz, hst⟩
    | free c via dur shp =>
      by_cases hb : base = via.loc
      · subst hb
        obtain ⟨cell', hc', hgen⟩ : ∃ cell', s.cells via.loc = some cell' ∧ via.gen = cell'.gen := by
          rcases hms with ⟨⟨_, cell', hc', _, hgen⟩, _⟩ | ⟨_, _, cell', hc', _, hgen⟩ <;> exact ⟨cell', hc', hgen⟩
        rw [hc] at hc'
        cases hc'
        exact Or.inr (Or.inl ⟨c, via, dur, shp, rfl, rfl, hgen.trans hg⟩)
      · left
        unfold Alive
        rw [apply_free_cells, ite_eq_right_iff.mpr (fun h => absurd h hb)]
        exact ⟨cell, hc, hg, hsz, hst⟩
    | quarantine c via =>
      left
      unfold Alive
      rw [apply_quarantine_cells]
      split
      · next hb =>
        subst hb
        rw [hc]
        exact ⟨_, rfl, hg, hsz, fun h => by cases h⟩
      · exact ⟨cell, hc, hg, hsz, hst⟩
    | revoke c via =>
      left
      unfold Alive
      rw [apply_revoke_cells]
      split
      · next hb =>
        subst hb
        rw [hc]
        exact ⟨_, rfl, hg, hsz, fun h => by cases h⟩
      · exact ⟨cell, hc, hg, hsz, hst⟩
    | crash => exact Or.inr (Or.inr (Or.inl rfl))
    | crashWarm => exact Or.inr (Or.inr (Or.inr rfl))
    | restore snap => exact absurd rfl (hr snap)
    | _ => cases ht

theorem after_succ (s₀ : State) (run : Run) {n : Nat} (hn : n < run.length) :
    s₀.after (run.take (n + 1)) = Step.apply (s₀.after (run.take n)) run[n] := by
  rw [take_succ_get hn, after_snoc]

/-- A cell created at step `a` is, at every later point, still recorded and not freed, or freed by a step
    between, or a crash lies between. -/
theorem alive_or_freed {s₀ : State} {run : Run} (hms : MemorySafe s₀ run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {a base g sz : Nat}
    (h0 : Alive base g sz (s₀.after (run.take (a + 1)))) :
    ∀ k, a + 1 + k ≤ run.length → Alive base g sz (s₀.after (run.take (a + 1 + k))) ∨
      (∃ f c via d shp, a < f ∧ f < a + 1 + k ∧ run[f]? = some (.free c via d shp) ∧ via.loc = base ∧ via.gen = g) ∨
      ∃ f, a < f ∧ f < a + 1 + k ∧ (run[f]? = some .crash ∨ run[f]? = some .crashWarm) := by
  intro k
  induction k with
  | zero => exact fun _ => Or.inl h0
  | succ k ih =>
    intro hk
    have hn : a + 1 + k < run.length := by omega
    have heq : a + 1 + (k + 1) = a + 1 + k + 1 := rfl
    rcases ih (by omega) with hal | ⟨f, c, via, d, shp, hf1, hf2, hfr, hloc, hgen⟩ | ⟨f, hf1, hf2, hfr⟩
    · rw [heq, after_succ s₀ run hn]
      rcases apply_alive hal (fun snap heq => hres snap (heq ▸ List.getElem_mem hn)) (allSteps_at hms hn) with hal' | ⟨c, via, d, shp, hr, hloc, hgen⟩ | hr
      · exact Or.inl hal'
      · exact Or.inr (Or.inl ⟨a + 1 + k, c, via, d, shp, by omega, by omega,
          by rw [List.getElem?_eq_getElem hn, hr], hloc, hgen⟩)
      · rcases hr with hr | hr
        · exact Or.inr (Or.inr ⟨a + 1 + k, by omega, by omega, Or.inl (by rw [List.getElem?_eq_getElem hn, hr])⟩)
        · exact Or.inr (Or.inr ⟨a + 1 + k, by omega, by omega, Or.inr (by rw [List.getElem?_eq_getElem hn, hr])⟩)
    · exact Or.inr (Or.inl ⟨f, c, via, d, shp, hf1, by omega, hfr, hloc, hgen⟩)
    · exact Or.inr (Or.inr ⟨f, hf1, by omega, hfr⟩)

/-- The reading's allocation at `a` is the allocation of step `a`, which leaves its cell recorded, live, of
    its generation and extent. -/
theorem reading_alloc {s₀ : State} {run : Run} {a : Nat} {c : Ctx} {base size gen owner label shp : Nat}
    {kind : CellKind} {purpose dur : Nat} {ly : (Nat → Option (Nat × Nat))}
    (h : (readRun s₀ [] run)[a]? = some (.alloc c base size gen owner label kind purpose dur ly shp)) :
    ∃ ha : a < run.length, (∃ label' kind' layout exec shp',
      run[a] = .alloc c base size label' kind' purpose dur layout exec shp') ∧
      gen = ((s₀.after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) ∧
      Alive base gen size (s₀.after (run.take (a + 1))) := by
  obtain ⟨ha, he⟩ := reading_at h
  obtain ⟨label', kind', layout, exec, shp', hr, hgen⟩ := readStep_alloc_inv he.symm
  refine ⟨ha, ⟨label', kind', layout, exec, shp', hr⟩, hgen, ?_⟩
  rw [after_succ s₀ run ha, hr]
  unfold Alive
  rw [apply_alloc_cells, if_pos rfl]
  exact ⟨_, rfl, hgen.symm, rfl, fun h => by cases h⟩

theorem reading_allocFresh {s₀ : State} {run : Run} {a : Nat} {c : Ctx} {base size gen owner label shp : Nat}
    {kind : CellKind} {purpose dur : Nat} {ly : (Nat → Option (Nat × Nat))} {content : Loc → Nat}
    (h : (readRun s₀ [] run)[a]? = some (.allocFresh c base size gen owner label kind purpose dur ly shp content)) :
    ∃ ha : a < run.length, (∃ label' kind' layout exec shp' content',
      run[a] = .allocFresh c base size label' kind' purpose dur layout exec shp' content') ∧
      gen = ((s₀.after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) ∧
      Alive base gen size (s₀.after (run.take (a + 1))) := by
  obtain ⟨ha, he⟩ := reading_at h
  obtain ⟨label', kind', layout, exec, shp', content', hr, hgen⟩ := readStep_allocFresh_inv he.symm
  refine ⟨ha, ⟨label', kind', layout, exec, shp', content', hr⟩, hgen, ?_⟩
  rw [after_succ s₀ run ha, hr]
  unfold Alive
  rw [apply_allocFresh_cells, if_pos rfl]
  exact ⟨_, rfl, hgen.symm, rfl, fun h => by cases h⟩

theorem fresh_lt {s₀ : State} {run : Run} {a b : Nat} {c₁ c₂ : Ctx} {base s₁ s₂ g o₁ o₂ l₁ l₂ : Nat}
    {k₁ k₂ : CellKind} {p₁ p₂ d₁ d₂ q₁ q₂ : Nat} {y₁ y₂ : (Nat → Option (Nat × Nat))}
    {content₁ content₂ : Loc → Nat} (hres : ∀ snap : Snap, .restore snap ∉ run) (hab : a < b)
    (ha : (readRun s₀ [] run)[a]? = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) ∨
      (readRun s₀ [] run)[a]? = some (.allocFresh c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁ content₁))
    (hb : (readRun s₀ [] run)[b]? = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) ∨
      (readRun s₀ [] run)[b]? = some (.allocFresh c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂ content₂)) : False := by
  rcases ha with h | h <;> rcases hb with h2 | h2 <;>
    (first
      | (obtain ⟨_, _, _, ⟨cell, hc, hg, _, _⟩⟩ := reading_alloc h
         obtain ⟨hbl, _, hgb, _⟩ := reading_alloc h2)
      | (obtain ⟨_, _, _, ⟨cell, hc, hg, _, _⟩⟩ := reading_alloc h
         obtain ⟨hbl, _, hgb, _⟩ := reading_allocFresh h2)
      | (obtain ⟨_, _, _, ⟨cell, hc, hg, _, _⟩⟩ := reading_allocFresh h
         obtain ⟨hbl, _, hgb, _⟩ := reading_alloc h2)
      | (obtain ⟨_, _, _, ⟨cell, hc, hg, _, _⟩⟩ := reading_allocFresh h
         obtain ⟨hbl, _, hgb, _⟩ := reading_allocFresh h2)) <;>
    (have hge : GenAtLeast base g (s₀.after (run.take (a + 1))) := ⟨cell, hc, by omega⟩
     obtain ⟨cell', hc', hg'⟩ :=
       after_take_mono (Q := GenAtLeast base g) (fun s r hr h => apply_genAtLeast s r hr h) s₀ run hres
         (by omega : a + 1 ≤ b) hge
     rw [hc'] at hgb
     have : g = cell'.gen + 1 := hgb
     omega)

/-- No two allocations of the reading create the same cell, fresh (unzeroed) ones included. -/
theorem reading_freshGenG (s₀ : State) (run : Run) (dom : Ctx → Nat)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ content₁ content₂, a ≠ b →
      ((Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)).event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) ∨
        (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)).event a = some (.allocFresh c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁ content₁)) →
      ((Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)).event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) ∨
        (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)).event b = some (.allocFresh c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂ content₂)) → False := by
  intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ content₁ content₂ hne ha hb
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact fresh_lt hres hlt ha hb
  · exact fresh_lt hres hlt hb ha

/-- Two allocations of one base and generation in the reading are one event. -/
def FreshGen (x : Execution) : Prop :=
  ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ content₁ content₂, a ≠ b →
    (x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) ∨
      x.event a = some (.allocFresh c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁ content₁)) →
    (x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) ∨
      x.event b = some (.allocFresh c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂ content₂)) →
      False

end Gabbro.Core.AB
