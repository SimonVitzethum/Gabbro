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

variable {dR : Option (Nat × Nat)}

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
    (Step.apply s (.quarantine c via)).cells x =
      if x = via.loc then (s.cells via.loc).map fun (cell : Cell) => { cell with state := .quarantined }
      else s.cells x := rfl

theorem apply_revoke_cells (s : State) (c : Ctx) (via : Cap) (x : Nat) :
    (Step.apply s (.revoke c via)).cells x =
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
        obtain ⟨⟨_, cell', hc', _, hgen⟩, _⟩ := hms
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
      ((Execution.ofList (readRun s₀ [] run) dom dR).event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) ∨
        (Execution.ofList (readRun s₀ [] run) dom dR).event a = some (.allocFresh c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁ content₁)) →
      ((Execution.ofList (readRun s₀ [] run) dom dR).event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) ∨
        (Execution.ofList (readRun s₀ [] run) dom dR).event b = some (.allocFresh c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂ content₂)) → False := by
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

/-- No two allocations of the reading create the same cell. -/
theorem reading_freshGen (s₀ : State) (run : Run) (dom : Ctx → Nat)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    FreshGen (Execution.ofList (readRun s₀ [] run) dom dR) := by
  intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ content₁ content₂ hne ha hb
  exact reading_freshGenG s₀ run dom hres a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ content₁ content₂ hne ha hb

/-- Of two overlapping cells of the reading, the earlier is freed before the later is created, or a crash lies
    between them. -/
theorem disjoint_lt {s₀ : State} {run : Run} (dom : Ctx → Nat) (hms : MemorySafe s₀ run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {a b : Nat}
    {b1 s1 g1 o1 l1 p1 b2 s2 g2 o2 l2 p2 : Nat} {k1 k2 : CellKind} (hab : a < b)
    (ha : (Execution.ofList (readRun s₀ [] run) dom dR).Created a b1 s1 g1 o1 l1 k1 p1)
    (hb : (Execution.ofList (readRun s₀ [] run) dom dR).Created b b2 s2 g2 o2 l2 k2 p2)
    (h1 : b1 < b2 + s2) (h2 : b2 < b1 + s1) :
    (∃ f, (Execution.ofList (readRun s₀ [] run) dom dR).Frees f b1 g1 ∧
      Hb (Execution.ofList (readRun s₀ [] run) dom dR) f b) ∨
      (Execution.ofList (readRun s₀ [] run) dom dR).CrashBetween a b := by
  have hea' : ∃ ca da ya qa, (readRun s₀ [] run)[a]? = some (.alloc ca b1 s1 g1 o1 l1 k1 p1 da ya qa) ∨
      ∃ content, (readRun s₀ [] run)[a]? = some (.allocFresh ca b1 s1 g1 o1 l1 k1 p1 da ya qa content) := by
    rcases ha with ⟨ca, da, ya, qa, hea⟩ | ⟨ca, da, ya, qa, contenta, hea⟩
    · exact ⟨ca, da, ya, qa, Or.inl hea⟩
    · exact ⟨ca, da, ya, qa, Or.inr ⟨contenta, hea⟩⟩
  obtain ⟨ca, da, ya, qa, hea'⟩ := hea'
  have heb' : ∃ cb db yb qb, (readRun s₀ [] run)[b]? = some (.alloc cb b2 s2 g2 o2 l2 k2 p2 db yb qb) ∨
      ∃ content, (readRun s₀ [] run)[b]? = some (.allocFresh cb b2 s2 g2 o2 l2 k2 p2 db yb qb content) := by
    rcases hb with ⟨cb, db, yb, qb, heb⟩ | ⟨cb, db, yb, qb, contentb, heb⟩
    · exact ⟨cb, db, yb, qb, Or.inl heb⟩
    · exact ⟨cb, db, yb, qb, Or.inr ⟨contentb, heb⟩⟩
  obtain ⟨cb, db, yb, qb, heb'⟩ := heb'
  have halive : Alive b1 g1 s1 (s₀.after (run.take (a + 1))) := by
    rcases hea' with h | ⟨cv, h⟩
    · obtain ⟨_, _, _, hA⟩ := reading_alloc h
      exact hA
    · obtain ⟨_, _, _, hA⟩ := reading_allocFresh h
      exact hA
  have hdisj : ∀ b' cell, (s₀.after (run.take b)).cells b' = some cell → cell.state ≠ .freed →
      b' + cell.size ≤ b2 ∨ b2 + s2 ≤ b' := by
    rcases heb' with h | ⟨cv, h⟩
    · obtain ⟨hbl, ⟨lb, kb, layb, exb, shb, hrb⟩, _, _⟩ := reading_alloc h
      have hmsb := allSteps_at hms hbl
      rw [hrb] at hmsb
      obtain ⟨hd, _, _⟩ := hmsb
      exact hd
    · obtain ⟨hbl, ⟨lb, kb, layb, exb, shb, cv2, hrb⟩, _, _⟩ := reading_allocFresh h
      have hmsb := allSteps_at hms hbl
      rw [hrb] at hmsb
      obtain ⟨hd, _, _⟩ := hmsb
      exact hd
  have hbLen : b < run.length := by
    rcases heb' with h | ⟨cv, h⟩
    · obtain ⟨hbl, _, _, _⟩ := reading_alloc h
      exact hbl
    · obtain ⟨hbl, _, _, _⟩ := reading_allocFresh h
      exact hbl
  have hk : a + 1 + (b - a - 1) = b := by omega
  have hst := alive_or_freed hms hres halive (b - a - 1) (by omega)
  rw [hk] at hst
  rcases hst with ⟨cell, hc, _, hsz, hstate⟩ | ⟨f, c, via, d, shp, hf1, hf2, hfr, hloc, hgen⟩ | ⟨f, hf1, hf2, hfr⟩
  rotate_left 2
  · have hfl : f < run.length := by omega
    have hevf : (readRun s₀ [] run)[f]? = some .crash := by
      rw [readRun_get s₀ run f hfl]
      rw [List.getElem?_eq_getElem hfl] at hfr
      rw [Option.some.inj hfr]
      rfl
    exact Or.inr ⟨f, Or.inl hevf, hb_to_crash hf1 (by rcases hea' with h | ⟨cv, h⟩ <;> simp only [h, Option.isSome_some]) hevf,
      hb_from_crash hf2 hevf (by rcases heb' with h | ⟨cv, h⟩ <;> simp only [h, Option.isSome_some])⟩
  · exfalso
    rcases hdisj b1 cell hc hstate with h | h
    · rw [hsz] at h
      exact absurd h (Nat.not_le.mpr h2)
    · exact absurd h (Nat.not_le.mpr h1)
  · have hfl : f < run.length := by omega
    have hevf : (readRun s₀ [] run)[f]? = some (.free c (toHandle via) d shp) := by
      rw [readRun_get s₀ run f hfl]
      rw [List.getElem?_eq_getElem hfl] at hfr
      rw [Option.some.inj hfr]
      rfl
    refine Or.inl ⟨f, ⟨c, toHandle via, d, shp, hevf, hloc, hgen⟩, Hb.sw (Or.inr (Or.inl ⟨hf2, ?_⟩))⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, toHandle via, d, s1, a, shp, cb, b2, s2, g2, o2, l2, k2, p2, db, yb, hevf, hf1,
        ⟨ca, o1, l1, k1, p1, da, qa, ya, ?_, ?_⟩, qb, ?_, ?_, ?_⟩)))))
    · rcases hea' with h | ⟨cv, h⟩
      · exact Or.inl (by
          show (readRun s₀ [] run)[a]? = some (.alloc ca via.loc s1 via.gen o1 l1 k1 p1 da ya qa)
          rw [hloc, hgen]; exact h)
      · exact Or.inr ⟨cv, by
          show (readRun s₀ [] run)[a]? = some (.allocFresh ca via.loc s1 via.gen o1 l1 k1 p1 da ya qa cv)
          rw [hloc, hgen]; exact h⟩
    · intro a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' haa' hai'
      refine ⟨fun heq' => ?_, fun content heq' => ?_⟩
      · have heq'' : (Execution.ofList (readRun s₀ [] run) dom dR).event a' =
            some (.alloc c'' via.loc sz'' via.gen o'' l'' k'' p'' d'' ly'' shp'') := heq'
        rw [hloc, hgen] at heq''
        rcases hea' with h | ⟨cv, h⟩
        · exact reading_freshGenG s₀ run dom hres a a' ca c'' b1 s1 sz'' g1 o1 o'' l1 l'' k1 k'' p1 p''
            da d'' ya ly'' qa shp'' (fun _ => 0) (fun _ => 0) (by omega) (Or.inl h) (Or.inl heq'')
        · exact reading_freshGenG s₀ run dom hres a a' ca c'' b1 s1 sz'' g1 o1 o'' l1 l'' k1 k'' p1 p''
            da d'' ya ly'' qa shp'' cv (fun _ => 0) (by omega) (Or.inr h) (Or.inl heq'')
      · have heq'' : (Execution.ofList (readRun s₀ [] run) dom dR).event a' =
            some (.allocFresh c'' via.loc sz'' via.gen o'' l'' k'' p'' d'' ly'' shp'' content) := heq'
        rw [hloc, hgen] at heq''
        rcases hea' with h | ⟨cv, h⟩
        · exact reading_freshGenG s₀ run dom hres a a' ca c'' b1 s1 sz'' g1 o1 o'' l1 l'' k1 k'' p1 p''
            da d'' ya ly'' qa shp'' (fun _ => 0) content (by omega) (Or.inl h) (Or.inr heq'')
        · exact reading_freshGenG s₀ run dom hres a a' ca c'' b1 s1 sz'' g1 o1 o'' l1 l'' k1 k'' p1 p''
            da d'' ya ly'' qa shp'' cv content (by omega) (Or.inr h) (Or.inr heq'')
    · rcases heb' with h | ⟨cv, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨cv, h⟩
        ⟨ca, o1, l1, k1, p1, da, qa, ya, ?_, ?_⟩, qb, heb', ?_, ?_⟩)))))
    · show (readRun s₀ [] run)[a]? = some (.alloc ca via.loc s1 via.gen o1 l1 k1 p1 da ya qa)
      rw [hloc, hgen]
      exact hea'
    · intro a' c'' sz'' o'' l'' k'' p'' d'' q'' ly'' haa' _ heq'
      have heq'' : (Execution.ofList (readRun s₀ [] run) dom dR).event a' =
          some (.alloc c'' via.loc sz'' via.gen o'' l'' k'' p'' d'' ly'' q'') := heq'
      rw [hloc, hgen] at heq''
      exact reading_freshGen s₀ run dom hres a a' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hea' heq''
    · show b2 < via.loc + s1
      rw [hloc]
      exact h2
    · show via.loc < b2 + s2
      rw [hloc]
      exact h1

/-- Of two overlapping cells of the reading, one is freed before the other is created. -/
theorem reading_disjoint {s₀ : State} {run : Run} (dom : Ctx → Nat) (hms : MemorySafe s₀ run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    Disjoint (Execution.ofList (readRun s₀ [] run) dom dR) := by
  have hsize : ∀ a b s g o l k p,
      (Execution.ofList (readRun s₀ [] run) dom dR).Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b1 s1 g1 o1 l1 k1 p1 ha
    rcases ha with ⟨ca, da, ya, qa, hea⟩ | ⟨ca, da, ya, qa, cva, hea⟩
    · have hea' : (readRun s₀ [] run)[a]? = some (.alloc ca b1 s1 g1 o1 l1 k1 p1 da ya qa) := hea
      obtain ⟨halt, ⟨_, _, _, _, _, hrb⟩, _, _⟩ := reading_alloc hea'
      have hmsa := allSteps_at hms halt
      rw [hrb] at hmsa
      obtain ⟨_, _, _, hpos, hbnd, _, _⟩ := hmsa
      exact ⟨hpos, hbnd⟩
    · have hea' : (readRun s₀ [] run)[a]? =
          some (.allocFresh ca b1 s1 g1 o1 l1 k1 p1 da ya qa cva) := hea
      obtain ⟨halt, ⟨_, _, _, _, _, _, hrb⟩, _, _⟩ := reading_allocFresh hea'
      have hmsa := allSteps_at hms halt
      rw [hrb] at hmsa
      obtain ⟨_, _, _, hpos, hbnd, _, _⟩ := hmsa
      exact ⟨hpos, hbnd⟩
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
  have hpos1 : 0 < s1 := by
    rcases ha with ⟨ca, da, ya, qa, hea⟩ | ⟨ca, da, ya, qa, cva, hea⟩
    · have hea' : (readRun s₀ [] run)[a]? = some (.alloc ca b1 s1 g1 o1 l1 k1 p1 da ya qa) := hea
      obtain ⟨halt, ⟨_, _, _, _, _, hrb⟩, _, _⟩ := reading_alloc hea'
      have hmsa := allSteps_at hms halt
      rw [hrb] at hmsa
      obtain ⟨_, _, _, hpos, _, _, _⟩ := hmsa
      exact hpos
    · have hea' : (readRun s₀ [] run)[a]? =
          some (.allocFresh ca b1 s1 g1 o1 l1 k1 p1 da ya qa cva) := hea
      obtain ⟨halt, ⟨_, _, _, _, _, _, hrb⟩, _, _⟩ := reading_allocFresh hea'
      have hmsa := allSteps_at hms halt
      rw [hrb] at hmsa
      obtain ⟨_, _, _, hpos, _, _, _⟩ := hmsa
      exact hpos
  have hpos2 : 0 < s2 := by
    rcases hb with ⟨cb, db, yb, qb, heb⟩ | ⟨cb, db, yb, qb, cvb, heb⟩
    · have heb' : (readRun s₀ [] run)[b]? = some (.alloc cb b2 s2 g2 o2 l2 k2 p2 db yb qb) := heb
      obtain ⟨hblt, ⟨_, _, _, _, _, hrb⟩, _, _⟩ := reading_alloc heb'
      have hmsb := allSteps_at hms hblt
      rw [hrb] at hmsb
      obtain ⟨_, _, _, hpos, _, _, _⟩ := hmsb
      exact hpos
    · have heb' : (readRun s₀ [] run)[b]? =
          some (.allocFresh cb b2 s2 g2 o2 l2 k2 p2 db yb qb cvb) := heb
      obtain ⟨hblt, ⟨_, _, _, _, _, _, hrb⟩, _, _⟩ := reading_allocFresh heb'
      have hmsb := allSteps_at hms hblt
      rw [hrb] at hmsb
      obtain ⟨_, _, _, hpos, _, _, _⟩ := hmsb
      exact hpos
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rcases disjoint_lt dom hms hres hlt ha hb h1 h2 with h | h
    · exact ⟨hpos1, hpos2, Or.inl h⟩
    · exact ⟨hpos1, hpos2, Or.inr (Or.inr (Or.inl h))⟩
  · rcases disjoint_lt dom hms hres hlt hb ha (by omega) (by omega) with h | h
    · exact ⟨hpos1, hpos2, Or.inr (Or.inl h)⟩
    · exact ⟨hpos1, hpos2, Or.inr (Or.inr (Or.inr h))⟩

/-- A step keeps the record of a word a context wrote unless it creates a cell covering the word without keeping
    its contents, erases a cell covering it, is a fault zeroing it, or is a crash and the word lies outside the
    durable region. -/
theorem apply_written_keep (s : State) (r : Step) {x : Ctx × Loc}
    (hr : ∀ snap : Snap, r ≠ .restore snap) (h : x ∈ s.written) :
    x ∈ (Step.apply s r).written ∨
      (∃ c b size lb kd p du ly ex shp, r = .alloc c b size lb kd p du ly ex shp ∧ s.keeps c b size lb kd ex = false ∧
        b ≤ x.2 ∧ x.2 < b + size) ∨
      (∃ cz e, r = .erase cz e ∧ e.loc ≤ x.2 ∧ x.2 < e.loc + (s.cells e.loc).elim 1 Cell.size) ∨
      (r = .fault x.2 0) ∨
      ((r = .crash ∨ r = .crashWarm) ∧ s.inDurable x.2 = false) := by
  cases r with
  | alloc c b size lb kd p du ly ex shp =>
    cases hk : s.keeps c b size lb kd ex with
    | true =>
      left
      refine List.mem_filter.mpr ⟨h, ?_⟩
      show (s.keeps c b size lb kd ex || !decide (b ≤ x.2 ∧ x.2 < b + size)) = true
      rw [hk]
      rfl
    | false =>
      by_cases hm : b ≤ x.2 ∧ x.2 < b + size
      · exact Or.inr (Or.inl ⟨c, b, size, lb, kd, p, du, ly, ex, shp, rfl, hk, hm.1, hm.2⟩)
      · left
        refine List.mem_filter.mpr ⟨h, ?_⟩
        show (s.keeps c b size lb kd ex || !decide (b ≤ x.2 ∧ x.2 < b + size)) = true
        rw [hk, decide_eq_false hm]
        rfl
  | access c via ev a dur =>
    left
    show x ∈ (if _ then _ else s.written)
    split
    · exact List.mem_cons_of_mem _ h
    · exact h
  | erase cz e =>
    by_cases hm : e.loc ≤ x.2 ∧ x.2 < e.loc + (s.cells e.loc).elim 1 Cell.size
    · exact Or.inr (Or.inr (Or.inl ⟨cz, e, rfl, hm.1, hm.2⟩))
    · left
      refine List.mem_filter.mpr ⟨h, ?_⟩
      show (!decide (e.loc ≤ x.2 ∧ x.2 < e.loc + (s.cells e.loc).elim 1 Cell.size)) = true
      rw [decide_eq_false hm]
      rfl
  | fault l v =>
    by_cases hv : v = 0
    · subst hv
      by_cases hm : x.2 = l
      · rw [← hm]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · left
        refine List.mem_filter.mpr ⟨h, ?_⟩
        show (!decide (x.2 = l)) = true
        rw [decide_eq_false hm]
        rfl
    · left
      show x ∈ (if v = 0 then s.written.filter fun p => !decide (p.2 = l) else s.written)
      rw [if_neg hv]
      exact h
  | crash =>
    cases hd : s.inDurable x.2 with
    | true => exact Or.inl (List.mem_filter.mpr ⟨h, hd⟩)
    | false => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)))
  | crashWarm =>
    cases hd : s.inDurable x.2 with
    | true => exact Or.inl (List.mem_filter.mpr ⟨h, hd⟩)
    | false => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)))
  | devWrite c via ev => exact Or.inl (List.mem_cons_of_mem _ h)
  | restore snap => exact absurd rfl (hr snap)
  | _ => exact Or.inl h

/-- A property of the states of a run that holds at `m` and not at `m + d` is lost by some step between. -/
theorem lost_between {P : State → Prop} {init : State} {run : Run} {m : Nat} :
    ∀ d, P (init.after (run.take m)) → ¬ P (init.after (run.take (m + d))) →
      ∃ k, m ≤ k ∧ k < m + d ∧ P (init.after (run.take k)) ∧ ¬ P (init.after (run.take (k + 1))) := by
  intro d
  induction d with
  | zero => intro h hn; exact absurd h hn
  | succ d ih =>
    intro h hn
    by_cases hp : P (init.after (run.take (m + d)))
    · exact ⟨m + d, by omega, by omega, hp, hn⟩
    · obtain ⟨k, h1, h2, h3, h4⟩ := ih h hp
      exact ⟨k, h1, by omega, h3, h4⟩

/-- Without an allocation at its base, the cell recorded there keeps its owner, label and size. -/
theorem cell_fields_stay {dom : Ctx → Domain} {run : Run} {base m : Nat} {cell : Cell}
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ d, m + d ≤ run.length → ((State.empty dom dR).after (run.take m)).cells base = some cell →
      (∀ k, m ≤ k → k < m + d → ∀ c size lb kd p du ly ex shp, run[k]? ≠ some (.alloc c base size lb kd p du ly ex shp)) ∧
      (∀ k, m ≤ k → k < m + d → ∀ c size lb kd p du ly ex shp content, run[k]? ≠
        some (.allocFresh c base size lb kd p du ly ex shp content)) →
      ∃ cell', ((State.empty dom dR).after (run.take (m + d))).cells base = some cell' ∧ cell'.owner = cell.owner ∧
        cell'.label = cell.label ∧ cell'.size = cell.size := by
  intro d
  induction d with
  | zero => intro _ h _; exact ⟨cell, h, rfl, rfl, rfl⟩
  | succ d ih =>
    intro hd h hno
    have hk : m + d < run.length := by omega
    obtain ⟨c1, h1, ho, hl, hs⟩ := ih (by omega) h ⟨fun k h1 h2 => hno.1 k h1 (by omega), fun k h1 h2 => hno.2 k h1 (by omega)⟩
    have hget : run[m + d]? = some run[m + d] := List.getElem?_eq_getElem hk
    rw [show m + (d + 1) = m + d + 1 from rfl, after_succ _ run hk]
    revert hget
    generalize run[m + d] = st
    intro hget
    cases ht : touchesCells st with
    | false =>
      rw [apply_cells_other _ _ ht]
      exact ⟨c1, h1, ho, hl, hs⟩
    | true =>
      cases st with
      | alloc c b size lb kd p du ly ex shp =>
        rw [apply_alloc_cells]
        by_cases hb : base = b
        · subst hb
          exact absurd hget (hno.1 (m + d) (by omega) (by omega) c size lb kd p du ly ex shp)
        · rw [if_neg hb]
          exact ⟨c1, h1, ho, hl, hs⟩
      | allocFresh c b size lb kd p du ly ex shp content =>
        rw [apply_allocFresh_cells]
        by_cases hb : base = b
        · subst hb
          exact absurd hget (hno.2 (m + d) (by omega) (by omega) c size lb kd p du ly ex shp content)
        · rw [if_neg hb]
          exact ⟨c1, h1, ho, hl, hs⟩
      | free c via dur shp =>
        rw [apply_free_cells]
        split
        · next hb =>
          rw [← hb, h1]
          exact ⟨_, rfl, ho, hl, hs⟩
        · exact ⟨c1, h1, ho, hl, hs⟩
      | quarantine c via =>
        rw [apply_quarantine_cells]
        split
        · next hb =>
          rw [← hb, h1]
          exact ⟨_, rfl, ho, hl, hs⟩
        · exact ⟨c1, h1, ho, hl, hs⟩
      | revoke c via =>
        rw [apply_revoke_cells]
        split
        · next hb =>
          rw [← hb, h1]
          exact ⟨_, rfl, ho, hl, hs⟩
        · exact ⟨c1, h1, ho, hl, hs⟩
      | crash =>
        rw [apply_crash_cells, h1]
        exact ⟨_, rfl, ho, hl, hs⟩
      | crashWarm =>
        rw [apply_crashWarm_cells, h1]
        exact ⟨_, rfl, ho, hl, hs⟩
      | restore snap =>
        exact absurd (List.mem_iff_getElem?.mpr ⟨m + d, hget⟩) (hres snap)
      | _ => cases ht

end Gabbro.Core.AB
