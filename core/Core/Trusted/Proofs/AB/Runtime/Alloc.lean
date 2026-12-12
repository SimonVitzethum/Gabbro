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
    {base size gen owner label : Nat} {kind : CellKind} {purpose dur : Nat} {ly : (Nat → Option (Nat × Nat))}
    (hr : readStep s evs r = .alloc c base size gen owner label kind purpose dur ly) :
    ∃ label' kind' layout exec, r = .alloc c base size label' kind' purpose dur layout exec ∧
      gen = (s.cells base).elim 0 fun cell => cell.gen + 1 := by
  cases r with
  | alloc c' b sz lb kd pp du layout exec =>
    cases hr
    exact ⟨_, _, _, _, rfl, rfl⟩
  | _ => cases hr

theorem readStep_free {s : State} {evs : List Ev} {c : Ctx} {via : Cap} {d : Nat} :
    readStep s evs (.free c via d) = .free c (toHandle via) d := rfl

theorem apply_alloc_cells (s : State) (c : Ctx) (b size : Nat) (label : Label) (kind : Kind) (purpose dur : Nat)
    (layout : Nat → Option (Nat × Nat)) (exec : Bool) (x : Nat) :
    (Step.apply s (.alloc c b size label kind purpose dur layout exec)).cells x =
      if x = b then some ⟨size, s.dom c, (s.cells b).elim 0 (fun cell => cell.gen + 1), label, kind, purpose,
        .live, layout, exec⟩
      else s.cells x := rfl

theorem apply_free_cells (s : State) (c : Ctx) (via : Cap) (dur x : Nat) :
    (Step.apply s (.free c via dur)).cells x =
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

/-- Whether a step changes the cell table. -/
def touchesCells : Step → Bool
  | .alloc .. | .free .. | .quarantine .. | .revoke .. | .crash => true
  | _ => false

theorem apply_cells_other (s : State) (r : Step) (h : touchesCells r = false) : (Step.apply s r).cells = s.cells := by
  cases r <;> first | rfl | cases h

/-- The cell recorded at `base` carries generation `g` or a newer one. -/
def GenAtLeast (base g : Nat) (s : State) : Prop := ∃ cell, s.cells base = some cell ∧ g ≤ cell.gen

theorem apply_genAtLeast {base g : Nat} (s : State) (r : Step) (h : GenAtLeast base g s) :
    GenAtLeast base g (Step.apply s r) := by
  obtain ⟨cell, hc, hg⟩ := h
  cases ht : touchesCells r with
  | false => exact ⟨cell, by rw [apply_cells_other s r ht]; exact hc, hg⟩
  | true =>
    cases r with
    | alloc c b size label kind purpose dur layout exec =>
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
    | free c via dur =>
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
    | _ => cases ht

/-- The cell `(base, gen)` of extent `size` is recorded and not freed. -/
def Alive (base gen size : Nat) (s : State) : Prop :=
  ∃ cell, s.cells base = some cell ∧ cell.gen = gen ∧ cell.size = size ∧ cell.state ≠ .freed

/-- A memory-safe step keeps a cell that is not freed, unless it is the free of that cell or a crash. -/
theorem apply_alive {base g sz : Nat} {s : State} {r : Step} (h : Alive base g sz s) (hms : memorySafeAt s r) :
    Alive base g sz (Step.apply s r) ∨ (∃ c via d, r = .free c via d ∧ via.loc = base ∧ via.gen = g) ∨
      r = .crash := by
  obtain ⟨cell, hc, hg, hsz, hst⟩ := h
  cases ht : touchesCells r with
  | false => exact Or.inl ⟨cell, by rw [apply_cells_other s r ht]; exact hc, hg, hsz, hst⟩
  | true =>
    cases r with
    | alloc c b size label kind purpose dur layout exec =>
      left
      unfold Alive
      rw [apply_alloc_cells]
      split
      · next hb =>
        subst hb
        exact absurd (hms.2.1 cell hc) hst
      · exact ⟨cell, hc, hg, hsz, hst⟩
    | free c via dur =>
      by_cases hb : base = via.loc
      · subst hb
        obtain ⟨⟨_, cell', hc', _, hgen⟩, _⟩ := hms
        rw [hc] at hc'
        cases hc'
        exact Or.inr (Or.inl ⟨c, via, dur, rfl, rfl, hgen.trans hg⟩)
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
    | crash => exact Or.inr (Or.inr rfl)
    | _ => cases ht

theorem after_succ (s₀ : State) (run : Run) {n : Nat} (hn : n < run.length) :
    s₀.after (run.take (n + 1)) = Step.apply (s₀.after (run.take n)) run[n] := by
  rw [take_succ_get hn, after_snoc]

/-- A cell created at step `a` is, at every later point, still recorded and not freed, or freed by a step
    between, or a crash lies between. -/
theorem alive_or_freed {s₀ : State} {run : Run} (hms : MemorySafe s₀ run) {a base g sz : Nat}
    (h0 : Alive base g sz (s₀.after (run.take (a + 1)))) :
    ∀ k, a + 1 + k ≤ run.length → Alive base g sz (s₀.after (run.take (a + 1 + k))) ∨
      (∃ f c via d, a < f ∧ f < a + 1 + k ∧ run[f]? = some (.free c via d) ∧ via.loc = base ∧ via.gen = g) ∨
      ∃ f, a < f ∧ f < a + 1 + k ∧ run[f]? = some .crash := by
  intro k
  induction k with
  | zero => exact fun _ => Or.inl h0
  | succ k ih =>
    intro hk
    have hn : a + 1 + k < run.length := by omega
    have heq : a + 1 + (k + 1) = a + 1 + k + 1 := rfl
    rcases ih (by omega) with hal | ⟨f, c, via, d, hf1, hf2, hfr, hloc, hgen⟩ | ⟨f, hf1, hf2, hfr⟩
    · rw [heq, after_succ s₀ run hn]
      rcases apply_alive hal (allSteps_at hms hn) with hal' | ⟨c, via, d, hr, hloc, hgen⟩ | hr
      · exact Or.inl hal'
      · exact Or.inr (Or.inl ⟨a + 1 + k, c, via, d, by omega, by omega,
          by rw [List.getElem?_eq_getElem hn, hr], hloc, hgen⟩)
      · exact Or.inr (Or.inr ⟨a + 1 + k, by omega, by omega, by rw [List.getElem?_eq_getElem hn, hr]⟩)
    · exact Or.inr (Or.inl ⟨f, c, via, d, hf1, by omega, hfr, hloc, hgen⟩)
    · exact Or.inr (Or.inr ⟨f, hf1, by omega, hfr⟩)

/-- The reading's allocation at `a` is the allocation of step `a`, which leaves its cell recorded, live, of
    its generation and extent. -/
theorem reading_alloc {s₀ : State} {run : Run} {a : Nat} {c : Ctx} {base size gen owner label : Nat}
    {kind : CellKind} {purpose dur : Nat} {ly : (Nat → Option (Nat × Nat))}
    (h : (readRun s₀ [] run)[a]? = some (.alloc c base size gen owner label kind purpose dur ly)) :
    ∃ ha : a < run.length, (∃ label' kind' layout exec,
      run[a] = .alloc c base size label' kind' purpose dur layout exec) ∧
      gen = ((s₀.after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) ∧
      Alive base gen size (s₀.after (run.take (a + 1))) := by
  obtain ⟨ha, he⟩ := reading_at h
  obtain ⟨label', kind', layout, exec, hr, hgen⟩ := readStep_alloc_inv he.symm
  refine ⟨ha, ⟨label', kind', layout, exec, hr⟩, hgen, ?_⟩
  rw [after_succ s₀ run ha, hr]
  unfold Alive
  rw [apply_alloc_cells, if_pos rfl]
  exact ⟨_, rfl, hgen.symm, rfl, fun h => by cases h⟩

theorem fresh_lt {s₀ : State} {run : Run} {a b : Nat} {c₁ c₂ : Ctx} {base s₁ s₂ g o₁ o₂ l₁ l₂ : Nat}
    {k₁ k₂ : CellKind} {p₁ p₂ d₁ d₂ : Nat} {y₁ y₂ : (Nat → Option (Nat × Nat))} (hab : a < b)
    (ha : (readRun s₀ [] run)[a]? = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁))
    (hb : (readRun s₀ [] run)[b]? = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂)) : False := by
  obtain ⟨_, _, _, ⟨cell, hc, hg, _, _⟩⟩ := reading_alloc ha
  obtain ⟨hbl, _, hgb, _⟩ := reading_alloc hb
  have hge : GenAtLeast base g (s₀.after (run.take (a + 1))) := ⟨cell, hc, by omega⟩
  obtain ⟨cell', hc', hg'⟩ :=
    after_take_mono (Q := GenAtLeast base g) (fun s r h => apply_genAtLeast s r h) s₀ run (by omega : a + 1 ≤ b) hge
  rw [hc'] at hgb
  have : g = cell'.gen + 1 := hgb
  omega

/-- No two allocations of the reading create the same cell. -/
theorem reading_freshGen (s₀ : State) (run : Run) (dom : Ctx → Nat) :
    ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂, a ≠ b →
      (Execution.ofList (readRun s₀ [] run) dom dR).event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁) →
      (Execution.ofList (readRun s₀ [] run) dom dR).event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂) → False := by
  intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ hne ha hb
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact fresh_lt hlt ha hb
  · exact fresh_lt hlt hb ha

/-- Of two overlapping cells of the reading, the earlier is freed before the later is created, or a crash lies
    between them. -/
theorem disjoint_lt {s₀ : State} {run : Run} (dom : Ctx → Nat) (hms : MemorySafe s₀ run) {a b : Nat}
    {b1 s1 g1 o1 l1 p1 b2 s2 g2 o2 l2 p2 : Nat} {k1 k2 : CellKind} (hab : a < b)
    (ha : (Execution.ofList (readRun s₀ [] run) dom dR).Created a b1 s1 g1 o1 l1 k1 p1)
    (hb : (Execution.ofList (readRun s₀ [] run) dom dR).Created b b2 s2 g2 o2 l2 k2 p2)
    (h1 : b1 < b2 + s2) (h2 : b2 < b1 + s1) :
    (∃ f, (Execution.ofList (readRun s₀ [] run) dom dR).Frees f b1 g1 ∧
      Hb (Execution.ofList (readRun s₀ [] run) dom dR) f b) ∨
      (Execution.ofList (readRun s₀ [] run) dom dR).CrashBetween a b := by
  obtain ⟨ca, da, ya, hea⟩ := ha
  obtain ⟨cb, db, yb, heb⟩ := hb
  have hea' : (readRun s₀ [] run)[a]? = some (.alloc ca b1 s1 g1 o1 l1 k1 p1 da ya) := hea
  have heb' : (readRun s₀ [] run)[b]? = some (.alloc cb b2 s2 g2 o2 l2 k2 p2 db yb) := heb
  obtain ⟨_, _, _, halive⟩ := reading_alloc hea'
  obtain ⟨hbl, ⟨lb, kb, layb, exb, hrb⟩, _, _⟩ := reading_alloc heb'
  have hmsb := allSteps_at hms hbl
  rw [hrb] at hmsb
  obtain ⟨hdisj, _, _⟩ := hmsb
  have hk : a + 1 + (b - a - 1) = b := by omega
  have hst := alive_or_freed hms halive (b - a - 1) (by omega)
  rw [hk] at hst
  rcases hst with ⟨cell, hc, _, hsz, hstate⟩ | ⟨f, c, via, d, hf1, hf2, hfr, hloc, hgen⟩ | ⟨f, hf1, hf2, hfr⟩
  rotate_left 2
  · have hfl : f < run.length := by omega
    have hevf : (readRun s₀ [] run)[f]? = some .crash := by
      rw [readRun_get s₀ run f hfl]
      rw [List.getElem?_eq_getElem hfl] at hfr
      rw [Option.some.inj hfr]
      rfl
    exact Or.inr ⟨f, hevf, hb_to_crash hf1 (by rw [hea']; rfl) hevf, hb_from_crash hf2 hevf (by rw [heb']; rfl)⟩
  · exfalso
    rcases hdisj b1 cell hc hstate with h | h
    · rw [hsz] at h
      exact absurd h (Nat.not_le.mpr h2)
    · exact absurd h (Nat.not_le.mpr h1)
  · have hfl : f < run.length := by omega
    have hevf : (readRun s₀ [] run)[f]? = some (.free c (toHandle via) d) := by
      rw [readRun_get s₀ run f hfl]
      rw [List.getElem?_eq_getElem hfl] at hfr
      rw [Option.some.inj hfr]
      rfl
    refine Or.inl ⟨f, ⟨c, toHandle via, d, hevf, hloc, hgen⟩, Hb.sw (Or.inr (Or.inl ⟨hf2, ?_⟩))⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, toHandle via, d, s1, a, cb, b2, s2, g2, o2, l2, k2, p2, db, yb, hevf, ⟨ca, o1, l1, k1, p1, da, ya, ?_⟩, heb',
        ?_, ?_⟩)))))
    · show (readRun s₀ [] run)[a]? = some (.alloc ca via.loc s1 via.gen o1 l1 k1 p1 da ya)
      rw [hloc, hgen]
      exact hea'
    · show b2 < via.loc + s1
      rw [hloc]
      exact h2
    · show via.loc < b2 + s2
      rw [hloc]
      exact h1

/-- Of two overlapping cells of the reading, one is freed before the other is created. -/
theorem reading_disjoint {s₀ : State} {run : Run} (dom : Ctx → Nat) (hms : MemorySafe s₀ run) :
    Disjoint (Execution.ofList (readRun s₀ [] run) dom dR) := by
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rcases disjoint_lt dom hms hlt ha hb h1 h2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases disjoint_lt dom hms hlt hb ha (by omega) (by omega) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-- A step keeps the record of a word a context wrote unless it creates a cell covering the word without keeping
    its contents, erases a cell covering it, is a fault zeroing it, or is a crash and the word lies outside the
    durable region. -/
theorem apply_written_keep (s : State) (r : Step) {x : Ctx × Loc} (h : x ∈ s.written) :
    x ∈ (Step.apply s r).written ∨
      (∃ c b size lb kd p du ly ex, r = .alloc c b size lb kd p du ly ex ∧ s.keeps c b size lb kd ex = false ∧
        b ≤ x.2 ∧ x.2 < b + size) ∨
      (∃ cz e, r = .erase cz e ∧ e.loc ≤ x.2 ∧ x.2 < e.loc + (s.cells e.loc).elim 1 Cell.size) ∨
      (r = .fault x.2 0) ∨
      (r = .crash ∧ s.inDurable x.2 = false) := by
  cases r with
  | alloc c b size lb kd p du ly ex =>
    cases hk : s.keeps c b size lb kd ex with
    | true =>
      left
      refine List.mem_filter.mpr ⟨h, ?_⟩
      show (s.keeps c b size lb kd ex || !decide (b ≤ x.2 ∧ x.2 < b + size)) = true
      rw [hk]
      rfl
    | false =>
      by_cases hm : b ≤ x.2 ∧ x.2 < b + size
      · exact Or.inr (Or.inl ⟨c, b, size, lb, kd, p, du, ly, ex, rfl, hk, hm.1, hm.2⟩)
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
    | false => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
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
theorem cell_fields_stay {dom : Ctx → Domain} {run : Run} {base m : Nat} {cell : Cell} :
    ∀ d, m + d ≤ run.length → ((State.empty dom dR).after (run.take m)).cells base = some cell →
      (∀ k, m ≤ k → k < m + d → ∀ c size lb kd p du ly ex, run[k]? ≠ some (.alloc c base size lb kd p du ly ex)) →
      ∃ cell', ((State.empty dom dR).after (run.take (m + d))).cells base = some cell' ∧ cell'.owner = cell.owner ∧
        cell'.label = cell.label ∧ cell'.size = cell.size := by
  intro d
  induction d with
  | zero => intro _ h _; exact ⟨cell, h, rfl, rfl, rfl⟩
  | succ d ih =>
    intro hd h hno
    have hk : m + d < run.length := by omega
    obtain ⟨c1, h1, ho, hl, hs⟩ := ih (by omega) h (fun k h1 h2 => hno k h1 (by omega))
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
      | alloc c b size lb kd p du ly ex =>
        rw [apply_alloc_cells]
        by_cases hb : base = b
        · subst hb
          exact absurd hget (hno (m + d) (by omega) (by omega) c size lb kd p du ly ex)
        · rw [if_neg hb]
          exact ⟨c1, h1, ho, hl, hs⟩
      | free c via dur =>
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
      | _ => cases ht

/-- With only creations at the base that keep their contents and cover `l` (and `l` in the cell at `m`), the
    cell recorded at the base keeps its owner, its label flows into the new label, and it still covers `l`. -/
theorem cell_fields_keeps {dom : Ctx → Domain} {run : Run} {base m l : Nat} {cell : Cell}
    (hl0 : base ≤ l) (hl1 : l < base + cell.size) :
    ∀ d, m + d ≤ run.length → ((State.empty dom dR).after (run.take m)).cells base = some cell →
      (∀ k, m ≤ k → k < m + d → ∀ c size lb kd p du ly ex, run[k]? = some (.alloc c base size lb kd p du ly ex) →
        ((State.empty dom dR).after (run.take k)).keeps c base size lb kd ex = true ∧ l < base + size) →
      ∃ cell', ((State.empty dom dR).after (run.take (m + d))).cells base = some cell' ∧
        cell'.owner = cell.owner ∧ Flows cell.label cell'.label ∧ l < base + cell'.size := by
  intro d
  induction d with
  | zero =>
    intro _ h _
    exact ⟨cell, h, rfl, Nat.and_self _, hl1⟩
  | succ d ih =>
    intro hd h hno
    have hk : m + d < run.length := by omega
    obtain ⟨c1, h1, ho, hl, hcov⟩ := ih (by omega) h (fun k h1 h2 => hno k h1 (by omega))
    have hget : run[m + d]? = some run[m + d] := List.getElem?_eq_getElem hk
    rw [show m + (d + 1) = m + d + 1 from rfl, after_succ _ run hk]
    revert hget
    generalize run[m + d] = st
    intro hget
    cases ht : touchesCells st with
    | false =>
      rw [apply_cells_other _ _ ht, h1]
      exact ⟨c1, rfl, ho, hl, hcov⟩
    | true =>
      cases st with
      | alloc c b size lb kd p du ly ex =>
        rw [apply_alloc_cells]
        by_cases hb : base = b
        · subst hb
          obtain ⟨hkeep, hcover⟩ := hno (m + d) (by omega) (by omega) c size lb kd p du ly ex hget
          unfold State.keeps at hkeep
          cases hdR : (((State.empty dom dR).after (run.take (m + d)))).durRegion with
          | none =>
            rw [hdR] at hkeep
            cases hkeep
          | some bn =>
            obtain ⟨bd, nd⟩ := bn
            rw [hdR, h1] at hkeep
            rw [Bool.and_eq_true, Bool.and_eq_true] at hkeep
            obtain ⟨⟨_, _⟩, hkf⟩ := hkeep
            unfold Cell.keepsFor at hkf
            rw [Bool.and_eq_true] at hkf
            have hkf1 := hkf.1
            rw [Bool.and_eq_true] at hkf1
            rw [Bool.and_eq_true] at hkf1
            have hflows : decide (Flows c1.label lb) = true := hkf1.1.1
            have howner : decide (c1.owner =
                (((State.empty dom dR).after (run.take (m + d)))).dom c) = true := hkf1.1.2
            have howner' : c1.owner =
                (((State.empty dom dR).after (run.take (m + d)))).dom c := of_decide_eq_true howner
            have hflows' : Flows c1.label lb := of_decide_eq_true hflows
            rw [if_pos rfl]
            refine ⟨_, rfl, howner'.symm.trans ho, ?_, hcover⟩
            show Flows cell.label lb
            unfold Flows at hl hflows' ⊢
            rw [← hl, Nat.and_assoc, hflows']
        · rw [if_neg hb, h1]
          exact ⟨c1, rfl, ho, hl, hcov⟩
      | free c via dur =>
        rw [apply_free_cells]
        split
        · next hb =>
          rw [← hb, h1]
          exact ⟨_, rfl, ho, hl, hcov⟩
        · exact ⟨c1, h1, ho, hl, hcov⟩
      | quarantine c via =>
        rw [apply_quarantine_cells]
        split
        · next hb =>
          rw [← hb, h1]
          exact ⟨_, rfl, ho, hl, hcov⟩
        · exact ⟨c1, h1, ho, hl, hcov⟩
      | revoke c via =>
        rw [apply_revoke_cells]
        split
        · next hb =>
          rw [← hb, h1]
          exact ⟨_, rfl, ho, hl, hcov⟩
        · exact ⟨c1, h1, ho, hl, hcov⟩
      | crash =>
        rw [apply_crash_cells, h1]
        exact ⟨_, rfl, ho, hl, hcov⟩
      | _ => cases ht

end Gabbro.Core.AB
