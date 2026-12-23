module

public import Core.Trusted.Proofs.AB.Runtime.Reads
public import Core.Trusted.Proofs.AB.Runtime.AllocA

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

/-- No two allocations of the reading create the same cell. -/
theorem reading_freshGen (s₀ : State) (run : Run) (dom : Ctx → Nat)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    FreshGen (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)) := by
  intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ content₁ content₂ hne ha hb
  exact reading_freshGenG s₀ run dom hres a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ content₁ content₂ hne ha hb

/-- Of two overlapping cells of the reading, the earlier is freed before the later is created, or a crash lies
    between them. -/
theorem disjoint_lt {s₀ : State} {run : Run} (dom : Ctx → Nat) (hms : MemorySafe s₀ run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {a b : Nat}
    {b1 s1 g1 o1 l1 p1 b2 s2 g2 o2 l2 p2 : Nat} {k1 k2 : CellKind} (hab : a < b)
    (ha : (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)).Created a b1 s1 g1 o1 l1 k1 p1)
    (hb : (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)).Created b b2 s2 g2 o2 l2 k2 p2)
    (h1 : b1 < b2 + s2) (h2 : b2 < b1 + s1) :
    (∃ f, (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)).Frees f b1 g1 ∧
      Hb (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)) f b) ∨
      (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)).CrashBetween a b := by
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
    have hevf : (readRun s₀ [] run)[f]? = some .crash ∨ (readRun s₀ [] run)[f]? = some .crashWarm := by
      rw [readRun_get s₀ run f hfl]
      rcases hfr with hfr | hfr
      · rw [List.getElem?_eq_getElem hfl] at hfr
        exact Or.inl (by rw [Option.some.inj hfr]; rfl)
      · rw [List.getElem?_eq_getElem hfl] at hfr
        exact Or.inr (by rw [Option.some.inj hfr]; rfl)
    rcases hevf with hevf | hevf
    · exact Or.inr ⟨f, Or.inl hevf, hb_to_crash hf1 (by rcases hea' with h | ⟨cv, h⟩ <;> simp only [h, Option.isSome_some]) hevf,
        hb_from_crash hf2 hevf (by rcases heb' with h | ⟨cv, h⟩ <;> simp only [h, Option.isSome_some])⟩
    · exact Or.inr ⟨f, Or.inr hevf, hb_to_crashWarm hf1 (by rcases hea' with h | ⟨cv, h⟩ <;> simp only [h, Option.isSome_some]) hevf,
        hb_from_crashWarm hf2 hevf (by rcases heb' with h | ⟨cv, h⟩ <;> simp only [h, Option.isSome_some])⟩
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
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, toHandle via, d, s1, a, shp, cb, b2, s2, g2, o2, l2, k2, p2, db, yb, hevf, hf1,
        ⟨ca, o1, l1, k1, p1, da, qa, ya, ?_, ?_⟩, qb, ?_, ?_, ?_⟩))))
    · rcases hea' with h | ⟨cv, h⟩
      · exact Or.inl (by
          show (readRun s₀ [] run)[a]? = some (.alloc ca via.loc s1 via.gen o1 l1 k1 p1 da ya qa)
          rw [hloc, hgen]; exact h)
      · exact Or.inr ⟨cv, by
          show (readRun s₀ [] run)[a]? = some (.allocFresh ca via.loc s1 via.gen o1 l1 k1 p1 da ya qa cv)
          rw [hloc, hgen]; exact h⟩
    · intro a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' haa' hai'
      refine ⟨fun heq' => ?_, fun content heq' => ?_⟩
      · have heq'' : (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)).event a' =
            some (.alloc c'' via.loc sz'' via.gen o'' l'' k'' p'' d'' ly'' shp'') := heq'
        rw [hloc, hgen] at heq''
        rcases hea' with h | ⟨cv, h⟩
        · exact reading_freshGenG s₀ run dom hres a a' ca c'' b1 s1 sz'' g1 o1 o'' l1 l'' k1 k'' p1 p''
            da d'' ya ly'' qa shp'' (fun _ => 0) (fun _ => 0) (by omega) (Or.inl h) (Or.inl heq'')
        · exact reading_freshGenG s₀ run dom hres a a' ca c'' b1 s1 sz'' g1 o1 o'' l1 l'' k1 k'' p1 p''
            da d'' ya ly'' qa shp'' cv (fun _ => 0) (by omega) (Or.inr h) (Or.inl heq'')
      · have heq'' : (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)).event a' =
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
    · show b2 < via.loc + s1
      rw [hloc]
      exact h2
    · show via.loc < b2 + s2
      rw [hloc]
      exact h1

/-- Of two overlapping cells of the reading, one is freed before the other is created. -/
theorem reading_disjoint {s₀ : State} {run : Run} (dom : Ctx → Nat) (hms : MemorySafe s₀ run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    Disjoint (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)) := by
  have hsize : ∀ a b s g o l k p,
      (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)).Created a b s g o l k p →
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
