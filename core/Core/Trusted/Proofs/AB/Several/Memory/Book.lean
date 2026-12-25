module

public import Core.Trusted.Proofs.AB.Several.Beside.Track

/-
  The cells an execution of B records, by index (`Execution.cellsAt`), where its allocations count the cells at a base,
  a free names the cell that stands there and a context is started once (`Neat`): which allocation made the cell that
  stands (`stands`), and that an allocation of B covers no cell that stands and is not freed (`vacant`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {x : Execution} {i j n b : Nat} {e : Ev}

/-- The event creates the cell `(b, g)` of `m` words with the label `lb`. -/
def Ev.Lays (b m g lb : Nat) (e : Ev) : Prop :=
  ∃ c o k p d ly shp, e = .alloc c b m g o lb k p d ly shp

/-- The event frees the handle `h`. -/
def Ev.Lifts (h : Handle) (e : Ev) : Prop := ∃ c d shp, e = .free c h d shp

/-- What the events before `n` say of the cells by index: an allocation counts the cells at its base, a free names the
    live cell there, and no context is started twice. -/
structure Neat (x : Execution) (n : Nat) : Prop where
  gens : ∀ a e b m g lb, a < n → x.event a = some e → e.Lays b m g lb →
    g = (x.cellsAt a b).elim 0 fun c => c.2.1 + 1
  named : ∀ f e h, f < n → x.event f = some e → e.Lifts h → ∃ m, x.cellsAt f h.base = some (m, h.gen, .live)
  once : ∀ s t c c₁ c₂ d₁ d₂, s < n → t < n → x.event s = some (.spawn c₁ c d₁) → x.event t = some (.spawn c₂ c d₂) →
    s = t

theorem Neat.start (x : Execution) : Neat x 0 :=
  ⟨fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

/-- One event more. -/
theorem Neat.succ (N : Neat x n) (he : x.event n = some e)
    (h1 : ∀ b m g lb, e.Lays b m g lb → g = (x.cellsAt n b).elim 0 fun c => c.2.1 + 1)
    (h2 : ∀ h, e.Lifts h → ∃ m, x.cellsAt n h.base = some (m, h.gen, .live))
    (h3 : ∀ c₁ c d₁, e = .spawn c₁ c d₁ → ∀ t c₂ d₂, t < n → x.event t ≠ some (.spawn c₂ c d₂)) : Neat x (n + 1) where
  gens a e' b m g lb h h' h4 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h5 | rfl
    · exact N.gens a e' b m g lb h5 h' h4
    · cases he.symm.trans h'
      exact h1 b m g lb h4
  named f e' hd h h' h4 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h5 | rfl
    · exact N.named f e' hd h5 h' h4
    · cases he.symm.trans h'
      exact h2 hd h4
  once s t c c₁ c₂ d₁ d₂ h h' h4 h5 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h6 | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h7 | rfl
      · exact N.once s t c c₁ c₂ d₁ d₂ h6 h7 h4 h5
      · exact absurd h4 (h3 _ _ _ (Option.some.inj (he.symm.trans h5)) s _ _ h6)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h7 | rfl
      · exact absurd h5 (h3 _ _ _ (Option.some.inj (he.symm.trans h4)) t _ _ h7)
      · rfl

/-- What an event does to the record of a base. -/
theorem record_step (he : x.event n = some e) (hp : e.Shared) (b : Nat) :
    (∃ m g lb, e.Lays b m g lb ∧ x.cellsAt (n + 1) b = some (m, g, .live) ∧ x.youngestAllocLabel b (n + 1) = lb) ∨
    ((∀ m g lb, ¬ e.Lays b m g lb) ∧ x.youngestAllocLabel b (n + 1) = x.youngestAllocLabel b n ∧
      (((∃ h, h.base = b ∧ e.Lifts h) ∧ x.cellsAt (n + 1) b = (x.cellsAt n b).map fun c => (c.1, c.2.1, .freed)) ∨
        ((∀ h, h.base = b → ¬ e.Lifts h) ∧ x.cellsAt (n + 1) b = x.cellsAt n b))) := by
  have h1 : x.cellsAt (n + 1) b = Execution.cellsStep (some e) (x.cellsAt n) b := by rw [← he]; rfl
  rw [h1, Execution.youngestAllocLabel, he]
  have other : (∀ m g lb, ¬ e.Lays b m g lb) → (∀ h, ¬ e.Lifts h) →
      Execution.cellsStep (some e) (x.cellsAt n) b = x.cellsAt n b → (∀ m g lb, ¬ e.Lays b m g lb) ∧
        x.youngestAllocLabel b n = x.youngestAllocLabel b n ∧ (((∃ h, h.base = b ∧ e.Lifts h) ∧
          Execution.cellsStep (some e) (x.cellsAt n) b = (x.cellsAt n b).map fun c => (c.1, c.2.1, .freed)) ∨
        ((∀ h, h.base = b → ¬ e.Lifts h) ∧ Execution.cellsStep (some e) (x.cellsAt n) b = x.cellsAt n b)) :=
    fun h2 h3 h4 => ⟨h2, rfl, .inr ⟨fun h _ => h3 h, h4⟩⟩
  cases e with
  | alloc c b' m g o lb k p d ly shp =>
    by_cases hb : b' = b
    · subst hb
      exact .inl ⟨m, g, lb, ⟨_, _, _, _, _, _, _, rfl⟩, if_pos rfl, if_pos rfl⟩
    · refine .inr ⟨?_, if_neg hb, .inr ⟨?_, if_neg fun h => hb h.symm⟩⟩
      · rintro m g lb ⟨_, _, _, _, _, _, _, h⟩
        cases h
        exact hb rfl
      · rintro h - ⟨_, _, _, h⟩
        cases h
  | free c h d shp =>
    by_cases hb : b = h.base
    · refine .inr ⟨?_, rfl, .inl ⟨⟨h, hb.symm, _, _, _, rfl⟩, if_pos hb⟩⟩
      rintro m g lb ⟨_, _, _, _, _, _, _, h⟩
      cases h
    · refine .inr ⟨?_, rfl, .inr ⟨?_, if_neg hb⟩⟩
      · rintro m g lb ⟨_, _, _, _, _, _, _, h⟩
        cases h
      · rintro h hb' ⟨_, _, _, h⟩
        cases h
        exact hb hb'.symm
  | access | lockWait | lockAcquire | lockRelease | spawn | spawnFail | join | endCtx | tick | touch | allocFail |
    grant | share | spec | noise | flushDev | send | ask | recv | clause | mark | require =>
    refine .inr (other ?_ ?_ rfl)
    · rintro m g lb ⟨_, _, _, _, _, _, _, h⟩
      cases h
    · rintro h ⟨_, _, _, h⟩
      cases h
  | _ => exact hp.elim

section Neat

variable (hP : ∀ i e, x.event i = some e → e.Shared) (hd : ∀ i, (x.event i).isSome ↔ i < x.size)
include hP hd

/-- The allocation that made the cell that stands at a base. -/
theorem stands : ∀ n, n ≤ x.size → ∀ m g st, x.cellsAt n b = some (m, g, st) → ∃ a e, a < n ∧ x.event a = some e ∧
    e.Lays b m g (x.youngestAllocLabel b n) ∧ ∀ k e', a < k → k < n → x.event k = some e' → ∀ m g lb, ¬ e'.Lays b m g lb
  | 0, _, _, _, _, h => by cases h
  | n + 1, hn, m, g, st, h => by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((hd n).mpr hn)
    rcases record_step he (hP _ _ he) b with ⟨m', g', lb, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · cases h2.symm.trans h
      exact ⟨n, e, Nat.lt_succ_self n, he, by rw [h3]; exact h1, fun k _ h4 h5 => absurd h5 (Nat.not_lt.mpr h4)⟩
    · obtain ⟨st', h4⟩ : ∃ st', x.cellsAt n b = some (m, g, st') := by
        rcases h3 with ⟨-, h4⟩ | ⟨-, h4⟩
        · obtain ⟨⟨m', g', st'⟩, h5, h6⟩ := Option.map_eq_some_iff.mp (h4.symm.trans h)
          cases h6
          exact ⟨st', h5⟩
        · exact ⟨st, h4.symm.trans h⟩
      obtain ⟨a, e', h5, h6, h7, h8⟩ := stands n (Nat.le_of_succ_le hn) m g st' h4
      refine ⟨a, e', Nat.lt_succ_of_lt h5, h6, by rw [h2]; exact h7, fun k e'' h9 h10 h11 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h10 with h12 | rfl
      · exact h8 k e'' h9 h12 h11
      · cases he.symm.trans h11
        exact h1

/-- A freed cell stays freed until the next allocation at its base. -/
theorem stays {m g : Nat} (h : x.cellsAt i b = some (m, g, .freed)) : ∀ j, i ≤ j → j ≤ x.size →
    (∀ k e, i ≤ k → k < j → x.event k = some e → ∀ m g lb, ¬ e.Lays b m g lb) → x.cellsAt j b = some (m, g, .freed)
  | 0, h1, _, _ => by
    cases Nat.le_zero.mp h1
    exact h
  | j + 1, h1, h2, h3 => by
    rcases Nat.lt_or_eq_of_le h1 with h4 | rfl
    swap
    · exact h
    have ih := stays h j (Nat.le_of_lt_succ h4) (Nat.le_of_succ_le h2) fun k e h5 h6 => h3 k e h5 (Nat.lt_succ_of_lt h6)
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((hd j).mpr h2)
    rcases record_step he (hP _ _ he) b with ⟨m', g', lb, h5, -⟩ | ⟨-, -, ⟨-, h5⟩ | ⟨-, h5⟩⟩
    · exact absurd h5 (h3 j e (Nat.le_of_lt_succ h4) (Nat.lt_succ_self j) he _ _ _)
    · rw [h5, ih]; rfl
    · rw [h5, ih]

/-- The cells at one base count up. -/
theorem counts (N : Neat x n) (hn : n ≤ x.size) {m g : Nat} {st : CellState} (h : x.cellsAt i b = some (m, g, st)) :
    ∀ j, i ≤ j → j ≤ n → ∃ m' g' st', x.cellsAt j b = some (m', g', st') ∧ g ≤ g' ∧
      ∀ a e m lb g₁, i ≤ a → a < j → x.event a = some e → e.Lays b m g₁ lb → g < g'
  | 0, h1, _ => by
    cases Nat.le_zero.mp h1
    exact ⟨m, g, st, h, Nat.le_refl _, fun _ _ _ _ _ _ h2 => absurd h2 (Nat.not_lt_zero _)⟩
  | j + 1, h1, h2 => by
    rcases Nat.lt_or_eq_of_le h1 with h4 | rfl
    swap
    · exact ⟨m, g, st, h, Nat.le_refl _, fun _ _ _ _ _ h5 h6 => absurd h6 (Nat.not_lt.mpr h5)⟩
    obtain ⟨m₁, g₁, st₁, h5, h6, h7⟩ := counts N hn h j (Nat.le_of_lt_succ h4) (Nat.le_of_succ_le h2)
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((hd j).mpr (Nat.lt_of_lt_of_le h2 hn))
    rcases record_step he (hP _ _ he) b with ⟨m₂, g₂, lb, h8, h9, -⟩ | ⟨h8, -, h9⟩
    · have h10 := N.gens j e b m₂ g₂ lb h2 he h8
      rw [h5] at h10
      have h11 : g < g₂ := by rw [h10]; exact Nat.lt_succ_of_le h6
      exact ⟨m₂, g₂, _, h9, Nat.le_of_lt h11, fun _ _ _ _ _ _ _ _ _ => h11⟩
    · obtain ⟨st₂, h10⟩ : ∃ st₂, x.cellsAt (j + 1) b = some (m₁, g₁, st₂) := by
        rcases h9 with ⟨-, h9⟩ | ⟨-, h9⟩
        · exact ⟨_, by rw [h9, h5]; rfl⟩
        · exact ⟨_, h9.trans h5⟩
      refine ⟨m₁, g₁, st₂, h10, h6, fun a e' m lb g₃ h11 h12 h13 h14 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h12 with h15 | rfl
      · exact h7 a e' m lb g₃ h11 h15 h13 h14
      · cases he.symm.trans h13
        exact absurd h14 (h8 _ _ _)

/-- A freed cell is never live again. -/
theorem dead (N : Neat x n) (hn : n ≤ x.size) {f c d shp m : Nat} {h : Handle} (hf : f < n)
    (he : x.event f = some (.free c h d shp)) : x.cellsAt n h.base ≠ some (m, h.gen, .live) := by
  intro h1
  obtain ⟨m₁, h2⟩ := N.named f _ h hf he ⟨_, _, _, rfl⟩
  have h3 : x.cellsAt (f + 1) h.base = some (m₁, h.gen, .freed) := by
    rcases record_step he trivial h.base with ⟨_, _, _, ⟨_, _, _, _, _, _, _, h3⟩, -⟩ | ⟨-, -, ⟨-, h3⟩ | ⟨h3, -⟩⟩
    · cases h3
    · rw [h3, h2]; rfl
    · exact absurd ⟨_, _, _, rfl⟩ (h3 h rfl)
  by_cases h4 : ∃ a e m lb g, f + 1 ≤ a ∧ a < n ∧ x.event a = some e ∧ e.Lays h.base m g lb
  · obtain ⟨a, e, m, lb, g, h5, h6, h7, h8⟩ := h4
    obtain ⟨_, _, _, h9, -, h10⟩ := counts hP hd N hn h3 n hf (Nat.le_refl _)
    cases h1.symm.trans h9
    exact Nat.lt_irrefl _ (h10 a e m lb g h5 h6 h7 h8)
  · cases h1.symm.trans (stays hP hd h3 n hf hn fun k e h5 h6 h7 m g lb h8 => h4 ⟨k, e, m, lb, g, h5, h6, h7, h8⟩)

/-- An allocation of B covers no cell that stands at its index and is not freed. -/
theorem vacant (hw : x.WellFormed) (hr : Runtime x) (N : Neat x n) (hn : n < x.size) {m g lb b' m' g' : Nat}
    {st : CellState} (he : x.event n = some e) (hl : e.Lays b m g lb)
    (hg : g = (x.cellsAt n b).elim 0 fun c => c.2.1 + 1) (h : x.cellsAt n b' = some (m', g', st)) (hs : st ≠ .freed)
    (h1 : b' < b + m) (h2 : b < b' + m') : False := by
  have hn' := Nat.le_of_lt hn
  obtain ⟨a, e', h3, h4, h5, h6⟩ := stands hP hd n hn' m' g' st h
  obtain ⟨c, o, k, p, d, ly, shp, rfl⟩ := hl
  obtain ⟨c', o', k', p', d', ly', shp', rfl⟩ := h5
  have crash : ∀ {u v}, ¬ x.CrashBetween u v := by
    rintro u v ⟨k, h7 | h7, -⟩ <;> exact (hP _ _ h7).elim
  obtain ⟨-, -, ⟨f, ⟨c₁, h₁, d₁, s₁, h7, h8, h9⟩, h10⟩ | ⟨f, ⟨c₁, h₁, d₁, s₁, h7, h8, h9⟩, h10⟩ | h7 | h7⟩ :=
    hr.disjoint.2 a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.inl ⟨_, _, _, _, h4⟩) (.inl ⟨_, _, _, _, he⟩) (Nat.ne_of_lt h3)
        h1 h2
  · -- the cell that stands was freed before
    subst h8 h9
    have h11 := hw.hbForward _ _ h10
    obtain ⟨m₁, h12⟩ := N.named f _ h₁ h11 h7 ⟨_, _, _, rfl⟩
    rcases Nat.lt_trichotomy f a with h13 | rfl | h13
    · obtain ⟨_, _, _, h14, -, h15⟩ := counts hP hd N hn' h12 n (Nat.le_of_lt h11) (Nat.le_refl _)
      cases h.symm.trans h14
      exact Nat.lt_irrefl _ (h15 a _ _ _ _ (Nat.le_of_lt h13) h3 h4 ⟨_, _, _, _, _, _, _, rfl⟩)
    · cases h4.symm.trans h7
    · rcases record_step h7 trivial h₁.base with ⟨_, _, _, ⟨_, _, _, _, _, _, _, h14⟩, -⟩ | ⟨h14, -, ⟨-, h15⟩ |
        ⟨h15, -⟩⟩
      · cases h14
      · rw [h12] at h15
        cases h.symm.trans (stays hP hd h15 n h11 hn' fun k e h16 h17 => h6 k e (Nat.lt_of_lt_of_le h13
          (Nat.le_of_succ_le h16)) h17)
        exact hs rfl
      · exact h15 h₁ rfl ⟨_, _, _, rfl⟩
  · -- the new cell cannot have been freed before
    subst h8 h9
    have h11 := Nat.lt_trans (hw.hbForward _ _ h10) h3
    obtain ⟨m₁, h12⟩ := N.named f _ h₁ h11 h7 ⟨_, _, _, rfl⟩
    obtain ⟨_, _, _, h13, h14, -⟩ := counts hP hd N hn' h12 n (Nat.le_of_lt h11) (Nat.le_refl _)
    rw [h13] at hg
    rw [hg] at h14
    exact Nat.not_succ_le_self _ h14
  · exact crash h7
  · exact crash h7

/-- The place of an allocation of B is free. -/
theorem vacant_base (hw : x.WellFormed) (hr : Runtime x) (N : Neat x n) (hn : n < x.size) {m g lb m' g' : Nat}
    {st : CellState} (he : x.event n = some e) (hl : e.Lays b m g lb)
    (hg : g = (x.cellsAt n b).elim 0 fun c => c.2.1 + 1) (h : x.cellsAt n b = some (m', g', st)) : st = .freed := by
  refine Classical.byContradiction fun hs => ?_
  obtain ⟨a, e', h3, h4, h5, -⟩ := stands hP hd n (Nat.le_of_lt hn) m' g' st h
  have h6 := hl
  obtain ⟨c, o, k, p, d, ly, shp, rfl⟩ := h6
  obtain ⟨c', o', k', p', d', ly', shp', rfl⟩ := h5
  exact vacant hP hd hw hr N hn he hl hg h hs
    (Nat.lt_add_of_pos_right (hr.disjoint.1 _ _ _ _ _ _ _ _ (.inl ⟨_, _, _, _, he⟩)).1)
    (Nat.lt_add_of_pos_right (hr.disjoint.1 _ _ _ _ _ _ _ _ (.inl ⟨_, _, _, _, h4⟩)).1)

end Neat

/-- The last start of a context names its domain, where no context is started twice. -/
theorem domain_started (hP : ∀ i e, x.event i = some e → e.Shared) {c c₀ s d : Nat}
    (hs : x.event s = some (.spawn c₀ c d)) : ∀ n, Neat x n → s < n → x.domainAtIdx c n = d
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, N, h => by
    unfold Execution.domainAtIdx Execution.domIdxFrom
    have N' : Neat x n := ⟨fun a e b m g lb h1 => N.gens a e b m g lb (Nat.lt_succ_of_lt h1),
      fun f e hd h1 => N.named f e hd (Nat.lt_succ_of_lt h1),
      fun s t c c₁ c₂ d₁ d₂ h1 h2 => N.once s t c c₁ c₂ d₁ d₂ (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | rfl
    · have ih := domain_started hP hs n N' h1
      cases he : x.event n with
      | none => exact ih
      | some e =>
        have hp := hP _ _ he
        cases e with
        | spawn c₁ c' d' =>
          by_cases hc : c' = c
          · subst hc
            cases N.once s n _ _ _ _ _ h (Nat.lt_succ_self n) hs he
            exact absurd h1 (Nat.lt_irrefl _)
          · show (if (c' == c) = true then (d', d') else _).1 = d
            rw [if_neg (by rw [beq_iff_eq]; exact hc)]
            exact ih
        | switchDomain | crash | crashWarm => exact hp.elim
        | _ => exact ih
    · rw [hs]
      show (if (c == c) = true then (d, d) else _).1 = d
      rw [if_pos (beq_self_eq_true c)]

theorem domain_first (hP : ∀ i e, x.event i = some e → e.Shared) {c : Nat} :
    ∀ n, (∀ s c₀ d, s < n → x.event s ≠ some (.spawn c₀ c d)) → x.domainAtIdx c n = x.domain0 c
  | 0, _ => rfl
  | n + 1, h => by
    have ih := domain_first hP (c := c) n fun s c₀ d h1 => h s c₀ d (Nat.lt_succ_of_lt h1)
    unfold Execution.domainAtIdx Execution.domIdxFrom
    cases he : x.event n with
    | none => exact ih
    | some e =>
      have hp := hP _ _ he
      cases e with
      | spawn c₁ c' d' =>
        have hc : c' ≠ c := by
          rintro rfl
          exact h n c₁ d' (Nat.lt_succ_self n) he
        show (if (c' == c) = true then (d', d') else _).1 = _
        rw [if_neg (by rw [beq_iff_eq]; exact hc)]
        exact ih
      | switchDomain | crash | crashWarm => exact hp.elim
      | _ => exact ih

/-- The domain B names for a context at an event of it is the one its start gave it. -/
theorem Neat.owner (N : Neat x n) (hP : ∀ i e, x.event i = some e → e.Shared) (hw : x.WellFormed)
    (he : x.event n = some e) (hh : e.ofHw = false) {o : Nat} (h : x.DomainAt e.ctx n o) :
    o = x.domainAtIdx e.ctx n := by
  rcases h with ⟨_, _, -, h, -⟩ | ⟨-, ⟨s, c₀, h, h1, -⟩ | ⟨h, h1⟩⟩
  · exact (hP _ _ h).elim
  · exact (domain_started hP h n N (hw.hbForward _ _ h1)).symm
  · rw [domain_first hP n fun s c₀ d h2 h3 => h s c₀ d h3 (.sw (.inr (.inr (.inl ⟨c₀, _, d, e, h2, h3, he, rfl, hh⟩))))]
    exact h1.symm

/-- An event that is only time keeps the record of the cells neat. -/
theorem Neat.idle (N : Neat x n) {e : Ev} (he : x.event n = some e) (hi : e.idle = true) : Neat x (n + 1) := by
  refine N.succ he ?_ ?_ ?_
  · rintro b m g lb ⟨_, _, _, _, _, _, _, rfl⟩
    cases hi
  · rintro hd ⟨_, _, _, rfl⟩
    cases hi
  · rintro c₁ c d₁ rfl
    cases hi

end Gabbro.Core.Axiomatic
