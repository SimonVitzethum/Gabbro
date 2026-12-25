module

public import Core.Trusted.Proofs.AB.Several.Beside.Track
public import Core.Trusted.Proofs.Ref.Given
public import Core.Trusted.Proofs.Ref.Satisfiable.Base

/-
  The cells of a memory safe run of A by the steps a program with several contexts makes: which step made the cell that
  stands at a base (`life`), how long it lives (`ends`), and that who uses a handle does so after the cell was made
  (`first`): the handle came to it by its own allocation, or by a grant or a share that is ordered before its use. The
  run begins in a state in which nothing is in use (`Fallow`): the empty one, or one a crash left.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {s₀ : State} {run : Run} {i j n b m : Nat} {cell cell' : Cell} {st : Step}

/-- Nothing is in use: every cell is freed, no context holds a handle or a lock or waits for one, and only context `0`
    has started. So is the state at the start and after a crash. -/
structure Fallow (s : State) : Prop where
  cells : ∀ b cell, s.cells b = some cell → cell.state = .freed
  held : ∀ c, s.held c = []
  revoked : s.revoked = []
  fresh : s.freshFree = []
  dur : s.durRegion = none
  locks : ∀ l, s.locks l = none
  ticket : ∀ c l, s.ticket c l = none
  queue : s.serving = s.nextTicket
  started : ∀ c, s.started c = decide (c = 0)
  ended : ∀ c, s.ended c = false
  aliases : s.aliases = []

theorem Fallow.empty (dom : Ctx → Domain) : Fallow (State.empty dom none) :=
  ⟨fun _ _ h => (by cases h), fun _ => rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl,
    fun _ => rfl, rfl⟩

/-- A crash ends everything in use. -/
theorem Fallow.crash {s : State} (h1 : s.revoked = []) (h2 : s.durRegion = none) : Fallow (Step.apply s .crash) :=
  ⟨fun b cell h => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp (show (s.cells b).map _ = some cell from h)
    rfl, fun _ => rfl, h1, rfl, h2, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- The state before step `n` of a run from `s₀`. -/
abbrev Before (s₀ : State) (run : Run) (n : Nat) : State := s₀.after (run.take n)

theorem before_succ (h : run[n]? = some st) : Before s₀ run (n + 1) = st.apply (Before s₀ run n) :=
  (after_take_succ h).symm

/-- Step `a` made the cell of `m` words at the base `b`, and no step since made one there before step `n`. -/
def MadeAt (run : Run) (a n b m : Nat) : Prop :=
  a < n ∧ (run[a]?).bind Step.allocExtent = some (b, m) ∧
    ∀ k, a < k → k < n → ∀ m', (run[k]?).bind Step.allocExtent ≠ some (b, m')

/-- The step frees a cell at `b`. -/
def _root_.Gabbro.Core.Ref.Step.FreesAt (st : Step) (b : Nat) : Prop := ∃ c v d shp, st = .free c v d shp ∧ v.loc = b

/-- What a step does to the cell at a base: it makes one there, frees it or leaves it. -/
theorem cells_step (h : st.tracked = true) (s : State) (b : Nat) :
    (∃ m cell, st.allocExtent = some (b, m) ∧ (st.apply s).cells b = some cell ∧ cell.size = m ∧ cell.state = .live ∧
      cell.gen = (s.cells b).elim 0 fun c => c.gen + 1) ∨
    (st.FreesAt b ∧ st.allocExtent = none ∧
      (st.apply s).cells b = (s.cells b).map fun c => { c with state := .freed }) ∨
    ((∀ m, st.allocExtent ≠ some (b, m)) ∧ (st.apply s).cells b = s.cells b) := by
  cases st with
  | alloc c b' m lb k p d ly ex sh =>
    by_cases hb : b = b'
    · subst hb
      exact .inl ⟨m, _, rfl, if_pos rfl, rfl, rfl, rfl⟩
    · refine .inr (.inr ⟨fun m' h => hb ?_, if_neg hb⟩)
      cases h
      rfl
  | free c v d sh =>
    by_cases hb : b = v.loc
    · subst hb
      exact .inr (.inl ⟨⟨c, v, d, sh, rfl, rfl⟩, rfl, if_pos rfl⟩)
    · exact .inr (.inr ⟨nofun, if_neg hb⟩)
  | access | lockWait | lockAcquire | lockRelease | spawn | spawnFail | join | endCtx | tick | touch | allocFail |
    grant | share | send | ask | recv | clause | mark | require => exact .inr (.inr ⟨nofun, rfl⟩)
  | _ => cases h

/-- Where a handle a context holds after a step comes from. -/
theorem held_step (h : st.tracked = true) (s : State) {c : Ctx} {cap : Cap} (hc : cap ∈ (st.apply s).held c) :
    cap ∈ s.held c ∨ (st.ctx = c ∧ st.ofHw = false ∧ (∃ m, st.allocExtent = some (cap.loc, m)) ∧
      cap.gen = (s.cells cap.loc).elim 0 fun c => c.gen + 1) ∨
    (∃ c₀ a shp, st = .grant c₀ c cap a shp) ∨ ∃ c₀ shp, st = .share c₀ c cap shp := by
  cases st with
  | alloc c' b' m lb k p d ly ex sh =>
    replace hc : cap ∈ (if c = c' then _ else s.held c) := hc
    split at hc
    · rename_i hcc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact .inr (.inl ⟨hcc.symm, rfl, ⟨m, rfl⟩, rfl⟩)
      · exact .inl (hcc ▸ hc)
    · exact .inl hc
  | free c' v d sh =>
    replace hc : cap ∈ (if c = c' then _ else s.held c) := hc
    split at hc
    · rename_i hcc
      exact .inl (hcc ▸ (List.mem_filter.mp hc).1)
    · exact .inl hc
  | endCtx c' sh =>
    replace hc : cap ∈ (if c = c' then _ else s.held c) := hc
    split at hc
    · cases hc
    · exact .inl hc
  | grant c' d v a sh =>
    replace hc : cap ∈ (if c = d then s.given c' d v else if c = c' then _ else s.held c) := hc
    split at hc
    · rename_i hcd
      subst hcd
      rcases mem_given.mp hc with rfl | hc
      · exact .inr (.inr (.inl ⟨c', a, sh, rfl⟩))
      · exact .inl hc
    · split at hc
      · rename_i hcc
        exact .inl (hcc ▸ (List.mem_filter.mp hc).1)
      · exact .inl hc
  | share c' d v sh =>
    replace hc : cap ∈ (if c = d then s.given c' d v else s.held c) := hc
    split at hc
    · rename_i hcd
      subst hcd
      rcases mem_given.mp hc with rfl | hc
      · exact .inr (.inr (.inr ⟨c', sh, rfl⟩))
      · exact .inl hc
    · exact .inl hc
  | access | lockWait | lockAcquire | lockRelease | spawn | spawnFail | join | tick | touch | allocFail | send |
    ask | recv | clause | mark | require => exact .inl hc
  | _ => cases h

section Safe

variable (hT : ∀ (i : Nat) (st : Step), run[i]? = some st → st.tracked = true)
include hT

/-- The step that made the live cell at a base, and that it has been the same since. -/
theorem life (h0 : ∀ b c, s₀.cells b = some c → c.state = .freed) : ∀ n, n ≤ run.length → ∀ cell,
    (Before s₀ run n).cells b = some cell → cell.state = .live → ∃ a, MadeAt run a n b cell.size ∧
      ∀ i, a < i → i ≤ n → (Before s₀ run i).cells b = some cell
  | 0, _, cell, h, hl => by
    have h1 := h0 b cell h
    rw [hl] at h1
    cases h1
  | n + 1, hn, cell, h, hl => by
    have hg := List.getElem?_eq_getElem (l := run) hn
    have ht := hT n _ hg
    rw [before_succ hg] at h
    -- a step that makes no cell here
    have old : (Before s₀ run n).cells b = some cell → (∀ m, run[n].allocExtent ≠ some (b, m)) → ∃ a,
        MadeAt run a (n + 1) b cell.size ∧ ∀ i, a < i → i ≤ n + 1 → (Before s₀ run i).cells b = some cell := by
      intro h1 h4
      obtain ⟨a, ⟨h6, h7, h8⟩, h10⟩ := life h0 n (Nat.le_of_succ_le hn) cell h1 hl
      refine ⟨a, ⟨Nat.lt_succ_of_lt h6, h7, fun k h11 h12 m' h13 => ?_⟩, fun i h12 h13 => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h12 with h14 | rfl
        · exact h8 k h11 h14 m' h13
        · rw [hg] at h13
          exact h4 m' h13
      · rcases Nat.lt_or_eq_of_le h13 with h14 | rfl
        · exact h10 i h12 (Nat.le_of_lt_succ h14)
        · rw [before_succ hg]
          exact h
    rcases cells_step ht (Before s₀ run n) b with ⟨m, c₁, h1, h2, h3, h4, h5⟩ | ⟨-, h1, h2⟩ | ⟨h1, h2⟩
    · cases h2.symm.trans h
      refine ⟨n, ⟨Nat.lt_succ_self n, by rw [hg, h3]; exact h1, fun k h6 h7 => absurd h7 (Nat.not_lt.mpr h6)⟩,
        fun i h6 h7 => ?_⟩
      cases Nat.le_antisymm h7 h6
      rw [before_succ hg]
      exact h2
    · rw [h2] at h
      obtain ⟨c₁, h3, rfl⟩ := Option.map_eq_some_iff.mp h
      cases hl
    · rw [h2] at h
      exact old h h1

/-- The cells made at one base count up. -/
theorem gen_up (h : (Before s₀ run i).cells b = some cell) : ∀ j, i ≤ j → j ≤ run.length → ∃ c, (Before s₀ run
    j).cells b = some c ∧ cell.gen ≤ c.gen ∧
      ∀ a m, i ≤ a → a < j → (run[a]?).bind Step.allocExtent = some (b, m) → cell.gen < c.gen
  | 0, h1, _ => by
    cases Nat.le_zero.mp h1
    exact ⟨cell, h, Nat.le_refl _, fun _ _ _ h2 => absurd h2 (Nat.not_lt_zero _)⟩
  | j + 1, h1, h2 => by
    rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
    swap
    · exact ⟨cell, h, Nat.le_refl _, fun _ _ h4 h5 => absurd h5 (Nat.not_lt.mpr h4)⟩
    obtain ⟨c, h4, h5, h6⟩ := gen_up h j (Nat.le_of_lt_succ h3) (Nat.le_of_succ_le h2)
    have hg := List.getElem?_eq_getElem (l := run) h2
    have old : ∀ c', (Before s₀ run (j + 1)).cells b = some c' → c'.gen = c.gen →
        (∀ m, run[j].allocExtent ≠ some (b, m)) → ∃ c, (Before s₀ run (j + 1)).cells b = some c ∧ cell.gen ≤ c.gen ∧
          ∀ a m, i ≤ a → a < j + 1 → (run[a]?).bind Step.allocExtent = some (b, m) → cell.gen < c.gen := by
      intro c' h7 h8 h9
      refine ⟨c', h7, by rw [h8]; exact h5, fun a m h10 h11 h12 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h11 with h13 | rfl
      · rw [h8]; exact h6 a m h10 h13 h12
      · rw [hg] at h12
        exact absurd h12 (h9 m)
    rw [before_succ hg] at old ⊢
    rcases cells_step (hT j _ hg) (Before s₀ run j) b with ⟨m, c₁, h7, h8, -, -, h9⟩ | ⟨-, h7, h8⟩ | ⟨h7, h8⟩
    · rw [h4] at h9
      have h10 : cell.gen < c₁.gen := by rw [h9]; exact Nat.lt_succ_of_le h5
      exact ⟨c₁, h8, Nat.le_of_lt h10, fun _ _ _ _ _ => h10⟩
    · rw [h4] at h8
      exact old _ h8 rfl fun m => by rw [h7]; exact nofun
    · exact old c (h8.trans h4) rfl h7

variable (hS : MemorySafe s₀ run)
include hS

/-- A live cell is there until a step frees it. -/
theorem ends (h : (Before s₀ run i).cells b = some cell) (hl : cell.state = .live) : ∀ j, i ≤ j → j ≤ run.length →
    (Before s₀ run j).cells b = some cell ∨ ∃ f st, i ≤ f ∧ f < j ∧ run[f]? = some st ∧ st.FreesAt b ∧
      (Before s₀ run f).cells b = some cell
  | 0, h1, _ => by
    cases Nat.le_zero.mp h1
    exact .inl h
  | j + 1, h1, h2 => by
    rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
    swap
    · exact .inl h
    rcases ends h hl j (Nat.le_of_lt_succ h3) (Nat.le_of_succ_le h2) with h4 | ⟨f, st, h4, h5, h6⟩
    swap
    · exact .inr ⟨f, st, h4, Nat.lt_succ_of_lt h5, h6⟩
    have hg := List.getElem?_eq_getElem (l := run) h2
    rcases cells_step (hT j _ hg) (Before s₀ run j) b with ⟨m, c₁, h7, -⟩ | ⟨h7, -⟩ | ⟨-, h8⟩
    · -- no allocation takes the place of a live cell
      have h8 := hS j _ hg
      cases hq : run[j] with
      | alloc =>
        rw [hq] at h7 h8
        cases h7
        have h9 := h8.2.1 cell h4
        rw [hl] at h9
        cases h9
      | allocFresh =>
        have h9 := hT j _ hg
        rw [hq] at h9
        cases h9
      | _ => rw [hq] at h7; cases h7
    · exact .inr ⟨j, _, Nat.le_of_lt_succ h3, Nat.lt_succ_self j, hg, h7, h4⟩
    · rw [before_succ hg]
      exact .inl (h8.trans h4)

omit hS in
theorem revoked_none (h0 : s₀.revoked = []) : ∀ n, n ≤ run.length → (Before s₀ run n).revoked = []
  | 0, _ => h0
  | n + 1, h => by
    have hg := List.getElem?_eq_getElem (l := run) h
    have ht := hT n _ hg
    rw [before_succ hg]
    refine Eq.trans ?_ (revoked_none h0 n (Nat.le_of_succ_le h))
    cases hq : run[n] <;> first | rfl | (rw [hq] at ht; cases ht)

/-- The handle came to the context before step `n`: by its own allocation, or by a grant or a share made after it. -/
def Came (s₀ : State) (run : Run) (c : Ctx) (cap : Cap) (n : Nat) : Prop :=
  ∃ a m, a < n ∧ (run[a]?).bind Step.allocExtent = some (cap.loc, m) ∧
    (∃ c₀, (Before s₀ run (a + 1)).cells cap.loc = some c₀ ∧ c₀.gen = cap.gen) ∧
    ((∃ st, run[a]? = some st ∧ st.ctx = c ∧ st.ofHw = false) ∨ ∃ g, StepHb run a g ∧ g < n ∧
      ((∃ c₀ a' shp, run[g]? = some (.grant c₀ c cap a' shp)) ∨ ∃ c₀ shp, run[g]? = some (.share c₀ c cap shp)))

omit hT hS in
/-- The cell of a handle is made before any step of the context it came to. -/
theorem Came.before {c : Ctx} {cap : Cap} (h : Came s₀ run c cap n) (hj : run[n]? = some st) (hc : st.ctx = c)
    (hh : st.ofHw = false) : ∃ a m, a < n ∧ (run[a]?).bind Step.allocExtent = some (cap.loc, m) ∧
      (∃ c₀, (Before s₀ run (a + 1)).cells cap.loc = some c₀ ∧ c₀.gen = cap.gen) ∧ StepHb run a n := by
  obtain ⟨a, m, h1, h2, h3, h4⟩ := h
  refine ⟨a, m, h1, h2, h3, ?_⟩
  rcases h4 with ⟨st', h4, h5, h6⟩ | ⟨g, h4, h5, ⟨_, _, _, h6⟩ | ⟨_, _, h6⟩⟩
  · exact .po h1 h4 hj (h5.trans hc.symm) h6 hh
  · exact .trans h4 (stepHb_of_grant h6 hj hc hh h5)
  · exact .trans h4 (stepHb_of_share h6 hj hc hh h5)

theorem came (h0 : ∀ c, s₀.held c = []) : ∀ n, n ≤ run.length → ∀ c cap, cap ∈ (Before s₀ run n).held c →
    Came s₀ run c cap n
  | 0, _, c, _, h => by
    rw [show (Before s₀ run 0).held c = [] from h0 c] at h
    cases h
  | n + 1, hn, c, cap, h => by
    have hg := List.getElem?_eq_getElem (l := run) hn
    have ih := came h0 n (Nat.le_of_succ_le hn)
    rw [before_succ hg] at h
    -- who gives a handle on can use it
    have given : ∀ c₀, Usable (Before s₀ run n) c₀ cap → run[n].ctx = c₀ → run[n].ofHw = false →
        ((∃ c₀ a' shp, run[n]? = some (.grant c₀ c cap a' shp)) ∨ ∃ c₀ shp, run[n]? = some (.share c₀ c cap shp)) →
        Came s₀ run c cap (n + 1) := by
      intro c₀ h1 h2 h3 h4
      obtain ⟨a, m, h5, h6, h7, h8⟩ := (ih c₀ cap h1.1).before hg h2 h3
      exact ⟨a, m, Nat.lt_succ_of_lt h5, h6, h7, .inr ⟨n, h8, Nat.lt_succ_self n, h4⟩⟩
    have hs := hS n _ hg
    rcases held_step (hT n _ hg) _ h with h1 | ⟨h1, h2, ⟨m, h3⟩, h4⟩ | ⟨c₀, a, shp, h1⟩ | ⟨c₀, shp, h1⟩
    · obtain ⟨a, m, h2, h3, h4, h5⟩ := ih c cap h1
      exact ⟨a, m, Nat.lt_succ_of_lt h2, h3, h4, h5.imp_right fun ⟨g, h6, h7, h8⟩ => ⟨g, h6, Nat.lt_succ_of_lt h7, h8⟩⟩
    · refine ⟨n, m, Nat.lt_succ_self n, by rw [hg]; exact h3, ?_, .inl ⟨_, hg, h1, h2⟩⟩
      rcases cells_step (hT n _ hg) (Before s₀ run n) cap.loc with ⟨m', c₁, -, h5, -, -, h6⟩ | ⟨-, h5, -⟩ | ⟨h5, -⟩
      · exact ⟨c₁, by rw [before_succ hg]; exact h5, h6.trans h4.symm⟩
      · rw [h5] at h3; cases h3
      · exact absurd h3 (h5 m)
    · rw [h1] at hs
      exact given c₀ hs (by rw [h1]; rfl) (by rw [h1]; rfl) (.inl ⟨c₀, a, shp, by rw [hg, h1]⟩)
    · rw [h1] at hs
      exact given c₀ hs (by rw [h1]; rfl) (by rw [h1]; rfl) (.inr ⟨c₀, shp, by rw [hg, h1]⟩)

/-- Who uses a handle does so after the cell was made. -/
theorem first (h0 : Fallow s₀) {c : Ctx} {cap : Cap} (hj : run[n]? = some st) (hc : st.ctx = c) (hh : st.ofHw = false)
    (hu : Usable (Before s₀ run n) c cap) (h : (Before s₀ run n).cells cap.loc = some cell) :
    ∃ a, MadeAt run a n cap.loc cell.size ∧ StepHb run a n ∧
      ∀ i, a < i → i ≤ n → (Before s₀ run i).cells cap.loc = some cell := by
  have hn : n ≤ run.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨a, m, h1, h2, ⟨c₀, h3, h4⟩, h5⟩ := (came hT hS h0.held n hn c cap hu.1).before hj hc hh
  obtain ⟨-, c₁, h8, hl, h9⟩ := hu
  cases h.symm.trans h8
  obtain ⟨a', h6, h7⟩ := life hT h0.cells n hn cell h hl
  have h10 : a' = a := by
    rcases Nat.lt_trichotomy a' a with h10 | h10 | h10
    · exact absurd h2 (h6.2.2 a h10 h1 m)
    · exact h10
    · obtain ⟨c₂, h11, -, h12⟩ := gen_up hT h3 n h1 hn
      cases h.symm.trans h11
      have h13 := h12 a' _ h10 h6.1 h6.2.1
      rw [h4, h9] at h13
      exact absurd h13 (Nat.lt_irrefl _)
  subst h10
  exact ⟨a', h6, h5, h7⟩

end Safe

end Gabbro.Core.Axiomatic
