module

public import Core.Trusted.Goal.LegsSteps
public import Core.Trusted.Proofs.Ideal.Move.Hidden
public import Core.Trusted.Proofs.Ref.Given

/-
  Who holds a cell. In a memory-safe run two contexts hold one live cell only if it was passed on (`Holders`), so a
  context that holds a cell never passed on is alone with it (`Own.alone`), and stays so, forwards and backwards,
  across every step but its own visible ones and the ends of it (`Alone.next`, `Own.back`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- What the handles held say: none is newer than its cell, two holders of the current cell mean it was passed on, and
    queued device writes are of outside parties. -/
structure Holders (out : Ctx → Bool) (s : State) : Prop where
  known : ∀ c, ∀ cap ∈ s.held c, ∃ cell, s.cells cap.loc = some cell ∧ cap.gen ≤ cell.gen
  shared : ∀ c d, ∀ cap ∈ s.held c, ∀ cap' ∈ s.held d, ∀ cell, c ≠ d → cap'.loc = cap.loc →
    s.cells cap.loc = some cell → cap.gen = cell.gen → cap'.gen = cell.gen → cap.loc ∈ s.sharedCells
  posters : ∀ p ∈ s.devPending, out p.1 = true

/-- What `Step.apply` may do to the handles, cells and passed cells, besides an allocation: it changes no size and no
    generation, and every handle held after it was held before, by the same context or as one passed on. -/
structure Narrows (s t : State) : Prop where
  cells : ∀ b, (t.cells b).map Cell.gen = (s.cells b).map Cell.gen
  held : ∀ c, ∀ cap ∈ t.held c, (∃ x ∈ s.held c, x.loc = cap.loc ∧ x.gen = cap.gen) ∨
    (cap.loc ∈ t.sharedCells ∧ ∃ d, ∃ x ∈ s.held d, x.loc = cap.loc ∧ x.gen = cap.gen)
  shared : ∀ b, b ∈ s.sharedCells → b ∈ t.sharedCells
  pending : ∀ p ∈ t.devPending, p ∈ s.devPending

theorem gen_of_map {o o' : Option Cell} (h : o'.map Cell.gen = o.map Cell.gen) {cell : Cell} (hc : o' = some cell) :
    ∃ cell', o = some cell' ∧ cell'.gen = cell.gen := by
  subst hc
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, (Option.some.inj h).symm⟩

theorem Holders.narrow {out : Ctx → Bool} {s t : State} (h : Holders out s) (hn : Narrows s t) : Holders out t where
  known c cap hc := by
    have h1 : ∃ d, ∃ x ∈ s.held d, x.loc = cap.loc ∧ x.gen = cap.gen := by
      rcases hn.held c cap hc with h1 | ⟨-, h1⟩
      · exact ⟨c, h1⟩
      · exact h1
    obtain ⟨d, x, hx, hl, hg⟩ := h1
    obtain ⟨cell, h2, h3⟩ := h.known d x hx
    rw [hl] at h2
    obtain ⟨cell', h4, h5⟩ := gen_of_map (hn.cells cap.loc).symm h2
    exact ⟨cell', h4, by rw [h5, ← hg]; exact h3⟩
  shared c d cap hc cap' hd cell hne hl hcell hg hg' := by
    rcases hn.held c cap hc with ⟨x, hx, h1, h2⟩ | ⟨h1, -⟩
    · rcases hn.held d cap' hd with ⟨y, hy, h3, h4⟩ | ⟨h3, -⟩
      · obtain ⟨cell', h5, h6⟩ := gen_of_map (hn.cells cap.loc) hcell
        have h7 := h.shared c d x hx y hy cell' hne (by rw [h3, h1, hl]) (by rw [h1]; exact h5)
          (by rw [h2, h6]; exact hg) (by rw [h4, h6]; exact hg')
        rw [h1] at h7
        exact hn.shared _ h7
      · rw [← hl]; exact h3
    · exact h1
  posters p hp := h.posters p (hn.pending p hp)

theorem Narrows.rfl' {s : State} : Narrows s s :=
  ⟨fun _ => rfl, fun _ cap h => Or.inl ⟨cap, h, rfl, rfl⟩, fun _ h => h, fun _ h => h⟩

theorem gens_mark (s : State) (l b : Loc) (f : CellState) :
    ((upd s.cells l ((s.cells l).map fun cell => { cell with state := f })) b).map Cell.gen =
      (s.cells b).map Cell.gen := by
  unfold upd
  by_cases h : b = l
  · subst h
    rw [if_pos rfl]
    cases s.cells b <;> rfl
  · rw [if_neg h]

theorem mem_upd {f : Ctx → List Cap} {c d : Ctx} {l : List Cap} {cap : Cap} (h : cap ∈ upd f c l d) :
    (d = c ∧ cap ∈ l) ∨ (d ≠ c ∧ cap ∈ f d) := by
  unfold upd at h
  by_cases hd : d = c
  · rw [if_pos hd] at h; exact Or.inl ⟨hd, h⟩
  · rw [if_neg hd] at h; exact Or.inr ⟨hd, h⟩

/-- A context gives up handles. -/
theorem held_less {s : State} {t : List Loc} {c : Ctx} {l : List Cap} (hl : ∀ x ∈ l, x ∈ s.held c) :
    ∀ d, ∀ cap ∈ upd s.held c l d, (∃ x ∈ s.held d, x.loc = cap.loc ∧ x.gen = cap.gen) ∨
      (cap.loc ∈ t ∧ ∃ d, ∃ x ∈ s.held d, x.loc = cap.loc ∧ x.gen = cap.gen) := by
  intro d cap h
  rcases mem_upd h with ⟨rfl, h1⟩ | ⟨-, h1⟩
  · exact Or.inl ⟨cap, hl _ h1, rfl, rfl⟩
  · exact Or.inl ⟨cap, h1, rfl, rfl⟩

theorem narrows_of_books {s t : State} (h1 : t.cells = s.cells) (h2 : t.held = s.held)
    (h3 : t.sharedCells = s.sharedCells) (h4 : ∀ p ∈ t.devPending, p ∈ s.devPending) : Narrows s t where
  cells b := by rw [h1]
  held c cap h := by rw [h2] at h; exact Or.inl ⟨cap, h, rfl, rfl⟩
  shared b h := by rw [h3]; exact h
  pending := h4

theorem mem_of_eraseP {α : Type} {p : α → Bool} {l : List α} {x : α} (h : x ∈ (l.reverse.eraseP p).reverse) : x ∈ l :=
  List.mem_reverse.mp (List.mem_of_mem_eraseP (List.mem_reverse.mp h))

/-- Every step but an allocation, a posted device write and a restore narrows the handles. -/
theorem Step.narrows {s : State} (r : Step) (hm : memorySafeAt s r)
    (h1 : r.allocExtent = none) (h2 : ∀ c via ev, r ≠ .devWrite c via ev) (h3 : ∀ snap, r ≠ .restore snap) :
    Narrows s (r.apply s) := by
  cases r with
  | alloc => cases h1
  | allocFresh => cases h1
  | devWrite c via ev => exact absurd rfl (h2 c via ev)
  | restore snap => exact absurd rfl (h3 snap)
  | free c via dur shp =>
      exact ⟨fun b => gens_mark s via.loc b .freed, held_less fun x hx => (List.mem_filter.mp hx).1, fun _ h => h,
        fun _ h => h⟩
  | quarantine c via shp =>
      exact ⟨fun b => gens_mark s via.loc b .quarantined, held_less fun x hx => (List.mem_filter.mp hx).1,
        fun _ h => h, fun _ h => h⟩
  | revoke c via shp =>
      exact ⟨fun b => gens_mark s via.loc b .quarantined, held_less fun x hx => (List.mem_filter.mp hx).1,
        fun _ h => h, fun _ h => h⟩
  | grant c d cap a shp =>
      refine ⟨fun _ => rfl, fun e x hx => ?_, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
      rcases mem_upd hx with ⟨rfl, h⟩ | ⟨-, h⟩
      · rcases mem_given.mp h with rfl | h
        · exact Or.inr ⟨List.mem_cons_self, c, x, hm.1, rfl, rfl⟩
        · exact Or.inl ⟨x, h, rfl, rfl⟩
      · rcases mem_upd h with ⟨rfl, h⟩ | ⟨-, h⟩
        · exact Or.inl ⟨x, (List.mem_filter.mp h).1, rfl, rfl⟩
        · exact Or.inl ⟨x, h, rfl, rfl⟩
  | share c d cap shp =>
      refine ⟨fun _ => rfl, fun e x hx => ?_, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
      rcases mem_upd hx with ⟨rfl, h⟩ | ⟨-, h⟩
      · rcases mem_given.mp h with rfl | h
        · exact Or.inr ⟨List.mem_cons_self, c, x, hm.1, rfl, rfl⟩
        · exact Or.inl ⟨x, h, rfl, rfl⟩
      · exact Or.inl ⟨x, h, rfl, rfl⟩
  | endCtx c shp =>
      exact ⟨fun _ => rfl, held_less fun x hx => absurd hx List.not_mem_nil, fun _ h => h, fun _ h => h⟩
  | switchDomain c d shp =>
      exact ⟨fun _ => rfl, held_less fun x hx => absurd hx List.not_mem_nil, fun _ h => h, fun _ h => h⟩
  | resetDev d =>
      exact ⟨fun _ => rfl, held_less fun x hx => absurd hx List.not_mem_nil, fun _ h => h,
        fun _ h => absurd h List.not_mem_nil⟩
  | protect c via shp =>
      refine ⟨fun _ => rfl, fun e x hx => ?_, fun _ h => h, fun _ h => h⟩
      rcases mem_upd hx with ⟨rfl, h⟩ | ⟨-, h⟩
      · obtain ⟨y, hy, h4⟩ := List.mem_map.mp h
        refine Or.inl ⟨y, hy, ?_⟩
        subst h4
        split <;> exact ⟨rfl, rfl⟩
      · exact Or.inl ⟨x, h, rfl, rfl⟩
  | preempt c c' shp =>
      refine ⟨fun _ => rfl, fun e x hx => ?_, fun _ h => List.mem_append_right _ h, fun _ h => h⟩
      rcases mem_upd hx with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h List.not_mem_nil
      · rcases mem_upd h with ⟨rfl, h⟩ | ⟨-, h⟩
        · rcases List.mem_append.mp h with h | h
          · exact Or.inr ⟨List.mem_append_left _ (List.mem_map_of_mem h), c', x, h, rfl, rfl⟩
          · exact Or.inl ⟨x, h, rfl, rfl⟩
        · exact Or.inl ⟨x, h, rfl, rfl⟩
  | crash =>
      exact ⟨fun b => by change ((s.cells b).map _).map _ = _; cases s.cells b <;> rfl,
        fun _ _ h => absurd h List.not_mem_nil, fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | crashWarm =>
      exact ⟨fun b => by change ((s.cells b).map _).map _ = _; cases s.cells b <;> rfl,
        fun _ _ h => absurd h List.not_mem_nil, fun _ h => h, fun _ h => h⟩
  | drainDev l => exact narrows_of_books rfl rfl rfl fun _ h => (List.mem_filter.mp h).1
  | drainDevTo c via ev v => exact narrows_of_books rfl rfl rfl fun _ h => mem_of_eraseP h
  | _ => exact narrows_of_books rfl rfl rfl fun _ h => h

/-- The books of an allocation. -/
theorem Holders.create {out : Ctx → Bool} {s t : State} (h : Holders out s) {c : Ctx} {base : Loc} {cell : Cell}
    (hg : cell.gen = (s.cells base).elim 0 fun x => x.gen + 1) (h1 : t.cells = upd s.cells base (some cell))
    (h2 : t.held = upd s.held c (⟨base, cell.gen, true⟩ :: s.held c)) (h3 : t.sharedCells = s.sharedCells)
    (h4 : t.devPending = s.devPending) : Holders out t := by
  have hold : ∀ d, ∀ cap ∈ t.held d, cap.loc = base ∧ cap.gen = cell.gen ∧ d = c ∨ cap ∈ s.held d := by
    intro d cap hc
    rw [h2] at hc
    rcases mem_upd hc with ⟨rfl, hc⟩ | ⟨-, hc⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr hc
    · exact Or.inr hc
  have hlt : ∀ d, ∀ cap ∈ s.held d, cap.loc = base → cap.gen < cell.gen := by
    intro d cap hc hl
    obtain ⟨x, hx, hle⟩ := h.known d cap hc
    rw [hl] at hx
    rw [hg, hx]
    exact Nat.lt_succ_of_le hle
  refine ⟨fun d cap hc => ?_, fun d e cap hc cap' hd x hne hl hx hg1 hg2 => ?_, fun p hp => ?_⟩
  · rw [h1]
    by_cases hb : cap.loc = base
    · refine ⟨cell, by unfold upd; rw [if_pos hb], ?_⟩
      rcases hold d cap hc with ⟨-, h5, -⟩ | h5
      · exact Nat.le_of_eq h5
      · exact Nat.le_of_lt (hlt d cap h5 hb)
    · obtain ⟨x, hx, hle⟩ := h.known d cap (by
        rcases hold d cap hc with ⟨h5, -⟩ | h5
        · exact absurd h5 hb
        · exact h5)
      exact ⟨x, by unfold upd; rw [if_neg hb]; exact hx, hle⟩
  · rw [h1] at hx
    rw [h3]
    by_cases hb : cap.loc = base
    · unfold upd at hx
      rw [if_pos hb] at hx
      cases hx
      have h5 : d = c := by
        rcases hold d cap hc with ⟨-, -, h5⟩ | h5
        · exact h5
        · exact absurd hg1 (Nat.ne_of_lt (hlt d cap h5 hb))
      have h6 : e = c := by
        rcases hold e cap' hd with ⟨-, -, h6⟩ | h6
        · exact h6
        · exact absurd hg2 (Nat.ne_of_lt (hlt e cap' h6 (hl.trans hb)))
      exact absurd (h5.trans h6.symm) hne
    · unfold upd at hx
      rw [if_neg hb] at hx
      refine h.shared d e cap ?_ cap' ?_ x hne hl hx hg1 hg2
      · rcases hold d cap hc with ⟨h5, -⟩ | h5
        · exact absurd h5 hb
        · exact h5
      · rcases hold e cap' hd with ⟨h5, -⟩ | h5
        · exact absurd (hl.symm.trans h5) hb
        · exact h5
  · rw [h4] at hp; exact h.posters p hp

/-- Memory-safe steps keep what the handles say; only outside parties post device writes, and no host restores. -/
theorem Holders.next {out : Ctx → Bool} {s : State} (h : Holders out s) {r : Step} (hm : memorySafeAt s r)
    (h2 : ∀ c via ev, r = .devWrite c via ev → out c = true) (h3 : ∀ snap, r ≠ .restore snap) :
    Holders out (r.apply s) := by
  cases r with
  | alloc c base size label kind purpose dur layout exec shp => exact h.create rfl rfl rfl rfl rfl
  | allocFresh c base size label kind purpose dur layout exec shp content => exact h.create rfl rfl rfl rfl rfl
  | devWrite c via ev =>
      refine ⟨h.known, h.shared, fun p hp => ?_⟩
      rcases List.mem_cons.mp (show p ∈ (c, via, ev) :: s.devPending from hp) with rfl | hp
      · exact h2 c via ev rfl
      · exact h.posters p hp
  | restore snap => exact absurd rfl (h3 snap)
  | _ => exact h.narrow (Step.narrows _ hm rfl (fun _ _ _ => nofun) (fun _ => nofun))

theorem Holders.start {out : Ctx → Bool} {s : State} (h1 : s.held = fun _ => []) (h2 : s.devPending = []) :
    Holders out s where
  known c cap h := by rw [h1] at h; exact absurd h List.not_mem_nil
  shared c d cap h := by rw [h1] at h; exact absurd h List.not_mem_nil
  posters p h := by rw [h2] at h; exact absurd h List.not_mem_nil

end Gabbro.Core.Ref
