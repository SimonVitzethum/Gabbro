module

public import Core.Trusted.Proofs.AB.Several.Memory.Life
public import Core.Trusted.Runs.CodeTransient

/-
  What outside parties hold in a memory safe run of A. A handle an outside party holds names a live cell or a revoked
  one (`Lent`), or the party would reach a dead cell: it may use what it holds at any time (`lent_reads`), so a program
  that frees a cell under an outside party is not memory safe. A word an outside party can write is `Open`; it can
  write it at any time (`open_writes`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {decl : Decl} {hw : Hw} {s : State} {st : Step} {outside : Ctx → Bool} {l : Nat}

/-- What outside parties hold, and the shape of cells. -/
structure Lent (outside : Ctx → Bool) (s : State) : Prop where
  use : ∀ c cap, outside c = true → cap ∈ s.held c →
    c ∈ s.capCtxs ∧ ((cap.loc, cap.gen) ∈ s.revoked ∨ Usable s c cap)
  cell : ∀ b cell, s.cells b = some cell → 0 < cell.size ∧ (cell.exec = true → cell.kind = .data)

theorem Lent.start (outside : Ctx → Bool) (dom : Ctx → Domain) : Lent outside (State.empty dom none) :=
  ⟨fun _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem Lent.crash (L : Lent outside s) : Lent outside (Step.apply s .crash) := by
  refine ⟨fun _ _ _ h => (by cases h), fun b cell h => ?_⟩
  obtain ⟨cell₀, h1, rfl⟩ := Option.map_eq_some_iff.mp (show (s.cells b).map _ = some cell from h)
  exact L.cell b cell₀ h1

theorem Lent.step (L : Lent outside s) (ht : st.tracked = true) (h1 : memorySafeAt s st) (h2 : confinementAt s st)
    (h4 : ∀ c v d shp, st = .free c v d shp → ∀ c' cap, outside c' = true → cap ∈ s.held c' →
      cap.loc = v.loc → cap.gen ≠ v.gen) (hv : s.revoked = []) : Lent outside (st.apply s) := by
  have old : ∀ c cap, outside c = true → cap ∈ s.held c → c ∈ s.capCtxs ∧ Usable s c cap := fun c cap h5 h6 =>
    ⟨(L.use c cap h5 h6).1, (L.use c cap h5 h6).2.resolve_left fun h => by rw [hv] at h; cases h⟩
  have still : ∀ {s' : State}, s'.cells = s.cells → s'.capCtxs = s.capCtxs →
      (∀ c cap, cap ∈ s'.held c → cap ∈ s.held c) → Lent outside s' := by
    intro s' e1 e3 e4
    refine ⟨fun c cap h5 h6 => ?_, by rw [e1]; exact L.cell⟩
    obtain ⟨h7, h8, h9⟩ := old c cap h5 (e4 c cap h6)
    exact ⟨by rw [e3]; exact h7, .inr ⟨h6, by rw [e1]; exact h9⟩⟩
  -- a handle passed on
  have pass : ∀ {s' : State} {c d : Ctx} {cap : Cap}, s'.cells = s.cells → s'.capCtxs = d :: c :: s.capCtxs → Usable s
      c cap →
      (∀ c' cap', cap' ∈ s'.held c' → cap' ∈ s.held c' ∨ (c' = d ∧ cap' = cap)) → Lent outside s' := by
    intro s' c d cap e1 e3 hu e4
    refine ⟨fun c' cap' h5 h6 => ?_, by rw [e1]; exact L.cell⟩
    rw [e3]
    rcases e4 c' cap' h6 with h7 | ⟨rfl, rfl⟩
    · obtain ⟨h8, -, h9⟩ := old c' cap' h5 h7
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h8), .inr ⟨h6, by rw [e1]; exact h9⟩⟩
    · exact ⟨List.mem_cons_self, .inr ⟨h6, by rw [e1]; exact hu.2⟩⟩
  cases st with
  | alloc c b m lb k p d ly ex shp =>
    obtain ⟨-, h6, h7, h8, -⟩ := h1
    refine ⟨fun c' cap h9 h10 => ?_, fun b' cell h9 => ?_⟩
    · replace h10 : cap ∈ (if c' = c then _ else s.held c') := h10
      have was : cap ∈ s.held c' → c' ∈ c :: s.capCtxs ∧ ((cap.loc, cap.gen) ∈ s.revoked ∨
          Usable ((Step.alloc c b m lb k p d ly ex shp).apply s) c' cap) := by
        intro h11
        obtain ⟨h12, -, cell, h13, h14, h15⟩ := old c' cap h9 h11
        refine ⟨List.mem_cons_of_mem _ h12, .inr ⟨h10, cell, ?_, h14, h15⟩⟩
        refine Eq.trans (if_neg fun h => ?_) h13
        rw [h6 cell (by rw [← h]; exact h13)] at h14
        cases h14
      split at h10
      · rename_i hc
        rcases List.mem_cons.mp h10 with rfl | h11
        · refine ⟨by rw [hc]; exact List.mem_cons_self, .inr ⟨?_, _, if_pos rfl, rfl, rfl⟩⟩
          show _ ∈ (if c' = c then _ else _)
          rw [if_pos hc]
          exact List.mem_cons_self
        · exact was (hc ▸ h11)
      · exact was h10
    · replace h9 : (if b' = b then some _ else s.cells b') = some cell := h9
      split at h9
      · cases h9
        exact ⟨h8, h7⟩
      · exact L.cell b' cell h9
  | free c v d shp =>
    refine ⟨fun c' cap h9 h10 => ?_, fun b' cell h9 => ?_⟩
    · have h11 : cap ∈ s.held c' := by
        replace h10 : cap ∈ (if c' = c then _ else s.held c') := h10
        split at h10
        · rename_i hc
          exact hc ▸ (List.mem_filter.mp h10).1
        · exact h10
      obtain ⟨h12, -, cell, h13, h14, h15⟩ := old c' cap h9 h11
      refine ⟨h12, .inr ⟨h10, cell, Eq.trans (if_neg fun h => ?_) h13, h14, h15⟩⟩
      refine h4 _ _ _ _ rfl c' cap h9 h11 h ?_
      rcases h1 with ⟨⟨-, c₁, h16, -, h17⟩, -⟩ | ⟨-, h16, -⟩
      · rw [h] at h13
        cases h13.symm.trans h16
        exact h15.trans h17.symm
      · rw [hv] at h16; cases h16
    · replace h9 : (if b' = v.loc then (s.cells v.loc).map _ else s.cells b') = some cell := h9
      split at h9
      · obtain ⟨c₁, h10, rfl⟩ := Option.map_eq_some_iff.mp h9
        exact L.cell _ c₁ h10
      · exact L.cell b' cell h9
  | endCtx c shp =>
    refine still rfl rfl fun c' cap h5 => ?_
    replace h5 : cap ∈ (if c' = c then [] else s.held c') := h5
    split at h5
    · cases h5
    · exact h5
  | grant c d cap a shp =>
    refine pass (c := c) (d := d) (cap := cap) rfl rfl h2 fun c' cap' h5 => ?_
    replace h5 : cap' ∈ (if c' = d then s.given c d cap else if c' = c then _ else s.held c') := h5
    split at h5
    · rename_i hc
      exact (mem_given.mp h5).elim (fun h => .inr ⟨hc, h⟩) fun h => .inl (hc ▸ h)
    · split at h5
      · rename_i hc
        exact .inl (hc ▸ (List.mem_filter.mp h5).1)
      · exact .inl h5
  | share c d cap shp =>
    refine pass (c := c) (d := d) (cap := cap) rfl rfl h2 fun c' cap' h5 => ?_
    replace h5 : cap' ∈ (if c' = d then s.given c d cap else s.held c') := h5
    split at h5
    · rename_i hc
      exact (mem_given.mp h5).elim (fun h => .inr ⟨hc, h⟩) fun h => .inl (hc ▸ h)
    · exact .inl h5
  | access | lockWait | lockAcquire | lockRelease | spawn | spawnFail | join | tick | touch | allocFail | send |
    ask | recv | clause | mark | require =>
    exact still rfl rfl fun _ _ h => h
  | _ => cases ht

/-- Every word of a cell lies on its pages. -/
theorem onPages_of_mem (hp : hw.pageWords ≠ 0) {b m : Nat} (h1 : b ≤ l) (h2 : l < b + m) : OnPages hw b m l := by
  refine ⟨Nat.le_trans (Nat.div_mul_le_self _ _) h1, ?_⟩
  have h3 := Nat.lt_div_mul_add (a := b + m + hw.pageWords - 1) (Nat.pos_of_ne_zero hp)
  omega

/-- After a cell is freed under an outside party, the party may still read it through its cached translation. -/
theorem lent_reads (hp : hw.pageWords ≠ 0) (hw' : ∀ l, s.word l < 2 ^ 64) (L : Lent decl.outside s) {c d t shp : Nat}
    {v cap : Cap} (hc : decl.outside c = false) (hd : decl.outside d = true) (hh : cap ∈ s.held d) (hl : cap.loc =
        v.loc)
    (hg : cap.gen = v.gen) (hr : (cap.loc, cap.gen) ∉ s.revoked) (hu : Usable s c v) : ∃ ev,
      OutsideStep decl hw hw.confined hw.faults hw.crashes ((Step.free c v t shp).apply s) (.access d cap ev none 0) ∧
      ¬ memorySafeAt ((Step.free c v t shp).apply s) (.access d cap ev none 0) := by
  obtain ⟨-, cell, h1, h2, h3⟩ := hu
  have hne : d ≠ c := fun h => by rw [h, hc] at hd; cases hd
  have hh' : cap ∈ ((Step.free c v t shp).apply s).held d := by
    show cap ∈ (if d = c then _ else s.held d)
    rw [if_neg hne]
    exact hh
  have hdead : ∀ c₁, ((Step.free c v t shp).apply s).cells cap.loc = some c₁ → c₁.state ≠ .live := by
    intro c₁ h4
    replace h4 : (if cap.loc = v.loc then (s.cells v.loc).map _ else s.cells cap.loc) = some c₁ := h4
    rw [if_pos hl, h1] at h4
    cases h4
    exact nofun
  refine ⟨⟨d, .read, cap.loc, .rlx, s.word cap.loc, none, 0, 0, 0, {}, none, none⟩, ⟨hd, nofun, fun _ => .inl
      ⟨hh', nofun,
      .inr ⟨.inr
    ⟨hr, ⟨cap, hh', rfl, rfl⟩, fun c₁ h4 _ => hdead c₁ h4⟩, cell.size, ?_, onPages_of_mem hp (Nat.le_refl _)
      (Nat.lt_add_of_pos_right (L.cell _ _ h1).1), fun c₁ h4 h5 => absurd h5 (hdead c₁ h4)⟩⟩, rfl, .inr rfl, rfl, rfl,
    rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, hw' _, fun _ => ⟨fun _ => rfl, fun _ => .inl rfl⟩⟩, fun h => ?_⟩
  · show (d, cap.loc, cap.gen, cell.size) ∈ (match s.cells v.loc with | some c₁ => _ | none => _)
    rw [h1]
    show _ ∈ (if cell.gen = v.gen ∧ cell.state = .live then s.staleEntries v cell.size ++ s.devCache else s.devCache)
    rw [if_pos ⟨h3.symm, h2⟩]
    refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨d, (L.use d cap hd hh).1, ?_⟩)
    rw [if_pos (List.any_eq_true.mpr ⟨cap, hh, by rw [hl, hg, beq_self_eq_true, beq_self_eq_true]; rfl⟩), hl, hg]
  · obtain ⟨⟨-, c₁, h4, h5, -⟩, -⟩ := h
    exact hdead c₁ h4 h5

/-- An outside party holds a writable handle of the live cell the word `l` is in, and may use it. -/
def Open (decl : Decl) (hw : Hw) (s : State) (l : Nat) : Prop :=
  ∃ d cap cell, decl.outside d = true ∧ cap ∈ s.held d ∧ cap.write = true ∧ s.cells cap.loc = some cell ∧
    cell.state = .live ∧ cap.gen = cell.gen ∧ cap.loc ≤ l ∧ l < cap.loc + cell.size ∧
    (hw.confined d = true → cell.kind ≠ .key) ∧ (cap.loc, cap.gen) ∉ s.revoked

/-- An outside party may write an open word at any time. -/
theorem open_writes (hp : hw.pageWords ≠ 0) (hcoh : hw.dmaCoherent = true) (h : Open decl hw s l) :
    ∃ d cap ev, decl.outside d = true ∧ ev.ctx = d ∧ ev.loc = l ∧ ev.kind.writes = true ∧
      OutsideStep decl hw hw.confined hw.faults hw.crashes s (.access d cap ev none 0) := by
  obtain ⟨d, cap, cell, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨d, cap, ⟨d, .write, l, .rlx, 0, none, ((cell.layout (l - cap.loc)).getD (0, 0)).2,
    ((cell.layout (l - cap.loc)).getD (0, 0)).1, 0, {}, none, none⟩, h1, rfl, rfl, rfl, h1, fun _ => hcoh, fun hc =>
        .inl ⟨h2,
      fun _ => h3, .inl ⟨h10, cell, h4, h6, h9 hc, onPages_of_mem hp h7 h8, fun _ _ => ?_⟩⟩, rfl, .inl rfl, rfl, rfl,
    rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, Nat.two_pow_pos 64, nofun⟩
  show cell.layout (l - cap.loc) = none ∨ cell.layout (l - cap.loc) = some (((cell.layout (l - cap.loc)).getD (0, 0)).1,
    ((cell.layout (l - cap.loc)).getD (0, 0)).2)
  cases cell.layout (l - cap.loc) with
  | none => exact .inl rfl
  | some p => exact .inr rfl

end Gabbro.Core.Axiomatic
