module

public import Core.Trusted.Proofs.AB.Several.Light
public import Core.Trusted.Proofs.Ref.TakeoverRules
public import Core.Trusted.Proofs.Solo.Reads

/-
  Outside parties among themselves: where no context of the program frees or passes on memory, every cell is one an
  outside party made on whole pages (`Roams`), and what an outside party does is memory safe and confined
  (`Roams.env`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {decl : Decl} {hw : Hw} {s : State} {st : Step}

/-- Every cell is of whole pages and of plain words, and who holds a handle can use it. -/
structure Roams (hw : Hw) (s : State) : Prop where
  cell : ∀ b cell, s.cells b = some cell → b % hw.pageWords = 0 ∧ cell.size % hw.pageWords = 0 ∧
    b + cell.size ≤ 2 ^ 64 ∧ cell.layout = rawLayout cell.size ∧ cell.exec = false
  held : ∀ c cap, cap ∈ s.held c → Usable s c cap
  single : s.aliases = []
  dur : s.durRegion = none

theorem Roams.start (hw : Hw) (dom : Ctx → Domain) : Roams hw (State.empty dom none) :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), rfl, rfl⟩

/-- A step that leaves the cells and gives no handle. -/
theorem Roams.still (R : Roams hw s) {s' : State} (h1 : s'.cells = s.cells) (h2 : ∀ c cap, cap ∈ s'.held c → cap ∈
    s.held c)
    (h3 : s'.aliases = s.aliases) (h4 : s'.durRegion = s.durRegion) : Roams hw s' := by
  refine ⟨by rw [h1]; exact R.cell, fun c cap h => ?_, h3.trans R.single, h4.trans R.dur⟩
  obtain ⟨-, h5⟩ := R.held c cap (h2 c cap h)
  exact ⟨h, by rw [h1]; exact h5⟩

/-- After a crash nothing is held. -/
theorem Roams.crash (R : Roams hw s) : Roams hw (Step.apply s .crash) := by
  refine ⟨fun b cell h => ?_, fun _ _ h => absurd h List.not_mem_nil, rfl, R.dur⟩
  obtain ⟨cell', h1, rfl⟩ := Option.map_eq_some_iff.mp (show (s.cells b).map _ = some cell from h)
  exact R.cell b cell' h1

/-- What an outside party does is memory safe and confined, where it is confined (row 14), a revoke flushes its
    translations (row 21) and pages are not empty. -/
theorem Roams.env (R : Roams hw s) (hP : Pages decl hw) (hC : ∀ c, decl.outside c = true → hw.confined c = true)
    (hl : st.Lends) (h : OutsideStep decl hw hw.confined hw.faults hw.crashes s st) :
    memorySafeAt s st ∧ confinementAt s st ∧ Roams hw (st.apply s) := by
  cases st with
  | access c v ev a d =>
    obtain ⟨h1, -, h2, -, h3, -, -, -, hw', ⟨-, hx⟩, -⟩ := h
    have old : ¬ StaleAllowed hw s c v := by
      rintro (h4 | ⟨-, ⟨v', h4, h5, h6⟩, h7⟩)
      · rw [(hP c h1).1] at h4; cases h4
      · obtain ⟨-, cell, h8, h9, h10⟩ := R.held c v' h4
        rw [h5] at h8
        exact h7 cell h8 (h10.symm.trans h6) h9
    obtain ⟨h4, h5, -, cell, h6, h7, -, h8, h9⟩ : v ∈ s.held c ∧ (ev.kind = .write → v.write = true) ∧
        (v.loc, v.gen) ∉ s.revoked ∧ ∃ cell, s.cells v.loc = some cell ∧ v.gen = cell.gen ∧ cell.kind ≠ .key ∧
          OnPages hw v.loc cell.size ev.loc ∧ (v.loc ≤ ev.loc → ev.loc < v.loc + cell.size →
            cell.layout (ev.loc - v.loc) = none ∨ cell.layout (ev.loc - v.loc) = some (ev.ty, ev.width)) := by
      rcases h2 (hC c h1) with ⟨g1, g2, g3 | ⟨g3, -⟩⟩ | ⟨-, g3, -⟩
      · exact ⟨g1, g2, g3⟩
      · exact absurd g3 old
      · exact absurd g3 old
    obtain ⟨g2, g3, g4, g5, g6⟩ := R.cell _ _ h6
    obtain ⟨g7, g8⟩ := onPages_inside (hP c h1).2 g2 g3 h8
    have g9 : ev.loc - v.loc < cell.size := Nat.sub_lt_left_of_lt_add g7 g8
    have g10 : cell.layout (ev.loc - v.loc) = some (0, 1) := by rw [g5]; exact if_pos g9
    have g11 : cell.layout (ev.loc - v.loc) = some (ev.ty, ev.width) :=
      (h9 g7 g8).resolve_left fun h => by rw [g10] at h; cases h
    refine ⟨⟨R.held c v h4, Nat.lt_of_lt_of_le g8 g4, cell, h6, g7, g8, fun h => h5 ?_, g11, fun _ => g6, ?_,
      fun _ _ _ h => (by rw [R.single] at h; cases h), by rw [hw']; exact Bytes.ok_whole⟩, trivial, R.still rfl (fun _
          _ h => h) rfl rfl⟩
    · rcases h3 with h3 | h3
      · exact h3
      · rw [h3, hx] at h; exact h.elim nofun nofun
    · have g12 : ev.width = 1 := (Prod.mk.inj (Option.some.inj (g10.symm.trans g11))).2.symm
      rw [g12]
      exact g9
  | alloc c b m lb k p d ly ex shp =>
    obtain ⟨h1, -, -, -, h2, rfl, -, h3, h4, h5, rfl, h6, h7, h8, -⟩ := h
    refine ⟨⟨h4, h5, nofun, h2, h8, rawLayout_ok m, fun b' n h => by rw [R.dur] at h; cases h⟩, trivial,
      ⟨fun b' cell h => ?_, fun c' cap h => ?_, R.single, R.dur⟩⟩
    · replace h : (if b' = b then some _ else s.cells b') = some cell := h
      split at h
      · rename_i hb
        subst hb
        cases h
        exact ⟨h6, h7, h8, rfl, rfl⟩
      · exact R.cell b' cell h
    · have was : cap ∈ s.held c' → Usable ((Step.alloc c b m lb k p d (rawLayout m) false shp).apply s) c' cap := by
        intro h9
        obtain ⟨-, cell, h10, h11, h12⟩ := R.held c' cap h9
        refine ⟨h, cell, Eq.trans (if_neg fun h => ?_) h10, h11, h12⟩
        rw [h5 cell (by rw [← h]; exact h10)] at h11
        cases h11
      have h9 : cap ∈ (if c' = c then _ else s.held c') := h
      split at h9
      · rename_i hc
        rcases List.mem_cons.mp h9 with rfl | h9
        · exact ⟨h, _, if_pos rfl, rfl, rfl⟩
        · exact was (hc ▸ h9)
      · exact was h9
  | share c d v shp =>
    obtain ⟨-, -, h1, -⟩ := h
    refine ⟨h1, h1, R.cell, fun c' cap h => ?_, R.single, R.dur⟩
    have h2 : cap ∈ (if c' = d then s.given c d v else s.held c') := h
    split at h2
    · rename_i hc
      rcases mem_given.mp h2 with rfl | h3
      · exact ⟨h, h1.2⟩
      · exact ⟨h, (R.held d cap h3).2⟩
    · exact ⟨h, (R.held c' cap h2).2⟩
  | recv => exact ⟨trivial, trivial, R.still rfl (fun _ _ h => h) rfl rfl⟩
  | _ => exact hl.elim

end Gabbro.Core.Axiomatic
