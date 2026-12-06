module

public import Core.Trusted.Proofs.AB.Agree.Once
public import Core.Trusted.Axiomatic.Bounds

/-
  A and B agree on the labels of cells: the label B finds for the handle of a usable cell is the label A
  keeps for the cell, since the reading creates every cell once. So a write of A within the label of its cell
  is one in B, and a handle A passes to an outside party within its clearance is one in B.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The label B finds for a handle of a cell A keeps in its generation is the cell's label. -/
theorem cellLabel_read {dom : Ctx → Domain} {run : Run} {τ : Nat} (hτ : τ ≤ run.length) {via : Cap} {cell : Cell}
    (hcell : ((State.empty dom dR).after (run.take τ)).cells via.loc = some cell) (hgen : via.gen = cell.gen) :
    ∀ lb, (readX dom dR run).CellLabel (toHandle via) lb → lb = cell.label := by
  obtain ⟨n, c', o, k, p, du, _, hev⟩ := cells_created dom run τ hτ via.loc cell hcell
  have hn : (readX dom dR run).event n = some (.alloc c' via.loc cell.size cell.gen o cell.label k p du cell.layout) := hev
  intro lb hlb
  rcases hlb with ⟨a, size, owner, kind, purpose, c₁, d₁, y₁, ha⟩ | ⟨hnone, _⟩
  · have ha' : (readX dom dR run).event a =
        some (.alloc c₁ via.loc size cell.gen owner lb kind purpose d₁ y₁) := by
      rw [← hgen]
      exact ha
    by_cases hna : a = n
    · subst hna
      rw [hn] at ha'
      cases ha'
      rfl
    · exact (reading_freshGen _ run dom a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hna ha' hn).elim
  · exact (hnone n cell.size o cell.label k p ⟨c', du, cell.layout, by rw [show (toHandle via).gen = cell.gen from hgen]; exact hn⟩).elim

/-- No write of the reading of a memory-safe run without downward flow stores data above the label of its
    cell. -/
theorem agree_storesWithinLabel {dom : Ctx → Domain} {run : Run} (hms : MemorySafe (State.empty dom dR) run)
    (hnd : Gabbro.Core.Ref.NoDownFlow (State.empty dom dR) run) : StoresWithinLabel (readX dom dR run) := by
  intro i hd e a d he hw lb hlb
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have hs := allSteps_at hms hk
  have hn := allSteps_at hnd hk
  generalize run[i] = r at hstep hs hn
  cases r with
  | access c via ev a' d' =>
    cases hstep
    obtain ⟨⟨_, cell, hcell, _, hgen⟩, _⟩ := hs
    have hf := hn hw
    rw [hcell] at hf
    rw [cellLabel_read (Nat.le_of_lt hk) hcell hgen lb hlb]
    exact hf
  | _ => cases hstep

/-- A cell A records under a handle of its generation is a key when B creates it as a key. -/
theorem key_read {dom : Ctx → Domain} {run : Run} {τ : Nat} (hτ : τ ≤ run.length) {via : Cap} {cell : Cell}
    (hcell : ((State.empty dom dR).after (run.take τ)).cells via.loc = some cell) (hgen : via.gen = cell.gen)
    {a size owner l purpose : Nat} (hcr : (readX dom dR run).Created a via.loc size via.gen owner l .key purpose) :
    cell.kind = .key := by
  obtain ⟨n, c', du, _, hev⟩ := cells_created_kind dom run τ hτ via.loc cell hcell
  have hn : (readX dom dR run).event n = some (.alloc c' via.loc cell.size via.gen cell.owner cell.label
      (toCellKind cell.kind cell.exec) cell.purpose du cell.layout) := by
    rw [hgen]
    exact hev
  obtain ⟨c₁, d₁, y₁, ha⟩ := hcr
  by_cases hna : a = n
  · subst hna
    rw [hn] at ha
    have hk := (Ev.alloc.inj (Option.some.inj ha)).2.2.2.2.2.2.1
    exact ((toCellKind_eq_iff cell.kind .key cell.exec false).mp hk).1
  · exact (reading_freshGen _ run dom a n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hna ha hn).elim

/-- No cell of the reading of a confined run that keeps outside clearance reaches an outside party above its
    clearance through a grant or a share. -/
theorem agree_outsideCleared {decl : Decl} {dom : Ctx → Domain} {run : Run}
    (hcf : Confinement (State.empty dom dR) run) (hoc : Gabbro.Core.Ref.OutsideCleared decl (State.empty dom dR) run) :
    Gabbro.Core.Axiomatic.OutsideCleared (readX dom dR run) decl.outside decl.clearance := by
  intro i c d h hev hout
  have hev' : ∃ e, (readX dom dR run).event i = some e ∧
      ((∃ a, e = .grant c d h a) ∨ e = .share c d h) := by
    rcases hev with ⟨a, ha⟩ | ha
    · exact ⟨_, ha, Or.inl ⟨a, rfl⟩⟩
    · exact ⟨_, ha, Or.inr rfl⟩
  obtain ⟨e, he, hform⟩ := hev'
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have hc := allSteps_at hcf hk
  have ho := allSteps_at hoc hk
  generalize run[i] = r at hstep hc ho
  subst hstep
  cases r with
  | grant c' d' cap a' =>
    rcases hform with ⟨a, ha⟩ | ha
    · cases ha
      obtain ⟨_, cell, hcell, _, hgen⟩ := hc
      obtain ⟨hf, hkey⟩ := ho hout
      refine ⟨fun lb hlb => ?_, fun a size owner l purpose hcr => hkey cell hcell (key_read (Nat.le_of_lt hk) hcell hgen hcr)⟩
      rw [hcell] at hf
      rw [cellLabel_read (Nat.le_of_lt hk) hcell hgen lb hlb]
      exact hf
    · cases ha
  | share c' d' cap =>
    rcases hform with ⟨a, ha⟩ | ha
    · cases ha
    · cases ha
      obtain ⟨_, cell, hcell, _, hgen⟩ := hc
      obtain ⟨hf, hkey⟩ := ho hout
      refine ⟨fun lb hlb => ?_, fun a size owner l purpose hcr => hkey cell hcell (key_read (Nat.le_of_lt hk) hcell hgen hcr)⟩
      rw [hcell] at hf
      rw [cellLabel_read (Nat.le_of_lt hk) hcell hgen lb hlb]
      exact hf
  | _ => rcases hform with ⟨a, ha⟩ | ha <;> cases ha

end Gabbro.Core.AB
