module

public import Core.Trusted.Proofs.Bridge.Memory.Access2

/-
  Take-back order in the reading of an admitted run: every take-back takes a public cell, so B's demand
  that a secret cell be erased first never applies.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv optAllB_sound optB_sound
  usableB_sound)

/-- The cell of every take-back read so far is present and public. -/
def TBInv : List Ev → Reader → Book → Prop := fun P rd k =>
  MemInv P rd k ∧ ∀ (i c : Nat) (h : Handle), P[i]? = some (Ev.takeBack c h) →
    ∃ cell, rd.state.cells h.base = some cell ∧ cell.label = 0

theorem event_eq_takeBack {rd : Reader} {r : Step} {c : Nat} {h : Handle} (heq : rd.event r = Ev.takeBack c h) :
    ∃ via, r = .takeBack c via ∧ h = toHandle via := by
  cases r with
  | takeBack c0 via =>
      simp only [Reader.event, Ev.takeBack.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨via, rfl, rfl⟩
  | _ => cases heq

theorem tbInv_kept {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat} :
    Kept d0 m0 d budget TBInv := by
  intro P rd k r hw ⟨hm, ht⟩ hb hg hadm
  refine ⟨memInv_kept P rd k r hw hm hb hg hadm, ?_⟩
  have notAlloc : ∀ b, (∃ cell, rd.state.cells b = some cell) →
      ∀ c size label kind purpose dur, r ≠ .alloc c b size label kind purpose dur := by
    intro b ⟨cell, hcell⟩ c size label kind purpose dur hr
    subst hr
    exact (adm_alloc hadm).1 (hb.cells b (by rw [hcell]; exact Option.some_ne_none _))
  intro i c h hi
  rcases get_append_cases hi with ⟨_, hi'⟩ | ⟨_, heq⟩
  · obtain ⟨cell, hcell, hl⟩ := ht i c h hi'
    obtain ⟨cell', hc', hs⟩ := cells_keep hcell (notAlloc h.base ⟨cell, hcell⟩)
    exact ⟨cell', hc', hs.2.2.2.1.trans hl⟩
  · obtain ⟨via, rfl, rfl⟩ := event_eq_takeBack heq.symm
    have hs := adm_step hadm
    simp only [admittedStep, Bool.and_eq_true] at hs
    obtain ⟨_, cell, hcell, _⟩ := usableB_sound hs.1
    have hl := holds_of_decide (optAllB_sound hs.2 cell hcell)
    obtain ⟨cell', hc', hsame⟩ := cells_keep hcell (notAlloc via.loc ⟨cell, hcell⟩)
    exact ⟨cell', hc', hsame.2.2.2.1.trans hl⟩

/-- Every take-back in the reading of an admitted run takes a public cell, so the take-back order holds. -/
theorem takeBackOrder_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : TakeBackOrder (readB p run) := by
  obtain ⟨_, _, ⟨hc, _⟩, ht⟩ := kept_readB tbInv_kept ⟨memInv_start p, fun i c h hi => by cases hi⟩ h
  intro i c hd hi n size owner label kind purpose hcr hlab
  obtain ⟨c', dur, hn⟩ := hcr
  obtain ⟨cell, hcell, _, _, _, hl, _⟩ := hc.ofEvent n c' hd.base size hd.gen owner label purpose dur kind hn
  obtain ⟨cell', hcell', hl'⟩ := ht i c hd hi
  rw [hcell] at hcell'
  cases hcell'
  rw [hl'] at hl
  subst hl
  exact absurd hlab (Nat.lt_irrefl 0)

end Gabbro.Core.Bridge
