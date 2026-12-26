module

public import Core.Lang.M0a.Proofs.Image.Forward.Script.Line
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Script
public import Core.Lang.M0a.Proofs.Crew.Shelf

/-
  What lies in the places of the locks after an instruction line, for the script (`line_left`): a lock given back
  without a place leaves nothing.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {M : Nat} {d : Ctx}
  {R V : Regs} {a : Atom} {k : KCode} {K : List KCode} {u v : CSys} {ev : List Exchange} {L : Nat → Option Nat}
  {f : Nat → Option Ctx}

theorem line_left (hc : Calm decl hw) (h : Line code decl hw ρ t W (bare R (.atom a k) K) u d .many M)
    (hl : Lawful decl .many d M R a) (ha : Acts code hw u (a.instr ρ) ev v d) (hd : a.Does R ev V)
    (hs : (⟨f, L⟩ : Shelf).Shows u.ref) :
    (∀ l w, ev = [.lock l w] → u.ref.locks l = none ∧ ∀ v ∈ w, L l = some v) ∧
      ∃ g, (⟨g, leaves L ev⟩ : Shelf).Shows v.ref := by
  obtain ⟨_, hlies, S, N, hcar, _, hsame, hf⟩ := h
  have key := fun {σ : Shelf} (hσ : σ.Shows u.ref) => line_shows hc hlies.atom.2.1 hcar
    (fun h => hl.1.1 (same_breaks h hsame hf.1.1)) ha hσ
  refine ⟨fun l w he => ?_, ?_⟩
  · have h1 := (key hs).1
    rw [he] at h1
    exact ⟨Option.map_eq_none_iff.mp ((hs.holder l).symm.trans h1.1.1), h1.1.2⟩
  · by_cases hu : ∃ l, ev = [.unlock l none]
    · obtain ⟨l, rfl⟩ := hu
      cases hd with
      | more hd =>
        cases hd with
        | unlock h1 h2 =>
          have hk : S.key l = false := (congrFun hsame.key l).trans h2
          have h3 : ∀ b x, ¬ LockPlace u.ref l b x := by
            rcases (hcar.locks rfl).finds hcar.world (l := l) (by rw [hsame.key]; exact hl.2.2) with
              ⟨g1, _⟩ | ⟨_, _, g3⟩
            · rw [hk] at g1; cases g1
            · exact g3
          have h4 : (⟨f, upd L l none⟩ : Shelf).Shows u.ref := ⟨hs.holder, fun m b x hp hc =>
            (if_neg fun he : m = l => h3 b x (he ▸ hp)).trans (hs.left m b x hp hc)⟩
          have h5 := (key h4).2
          have h6 : (⟨f, upd L l none⟩ : Shelf).after ([Exchange.unlock l none].map (d, ·)) =
              ⟨upd f l none, upd L l none⟩ := by
            show Shelf.mk _ (upd (upd L l none) l (upd L l none l)) = _
            rw [upd, if_pos rfl]
            congr 1
            funext m
            rw [upd]
            split
            · rename_i hm; rw [upd, if_pos hm]
            · rfl
          exact ⟨_, h6 ▸ h5⟩
    · have h1 := (key hs).2
      cases hd with
      | more hd =>
        cases hd with
        | @unlock l w _ _ =>
          cases w with
          | none => exact absurd ⟨l, rfl⟩ hu
          | some y => exact ⟨_, h1⟩
        | _ => exact ⟨_, h1⟩
      | _ => exact ⟨_, h1⟩

/-- `stop` leaves the places of the locks as they were. -/
theorem line_stop (hc : Calm decl hw) (h : Line code decl hw ρ t W (bare R (.atom .stop k) K) u d .many M)
    (hl : Lawful decl .many d M R .stop) (ha : Acts code hw u .stop ev v d) (he : ev = [])
    (hs : (⟨f, L⟩ : Shelf).Shows u.ref) : ∃ g, (⟨g, L⟩ : Shelf).Shows v.ref := by
  obtain ⟨_, hlies, S, N, hcar, _, hsame, hf⟩ := h
  have h1 := (line_shows (a := .stop) hc hlies.atom.2.1 hcar
    (fun h => hl.1.1 (same_breaks h hsame hf.1.1)) ha hs).2
  rw [he] at h1
  exact ⟨_, h1⟩

end Gabbro.Core.Lang.M0a.OnS.Script
