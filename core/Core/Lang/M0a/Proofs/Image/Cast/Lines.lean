module

public import Core.Lang.M0a.Proofs.Image.Cast.Parts

/-
  A line that is followed apart: where the thread before it stands in the books (`Cast.Tends.meets`), and that its lines
  go on behind its instructions (`more_rel`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Case Sites Sight InWord)

variable {Z : Cast} {os : S.Os} {c n : Nat} {d : Due} {p : Pt} {σ : Sight} {R V : Regs} {B : Nat → Nat}
  {L : List (Nat × Nat)} {k : KCode} {K : List KCode} {I : Img} {P : Plan I} {M : Nat}

/-- The place of the books at which a context is. -/
def Pt.place (p : Pt) (σ : Sight) : S.Ledger.Place :=
  ⟨p.rip, p.reg, (· = σ.t.flags), σ.own, σ.val, σ.stand, σ.clean, σ.alone, σ.deal⟩

theorem Cast.Tends.meets (h : Z.Tends os c L p σ) : S.Ledger.Meets σ (p.place σ) :=
  ⟨h.rip, h.buf, h.reg, rfl, fun _ => Iff.rfl, fun _ _ => rfl, rfl, id, id, rfl⟩

/-- The instructions of a line of the thin forms, and the lines behind it. -/
theorem more_rel {ev : List Exchange} {y : Extra} {on : y.on = true} {q : Pt}
    (h : Rel P M ⟨R, B, L, .atom (.more y on) k, K, false⟩ d p) (hd : (Atom.more y on).Does R ev V)
    (hc : ((Atom.more y on).image I.size I.ends p.rip).length = n) (hq : q.rip = p.rip + n) (hH : Holds P V B L q) :
    Rel P M ⟨V, B, L, k, K, false⟩ .no q := by
  obtain ⟨_, _, hf, ⟨o, hF, _⟩, _⟩ := h
  dsimp only at hf hF
  obtain ⟨o', ⟨_, rfl, _⟩, ht⟩ := hF.here.typed
  have hs := (stand_app.mp hF.here.stand).2
  rw [hc] at hs
  refine ⟨rfl, rfl, hf.past fun _ h => ⟨fun hl => h.at_ (.atom hd hl), fun hl => h.fin (.atom hd hl)⟩,
    ⟨.no, ?_, trivial⟩, hH⟩
  dsimp only
  rw [hq]
  refine Follow.past (m := .atom (.more y on) k) ⟨hs, ht⟩ ?_ (fun h => h.resolve_left nofun) hF
  show p.rip + n + _ = p.rip + ((Atom.more y on).image I.size I.ends p.rip ++ _).length
  rw [List.length_append, hc, Nat.add_assoc]

end Gabbro.Core.Lang.M0a.OnS
