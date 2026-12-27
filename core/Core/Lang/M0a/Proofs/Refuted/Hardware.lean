module

public import Core.Lang.M0a.Proofs.NonVacuous.Full

/-
  What the refuting runs share: the hardware they run on, and the form of a refutation of a leg of machine A by a text
  of one context.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt}

/-- The label of the answers to a question, read off the header. Stated for every header: a computation of the label
    from the text would read the whole text. -/
theorem Solo.qlabel (S : Solo ds ss) {q l : Nat}
    (h1 : ds.foldl (fun n d => match d with | .label q' m => if q' = q then m else n | _ => n) 0 = l)
    (h2 : ds.foldl (fun o d => match d with | .channel n' p l => if n' = q then some (p, l) else o | _ => o)
      (none : Option (Ctx × Nat)) = none) : (stage.decl (refText ds ss)).qlabel q = l := by
  show labelOfText _ _ = _
  unfold labelOfText channelOfText
  rw [S.lines]
  exact (congrArg₂ (· ||| ·) h1 (congrArg (fun o => Option.elim o 0 Prod.snd) h2)).trans (Nat.or_zero l)

/-- The handle of the outside party `1` for a cell of one word at `b`, which it was given, reaches the cell. -/
theorem open_reach {h : Hw} {s : State} {t : List Cap} {cell : Ref.Cell} {b : Nat} {ev : Event}
    (h1 : s.held 1 = ⟨b, 0, true⟩ :: t) (h2 : s.revoked = []) (h3 : s.cells b = some cell) (h4 : 0 = cell.gen)
    (h5 : cell.kind ≠ .key) (h6 : cell.size = 1) (h7 : cell.layout 0 = some (0, 1)) (h8 : h.pageWords = 512)
    (h9 : b < 512) (h10 : ev.loc = b) (h11 : ev.ty = 0) (h12 : ev.width = 1) :
    ConfinedReach h s 1 ⟨b, 0, true⟩ ev (ev.kind = .write → true = true) := by
  refine .inl ⟨h1 ▸ .head _, fun _ => rfl, .inl ⟨by rw [h2]; exact nofun, cell, h3, h4, h5, ?_, fun _ _ => .inr ?_⟩⟩
  · unfold OnPages
    rw [h6, h8, h10]
    exact ⟨Nat.div_mul_le_self _ _, h9.trans_le (Nat.le_mul_of_pos_left 512
      (Nat.div_pos (show 512 ≤ b + 1 + 512 - 1 by omega) (Nat.succ_pos _)))⟩
  · rw [h10, h11, h12]
    show cell.layout (b - b) = _
    rw [Nat.sub_self]
    exact h7

/-- Leg `j` of machine A is broken by a run of a refused text on quiet hardware. -/
def BrokenA (j : Nat) : Prop := ∃ p h, RefusedOn stage p h ∧
  ∃ es u, ReachesBy (stage.step p h) (stage.init p) es u ∧ ¬ (stage.AList p h es).getD j True

/-- What makes a text of one context, whose header is `ds` with every row, one the runs below take. -/
def testText (ds : List DeclLine) (ss : List Stmt) : Bool := fullOk (fullHead ds) ss

theorem brokenA {j : Nat} (ds : List DeclLine) (ss : List Stmt) (x : Bool) (ht : testText ds ss = true)
    (h : Solo (fullHead ds) ss → ∃ es u,
      ReachesBy (stage.step (refText (fullHead ds) ss) (refHw (refText (fullHead ds) ss) x))
        (beginAt (fullHead ds)) es u ∧
      ¬ (stage.AList (refText (fullHead ds) ss) (refHw (refText (fullHead ds) ss) x) es).getD j True) : BrokenA j := by
  have F := full_of ht
  obtain ⟨es, u, h5, h6⟩ := h F.solo
  exact ⟨_, _, F.refused x, es, u, by rw [F.solo.init]; exact h5, h6⟩

end Gabbro.Core.Lang.M0a
