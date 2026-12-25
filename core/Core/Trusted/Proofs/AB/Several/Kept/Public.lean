module

public import Core.Trusted.Proofs.AB.Several.Kept.Leaks
public import Core.Trusted.Proofs.AB.Several.Kept.Within

/-
  An execution with several contexts carries no label: no event makes the shape of the memory depend on a secret
  (`Watch.flat`), and every cell a context uses has the label zero (`Watch.cellLabel`), as has every word of it
  (`Watch.wordLabel`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {t0 : Ctx → TCtl}
  {img ua : Nat → Nat}

variable (W : Watch code decl hw dom t0 img ua x)
include W

/-- No event adds a label to the shape of the memory. -/
theorem Watch.shapeless {i : Nat} {e : Ev} (he : x.event i = some e) : e.shapeContrib = 0 := by
  cases hh : e.ofHw with
  | true => cases e <;> first | rfl | cases hh
  | false =>
    cases hi : e.idle with
    | true => cases e <;> first | rfl | cases hi
    | false =>
      obtain ⟨_, _, _, _, _, _, st, -, h1, -, -, h2, -⟩ := W.step he hh hi
      cases h1 <;> exact h2.1

/-- The shape of the memory carries no label. -/
theorem Watch.flat (n : Nat) : x.shapeAt n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Execution.shapeAt]
    cases he : x.event n with
    | none => exact ih
    | some e =>
      have h := W.shapeless he
      cases e <;> first | exact ih | exact (congrArg₂ joinLabel ih h).trans rfl

/-- A cell a context uses or passes on has the label zero. -/
theorem Watch.cellLabel {i : Nat} {e : Ev} {c : Ctx} {h : Handle} (he : x.event i = some e) (hn : e.Needs c h)
    {lb : Nat} (hl : x.CellLabel i h lb) : lb = 0 := by
  have S := W.several
  rcases hl with ⟨a, m, o, k, pu, st, -, h1, -⟩ | ⟨h1, -⟩
  · obtain ⟨_, _, _, _, h2⟩ := W.created h1
    exact (W.low h2).2.1 _ _ _ _ _ _ _ _ _ _ _ rfl
  · obtain ⟨a, _, m, o, l, k, pu, d, ly, shp, h2, h3, h4, h5⟩ := W.live he hn
    have h6 := S.wf.hbForward _ _ h3
    have h7 := W.lasting h2 i h6 (Nat.le_of_lt (S.wf.lt_size he))
      (fun q g1 g2 g3 => h4 ⟨q, .inl g3, S.wf.crashIn q a (.inl g3) g1, S.wf.crashOut q i (.inl g3) ⟨_, he⟩ g2⟩)
      fun f _ g2 g3 => (h5 f g3).elim (fun g => Nat.lt_irrefl _ (g ▸ g2)) fun g =>
        Nat.lt_asymm g2 (S.wf.hbForward _ _ g)
    exact (h1 a m _ _ _ _ _ ⟨h6, .inl ⟨_, _, _, _, h2⟩, h7, fun h => by cases h⟩).elim

/-- No word carries a label of its own. -/
theorem Watch.wordLabel (i l lb : Nat) : x.wordLabel i l lb = lb :=
  if_neg fun ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩, _⟩ => (W.several.plain _ _ h).elim

end Gabbro.Core.Axiomatic
