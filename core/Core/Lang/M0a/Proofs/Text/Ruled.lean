module

public import Core.Lang.M0a.Forms.Core

/-
  The thin forms whose rules are complete: the contexts and the order of start. A form that is on is one of them
  (`Thin.ruled`), and a proof about these two does not ask which of them is on.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem Thin.ruled {t : Thin} (h : t.on = true) : t = .contexts ∨ t = .order := by
  cases t <;> first | exact .inl rfl | exact .inr rfl | exact absurd h Bool.false_ne_true

theorem Extra.ruled {x : Extra} (h : x.on = true) : (∃ s c d, x = .spawn s c d) ∨ (∃ c, x = .join c) ∨
    (∃ c, x = .preempt c) ∨ (∃ n, x = .mark n) ∨ ∃ n, x = .require n := by
  have ht := Thin.ruled (Bool.and_eq_true_iff.mp h).1
  cases x with
  | spawn s c d => exact .inl ⟨s, c, d, rfl⟩
  | join c => exact .inr (.inl ⟨c, rfl⟩)
  | preempt c => exact .inr (.inr (.inl ⟨c, rfl⟩))
  | mark n => exact .inr (.inr (.inr (.inl ⟨n, rfl⟩)))
  | require n => exact .inr (.inr (.inr (.inr ⟨n, rfl⟩)))
  | _ => rcases ht with h | h <;> cases h

theorem decl_ruled {d : DeclLine} (h : declOn d = true) : ∃ c l, d = .entry c l := by
  unfold declOn at h
  cases hd : declThin d with
  | none => rw [hd] at h; cases h
  | some t =>
    rw [hd] at h
    rcases Thin.ruled h with rfl | rfl
    · cases d <;> first | exact ⟨_, _, rfl⟩ | cases hd
    · cases d <;> cases hd

end Gabbro.Core.Lang.M0a
