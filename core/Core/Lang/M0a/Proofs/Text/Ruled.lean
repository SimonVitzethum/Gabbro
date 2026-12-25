module

public import Core.Lang.M0a.Forms.Core

/-
  The thin forms whose rules are complete: the contexts, the order of start and the locks. A form that is on is one of
  them (`Thin.ruled`), and a proof about these does not ask which of them is on.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem Thin.ruled {t : Thin} (h : t.on = true) : t = .contexts ∨ t = .order ∨ t = .locks := by
  cases t <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | exact absurd h Bool.false_ne_true

theorem Extra.ruled {x : Extra} (h : x.on = true) : (∃ s c d, x = .spawn s c d) ∨ (∃ c, x = .join c) ∨
    (∃ c, x = .preempt c) ∨ (∃ n, x = .mark n) ∨ (∃ n, x = .require n) ∨ (∃ l n, x = .lock l n) ∨
    (∃ l, x = .unlock l) ∨ (∃ a c, x = .share a c) ∨ (∃ a i, x = .pick a i) ∨
    (∃ a c, x = .grant a c) ∨ ∃ a s w p, x = .allocL a s w 0 0 p := by
  have ht := Thin.ruled (Bool.and_eq_true_iff.mp h).1
  cases x with
  | spawn s c d => exact .inl ⟨s, c, d, rfl⟩
  | join c => exact .inr (.inl ⟨c, rfl⟩)
  | preempt c => exact .inr (.inr (.inl ⟨c, rfl⟩))
  | mark n => exact .inr (.inr (.inr (.inl ⟨n, rfl⟩)))
  | require n => exact .inr (.inr (.inr (.inr (.inl ⟨n, rfl⟩))))
  | lock l n => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨l, n, rfl⟩)))))
  | unlock l => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨l, rfl⟩))))))
  | share a c => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, c, rfl⟩)))))))
  | pick a i => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, i, rfl⟩))))))))
  | grant a c => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, c, rfl⟩)))))))))
  | allocL a s w l k p =>
    cases l <;> cases k <;>
      first
      | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a, s, w, p, rfl⟩)))))))))
      | (rcases ht with h | h | h <;> cases h)
  | _ => rcases ht with h | h | h <;> cases h

theorem decl_ruled {d : DeclLine} (h : declOn d = true) : ∃ c l n, d = .entry c l n := by
  unfold declOn at h
  cases hd : declThin d with
  | none => rw [hd] at h; cases h
  | some t =>
    rw [hd] at h
    obtain ⟨h, hn⟩ := Bool.and_eq_true_iff.mp h
    rcases Thin.ruled h with rfl | rfl | rfl
    · cases d <;> first | exact ⟨_, _, _, rfl⟩ | cases hd
    · cases d <;> cases hd
    · cases hn

end Gabbro.Core.Lang.M0a
