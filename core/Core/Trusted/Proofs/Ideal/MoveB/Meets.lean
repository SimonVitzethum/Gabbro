module

public import Core.Trusted.Proofs.Ideal.MoveB.Neighbours

/-
  The words an event reads, writes or takes the label of (`Ev.Meets`): two events that meet no common word leave alone
  what the other reads (`passing_of`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event reads or writes the word at `a`, creates or erases a cell over it, or reads or changes the record of the
    cell at `a`. -/
def Ev.Meets (x : Execution) : Ev → Nat → Prop
  | .access h e _ _, a => e.loc = a ∨ h.base = a
  | .ctEq _ p q _ _ _ _, a => p.base = a ∨ q.base = a
  | .crypto _ _ (some (l, _)) _ _ _ _, a => l = a
  | .erase _ h, a => x.Covers h a
  | .alloc _ b s .., a | .allocFresh _ b s .., a => b = a ∨ b ≤ a ∧ a < b + s
  | .free _ h _ _, a | .quarantine _ h _, a | .revoke _ h _, a => h.base = a
  | .drainDev l, a | .undWrite l _, a | .fault l _, a => l = a
  | .drainDevTo _ e _, a => e.loc = a
  | .resetDev _, _ => True
  | _, _ => False

variable {x y : Execution}

theorem Ev.meets_recite {g : Nat → Nat} {e : Ev} {a : Nat} (hc : ∀ h l, y.Covers h l → x.Covers h l)
    (h : (e.recite g).Meets y a) : e.Meets x a := by
  cases e with
  | erase c h' => exact hc _ _ h
  | crypto c k n p b d nf => cases n <;> exact h
  | _ => exact h

theorem Ev.words_meets {e : Ev} {l : Nat} (h : e.words l) : e.Meets x l := by
  cases e with
  | access hd e a d => exact Or.inl (show l = e.loc from h).symm
  | ctEq c p q d fa fb told => exact (show l = p.base ∨ l = q.base from h).imp Eq.symm Eq.symm
  | crypto c k n p b d nf =>
      cases n with
      | none => cases h
      | some n => exact (show l = n.1 from h).symm
  | _ => cases h

theorem Ev.labels_meets {e : Ev} {h : Handle} (hl : e.labels h) : e.Meets x h.base := by
  cases e with
  | access hd e a d => exact Or.inr (congrArg Handle.base (show h = hd from hl).symm)
  | ctEq c p q d fa fb told =>
      exact (show h = p ∨ h = q from hl).imp (fun h => congrArg _ h.symm) fun h => congrArg _ h.symm
  | _ => cases hl

/-- An event that updates a word meets it. -/
theorem Execution.Updates.meets {k l : Nat} (h : x.Updates k l) : ∃ e, x.event k = some e ∧ e.Meets x l := by
  rcases h with (⟨h, e, a, d, h1, -, h2⟩ | ⟨l', w, h, e, h1, h2, -⟩ | ⟨h, e, v, w, h1, h2, -⟩ | ⟨l', v, h1, h2⟩) |
    (⟨d, b, s, g, ow, lb, k, p, du, ly, sh, h1, h2, h3, -⟩ | ⟨d, h, h1, h2⟩) |
    ⟨d, b, s, g, ow, lb, k, p, du, ly, sh, n, h1, h2, h3, -⟩ | ⟨d, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨v, h1⟩
  · exact ⟨_, h1, Or.inl h2⟩
  · exact ⟨_, h1, h2⟩
  · exact ⟨_, h1, h2⟩
  · exact ⟨_, h1, h2⟩
  · exact ⟨_, h1, Or.inr ⟨h2, h3⟩⟩
  · exact ⟨_, h1, h2⟩
  · exact ⟨_, h1, Or.inr ⟨h2, h3⟩⟩
  · exact ⟨_, h1, True.intro⟩
  · exact ⟨_, h1, rfl⟩

/-- An event that does not meet a word leaves it alone. -/
theorem leaves_of {k l : Nat} {e : Ev} (he : x.event k = some e) (h : ¬ e.Meets x l) (hf : ¬ Fell x k) :
    Leaves x k l where
  noUpdate h1 := by
    obtain ⟨e', h2, h3⟩ := h1.meets
    cases he.symm.trans h2
    exact h h3
  noCell _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 := by cases he.symm.trans h1; exact h (Or.inr h2)
  noDrain h1 := by cases he.symm.trans h1; exact h rfl
  up := hf

/-- An event that does not meet the base of a cell leaves its record alone. -/
theorem spares_of {k : Nat} {h : Handle} {e : Ev} (he : x.event k = some e) (hm : ¬ e.Meets x h.base)
    (hf : ¬ Fell x k) : Spares x k h where
  record C := by
    rw [he]
    cases e with
    | alloc c b s g o l kd p d ly sh => exact if_neg fun h1 => hm (Or.inl h1.symm)
    | allocFresh c b s g o l kd p d ly sh n => exact if_neg fun h1 => hm (Or.inl h1.symm)
    | free c h' d sh => exact if_neg fun h1 => hm (show h'.base = h.base from h1.symm)
    | quarantine c h' sh => exact if_neg fun h1 => hm (show h'.base = h.base from h1.symm)
    | revoke c h' sh => exact if_neg fun h1 => hm (show h'.base = h.base from h1.symm)
    | crash => exact (hf (Or.inl he)).elim
    | crashWarm => exact (hf (Or.inr he)).elim
    | _ => rfl
  noCell s ow l kd p h1 := by
    rcases h1 with ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, _, h1⟩ <;> (cases he.symm.trans h1; exact hm (Or.inl rfl))

/-- Two events that meet no common word leave alone what the other reads. -/
theorem passing_of {m o : Nat} {q e : Ev} (hq : x.event m = some q) (he : x.event o = some e)
    (h : ∀ a, q.Meets x a → ¬ e.Meets x a) (hf : ¬ Fell x o) : Passing x m o where
  word q' l h1 h2 := by cases hq.symm.trans h1; exact leaves_of he (h l (Ev.words_meets h2)) hf
  cell q' b h1 h2 := by cases hq.symm.trans h1; exact spares_of he (h _ (Ev.labels_meets h2)) hf
  back e' l h1 h2 h3 := by
    cases he.symm.trans h1
    obtain ⟨q', h4, h5⟩ := h3.meets
    cases hq.symm.trans h4
    exact h l h5 (Ev.words_meets h2)
  both l h1 h2 := by
    obtain ⟨q', h3, h4⟩ := h1.meets
    obtain ⟨e', h5, h6⟩ := h2.meets
    cases hq.symm.trans h3
    cases he.symm.trans h5
    exact h l h4 h6

/-- The words of a quiet event that names positions are the words updated there. -/
theorem updates_of_real (hr : ReadsFromReal x) {j w : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (h1 : x.event j = some (.access h e a d)) (h2 : e.rf = some w) : ∃ e', x.event w = some e' ∧ e'.Meets x e.loc := by
  rcases hr _ _ _ _ _ _ h1 h2 with ⟨_, _, _, _, h3, -, h4, -⟩ | ⟨h3, -⟩ | ⟨_, h3, -⟩ | ⟨_, _, _, _, h3, h4, -⟩ |
    ⟨_, _, _, _, h3, h4, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h3, h4, h5, -⟩ | ⟨h3, -⟩
  · exact ⟨_, h3, Or.inl h4⟩
  · exact Execution.Updates.meets (Or.inr (Or.inl h3))
  · exact Execution.Updates.meets (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, h3⟩))))
  · exact ⟨_, h3, h4⟩
  · exact ⟨_, h3, h4⟩
  · exact ⟨_, h3, Or.inr ⟨h4, h5⟩⟩
  · exact Execution.Updates.meets (Or.inr (Or.inr (Or.inr (Or.inl h3))))

end Gabbro.Core.Axiomatic
