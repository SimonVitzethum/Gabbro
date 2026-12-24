module

public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Proofs.AB.Inv.Snoc
public import Core.Trusted.Proofs.Memory.Found

/-
  What an instruction of B without an event does is determined by the execution and by the control it runs from. It
  shows
  nothing because nothing of it is a choice but when it runs, which `Execution.free` records. An update writes one
  value.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {hw : Hw} {c : Ctx} {i : Nat}

/-- Two controls agree on everything but labels and what is owed: address, numbers, handles and messages. -/
def TCtl.SameData (t u : TCtl) : Prop := t.pc = u.pc ∧ t.reg = u.reg ∧ t.cap = u.cap ∧ t.msg = u.msg

theorem TCtl.SameData.symm {t u : TCtl} (h : t.SameData u) : u.SameData t :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem TCtl.SameData.view {t u : TCtl} (h : t.SameData u) (ins : Instr) : t.view x i ins = u.view x i ins := by
  obtain ⟨pc, reg, cap, msg, _, _, _, _, _, _⟩ := t
  obtain ⟨pc', reg', cap', msg', _, _, _, _, _, _⟩ := u
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases h1; cases h2; cases h3; cases h4
  cases ins <;> exact rfl

theorem TCtl.SameData.touch {t u t' u' : TCtl} (h : t.SameData u) (h' : t'.SameData u') (ins : Instr) :
    t.touchOf x i t' ins = u.touchOf x i u' ins := by
  obtain ⟨pc, reg, cap, msg, _, _, _, _, _, _⟩ := t
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := u
  obtain ⟨pc', reg', cap', msg', _, _, _, _, _, _⟩ := t'
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := u'
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  cases h1; cases h2; cases h3; cases h4
  cases h1'; cases h2'; cases h3'; cases h4'
  cases ins <;> exact rfl

theorem TCtl.SameData.put {t u : TCtl} (h : t.SameData u) (r : Reg) (v a b : Nat) :
    (t.put r v a).next.SameData (u.put r v b).next := by
  obtain ⟨pc, reg, cap, msg, _, _, _, _, _, _⟩ := t
  obtain ⟨pc', reg', cap', msg', _, _, _, _, _, _⟩ := u
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases h1; cases h2; cases h3; cases h4
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem TCtl.SameData.found {t u : TCtl} (h : t.SameData u) {op : RmwOp Reg} {r : Reg} {v a b : Nat} {made : Bool} :
    (t.found op r v a made).next.SameData (u.found op r v b made).next :=
  have h1 := TCtl.found_rel (R := TCtl.SameData) (op := op) (r := r) (v := v) (a := a) (b := b) (made := made)
    (fun _ _ r v a b h => ⟨h.1, (h.put r v a b).2⟩) h
  ⟨congrArg (· + 1) h1.1, h1.2⟩

theorem TCtl.SameData.fits {t u : TCtl} (h : t.SameData u) {code : Code} {fw : List (Nat × Nat)} {ch : TChoice}
    (hf : ch.FitsB x code hw c i fw t) : ch.FitsB x code hw c i fw u := by
  obtain ⟨pc, reg, cap, msg, _, _, _, _, _, _⟩ := t
  obtain ⟨pc', reg', cap', msg', _, _, _, _, _, _⟩ := u
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases h1; cases h2; cases h3; cases h4
  cases ch <;> exact hf

/-- The device write a coalescing drain lands is one: the newest at its word. -/
theorem newestDevWriteAt.unique {event : Nat → Option Ev} {l u w₁ w₂ : Nat} {h₁ h₂ : Handle} {e₁ e₂ : Event}
    (h : newestDevWriteAt event l w₁ u h₁ e₁) (k : newestDevWriteAt event l w₂ u h₂ e₂) : w₁ = w₂ := by
  have key : ∀ {w₁ w₂ : Nat} {h₁ h₂ : Handle} {e₁ e₂ : Event}, newestDevWriteAt event l w₁ u h₁ e₁ →
      newestDevWriteAt event l w₂ u h₂ e₂ → ¬ w₁ < w₂ := by
    intro w₁ w₂ h₁ h₂ e₁ e₂ h k hlt
    obtain ⟨-, -, -, -, hn, -, -, -, -⟩ := h
    obtain ⟨he, hw, hl, hu, -, hd, hc, hr, ha⟩ := k
    rcases hn w₂ h₂ e₂ hlt hu he hw with h1 | ⟨k, hk, hku, h1 | h1 | ⟨d, h1⟩ | ⟨v, h1, h2⟩⟩
    · exact h1 hl
    · exact hd k hk hku h1
    · exact hc k hk hku h1
    · exact hr k hk hku d h1
    · have := AB.identAlive_antitone (Nat.lt_succ_of_lt hk) hku ha
      rw [h2] at this
      cases this
  rcases Nat.lt_trichotomy w₁ w₂ with h1 | h1 | h1
  · exact (key h k h1).elim
  · exact h1
  · exact (key k h h1).elim

/-- An update sets a word to one value. -/
theorem Execution.UpdateValue.unique {u l v v' : Nat} (h : x.UpdateValue u l v) (h' : x.UpdateValue u l v') :
    v = v' := by
  rcases h with ⟨_, _, _, _, h, a⟩ | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, h⟩, a⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -, -, a⟩ | ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩, a⟩ | ⟨_, h⟩ |
      ⟨_, _, _, _, h, a, n⟩ | ⟨_, _, _, _, h, a, -⟩ | ⟨_, _, h, a⟩ <;>
    rcases h' with ⟨_, _, _, _, h', a'⟩ | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h'⟩ | ⟨_, _, h'⟩, a'⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h', -, -, a'⟩ | ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, h', -⟩, a'⟩ | ⟨_, h'⟩ |
      ⟨_, _, _, _, h', a', n'⟩ | ⟨_, _, _, _, h', a', -⟩ | ⟨_, _, h', a'⟩ <;>
    cases Eq.trans (Eq.symm h) h' <;> first
      | rfl
      | (cases n.unique n'; cases n.1.symm.trans n'.1; exact a.symm.trans a')
      | exact a.symm.trans a'
      | exact a.trans a'.symm

theorem ReadValue.unique {l v v' : Nat} {rf : Option Nat} (h : ReadValue x l rf v) (h' : ReadValue x l rf v') :
    v = v' := by
  cases rf with
  | none => exact Eq.trans h (Eq.symm h')
  | some w => exact Execution.UpdateValue.unique h h'

theorem ReadsAt.unique {l v v' : Nat} {rf : Option Nat} (h : ReadsAt x i l rf v) (h' : ReadsAt x i l rf v') :
    v = v' := by
  cases rf with
  | none => exact h.1.trans h'.1.symm
  | some w => exact h.2.1.unique h'.2.1

/-- An instruction without an event does the same from two controls that differ in labels only. -/
theorem Silent.sameData (hirr : ∀ j, ¬ Hb x j j) {f : Nat → Nat → Nat} {n : Nat} {t u t' u' : TCtl} {ins : Instr}
    (hs : t.SameData u) (h₁ : Silent x f c n t ins t') (h₂ : Silent x f c n u ins u') : t'.SameData u' := by
  obtain ⟨pc, reg, cap, msg, _, _, _, _, _, _⟩ := t
  obtain ⟨pc', reg', cap', msg', _, _, _, _, _, _⟩ := u
  obtain ⟨h1, h2, h3, h4⟩ := hs
  cases h1; cases h2; cases h3; cases h4
  cases h₁ with
  | take m q j ms hj hq hb hc hl ho _ =>
    cases h₂ with
    | takeNone _ _ hn _ => exact (hn.elim ho fun hn => hc (hn j ms hj hq hb)).elim
    | take _ _ j' ms' hj' hq' hb' hc' hl' _ _ =>
      have hjj : j = j' := by
        rcases hl j' ms' hj' hq' hb' hc' with h | h
        · exact h.symm
        · rcases hl' j ms hj hq hb hc with h' | h'
          · exact h'
          · exact (hirr _ (Hb.trans h h')).elim
      subst hjj
      cases hj.symm.trans hj'
      exact ⟨rfl, rfl, rfl, rfl⟩
  | takeNone m q hn _ =>
    cases h₂ with
    | takeNone => exact ⟨rfl, rfl, rfl, rfl⟩
    | take _ _ j ms hj hq hb hc hl ho _ => exact (hn.elim ho fun hn => hc (hn j ms hj hq hb)).elim
  | _ =>
    cases h₂ <;> first
      | exact ⟨rfl, rfl, rfl, rfl⟩
      | exact absurd ‹reg _ = 0› ‹reg _ ≠ 0›

/-- An instruction without an event does one thing. -/
theorem Silent.determined (hirr : ∀ j, ¬ Hb x j j) {f : Nat → Nat → Nat} {n : Nat} {t t₁ t₂ : TCtl} {ins : Instr}
    (h₁ : Silent x f c n t ins t₁) (h₂ : Silent x f c n t ins t₂) : t₁ = t₂ := by
  cases h₁ with
  | take m q j ms hj hq hb hc hl ho _ =>
    cases h₂ with
    | takeNone _ _ hn _ => exact (hn.elim ho fun hn => hc (hn j ms hj hq hb)).elim
    | take _ _ j' ms' hj' hq' hb' hc' hl' _ _ =>
      have hjj : j = j' := by
        rcases hl j' ms' hj' hq' hb' hc' with h | h
        · exact h.symm
        · rcases hl' j ms hj hq hb hc with h' | h'
          · exact h'
          · exact (hirr _ (Hb.trans h h')).elim
      subst hjj
      cases hj.symm.trans hj'
      rfl
  | takeNone m q hn _ =>
    cases h₂ with
    | takeNone => rfl
    | take _ _ j ms hj hq hb hc hl ho _ => exact (hn.elim ho fun hn => hc (hn j ms hj hq hb)).elim
  | _ =>
    cases h₂ <;> first
      | rfl
      | exact absurd ‹t.reg _ = 0› ‹t.reg _ ≠ 0›

end Gabbro.Core.Axiomatic
