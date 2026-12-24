module

public import Core.Trusted.Code
public import Core.Trusted.Axiomatic.Thread.Ctrl

/-
  The control after a read-modify-write (`Ctl.found`, `TCtl.found`) is one or two numbers put into registers: what every
  such number keeps, it keeps. And what the event of an exchange tells of a weak one the hardware let fail.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {l m : Ctl} {op : RmwOp Reg} {r : Reg} {v lb a b : Nat} {made : Bool}

theorem Ctl.found_of {P : Ctl → Prop} (hs : ∀ l r v b, P l → P (l.set r v b)) (h : P l) :
    P (l.found op r v lb made) := by
  cases op with
  | cas e w => exact hs _ _ _ _ (hs _ _ _ _ h)
  | _ => exact hs _ _ _ _ h

theorem Ctl.found_rel {R : Ctl → Ctl → Prop} (hs : ∀ l m r v a b, R l m → R (l.set r v a) (m.set r v b)) (h : R l m) :
    R (l.found op r v a made) (m.found op r v b made) := by
  cases op with
  | cas e w => exact hs _ _ _ _ _ _ (hs _ _ _ _ _ _ h)
  | _ => exact hs _ _ _ _ _ _ h

theorem Ctl.found_pc : (l.found op r v lb made).pc = l.pc := by cases op <;> rfl
theorem Ctl.found_cap : (l.found op r v lb made).cap = l.cap := by cases op <;> rfl
theorem Ctl.found_msg : (l.found op r v lb made).msg = l.msg := by cases op <;> rfl
theorem Ctl.found_capLab : (l.found op r v lb made).capLab = l.capLab := by cases op <;> rfl
theorem Ctl.found_msgLab : (l.found op r v lb made).msgLab = l.msgLab := by cases op <;> rfl
theorem Ctl.found_ctl : (l.found op r v lb made).ctl = l.ctl := by cases op <;> rfl
theorem Ctl.found_taken : (l.found op r v lb made).taken = l.taken := by cases op <;> rfl

theorem RmwOp.eval_congr {ρ ρ' : Reg → Nat} (h : ∀ e ∈ op.regs, ρ e = ρ' e) (p : Bytes) (old v : Nat) :
    op.eval p ρ old v = op.eval p ρ' old v := by
  cases op with
  | cas e w => simp only [RmwOp.eval, h e List.mem_cons_self]
  | _ => rfl

theorem RmwOp.label_congr {ρ ρ' : Reg → Nat} (h : ∀ e ∈ op.regs, ρ e = ρ' e) (old : Nat) :
    op.label ρ old = op.label ρ' old := by
  cases op with
  | cas e w => simp only [RmwOp.label, h e List.mem_cons_self]
  | _ => rfl

/-- A weak exchange that failed by a choice of the hardware says so, one that did not says that too. -/
theorem RmwOp.exch_told (h : op.exch true = some (some true)) (g : Bool) : op.exch g = some (some g) := by
  cases op with
  | cas e w =>
    cases w with
    | false => cases h
    | true => rfl
  | _ => cases h

/-- An exchange the hardware did not let fail for no reason failed on what it found. -/
theorem RmwOp.fails {g : Bool} {E : Option Nat} (h : (op.exch g == some (some true)) = false)
    (h' : if g then op.exch true = some (some true) else E = none) : E = none := by
  cases g with
  | false => exact h'
  | true =>
    rw [show op.exch true = some (some true) from h'] at h
    cases h

/-- What the events of an exchange tell of the hardware's choice is what they say of it. -/
theorem RmwOp.exch_same {g g' : Bool} (h : ∀ p q, (op.exch g).join.map (!·) = some p →
    (op.exch g').join.map (!·) = some q → p = q) : op.exch g = op.exch g' := by
  cases op with
  | cas e w =>
    cases w with
    | false => rfl
    | true =>
      have h := h _ _ rfl rfl
      cases g <;> cases g' <;> first | rfl | cases h
  | _ => rfl

/-- An exchange fails on what it finds where another one with the same choice of the hardware is made. -/
theorem RmwOp.fails_same {g : Bool} {E : Option Nat} (h : ∀ p q, (op.exch false).join.map (!·) = some p →
    (op.exch g).join.map (!·) = some q → p = q) (h' : if g then op.exch true = some (some true) else E = none) :
    E = none := by
  cases g with
  | false => exact h'
  | true =>
    have h1 : op.exch true = some (some true) := h'
    have h2 := (RmwOp.exch_same h).trans h1
    rw [RmwOp.exch_told h1 false] at h2
    cases h2

/-- What the operation gives of words is a word. -/
theorem RmwOp.eval_lt {p : Bytes} {ρ : Reg → Nat} {old n : Nat} (hp : p.len ≤ 8) (ho : old < 2 ^ 64) (hv : v < 2 ^ 64)
    (h : op.eval p ρ old v = some n) : n < 2 ^ 64 := by
  have hm : 0 < 2 ^ (8 * p.len) := Nat.two_pow_pos _
  have hle : 2 ^ (8 * p.len) ≤ 2 ^ 64 := Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.mul_le_mul_left 8 hp)
  have hw : v % 2 ^ (8 * p.len) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hv
  cases op with
  | swap => obtain rfl := Option.some.inj h; exact hv
  | add => obtain rfl := Option.some.inj h; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hm) hle
  | land => obtain rfl := Option.some.inj h; exact Nat.lt_of_le_of_lt Nat.and_le_left ho
  | lor => obtain rfl := Option.some.inj h; exact Nat.or_lt_two_pow ho hw
  | lxor => obtain rfl := Option.some.inj h; exact Nat.xor_lt_two_pow ho hw
  | min => obtain rfl := Option.some.inj h; exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) ho
  | max => obtain rfl := Option.some.inj h; exact Nat.max_lt.mpr ⟨ho, hw⟩
  | smin => obtain rfl := Option.some.inj h; split <;> assumption
  | smax => obtain rfl := Option.some.inj h; split <;> assumption
  | cas e w =>
    change (if old = ρ e % 2 ^ (8 * p.len) then some v else none) = some n at h
    split at h
    · obtain rfl := Option.some.inj h; exact hv
    · cases h

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {t u : TCtl} {op : RmwOp Reg} {r : Reg} {v lb a b : Nat} {made : Bool}

theorem TCtl.found_of {P : TCtl → Prop} (hs : ∀ t r v b, P t → P (t.put r v b)) (h : P t) :
    P (t.found op r v lb made) := by
  cases op with
  | cas e w => exact hs _ _ _ _ (hs _ _ _ _ h)
  | _ => exact hs _ _ _ _ h

theorem TCtl.found_rel {R : TCtl → TCtl → Prop} (hs : ∀ t u r v a b, R t u → R (t.put r v a) (u.put r v b)) (h : R t u)
    :
    R (t.found op r v a made) (u.found op r v b made) := by
  cases op with
  | cas e w => exact hs _ _ _ _ _ _ (hs _ _ _ _ _ _ h)
  | _ => exact hs _ _ _ _ _ _ h

theorem TCtl.found_pc : (t.found op r v lb made).pc = t.pc := by cases op <;> rfl
theorem TCtl.found_cap : (t.found op r v lb made).cap = t.cap := by cases op <;> rfl
theorem TCtl.found_msg : (t.found op r v lb made).msg = t.msg := by cases op <;> rfl
theorem TCtl.found_capLab : (t.found op r v lb made).capLab = t.capLab := by cases op <;> rfl
theorem TCtl.found_msgLab : (t.found op r v lb made).msgLab = t.msgLab := by cases op <;> rfl
theorem TCtl.found_ctl : (t.found op r v lb made).ctl = t.ctl := by cases op <;> rfl
theorem TCtl.found_owed : (t.found op r v lb made).owed = t.owed := by cases op <;> rfl

end Gabbro.Core.Axiomatic
