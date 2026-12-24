module

public import Core.Lang.M0a.Machine
public import Core.Lang.M0a.Lower
public import Core.Lang.M0a.Proofs.Flow.Homes

/-
  The registers hold the values of the variables, and the text of a number, a comparison or a condition computes its
  value.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The registers of the home hold the value of the variable; behind the handle of an array there may be more words
    than its own, as there are for an array of none. -/
def Val.At (R : Regs) : Val → Home → Prop
  | .word w, .word r => R.num r = w
  | .arr ws, .arr a n => R.num n = ws.length ∧ ∃ rest, R.arr a = some (ws ++ rest)
  | .ans q, .ans r => R.num r = q
  | .ctx c, .ctx r => R.num r = c
  | .cell l, .cell k => l = k
  | .gone, .arr .. | .gone, .ans _ | .gone, .ctx _ => True
  | _, _ => False

/-- The registers hold the values of all variables. -/
def Homes.Hold (vs : Homes) (s : Vals) (R : Regs) : Prop :=
  List.Forall₂ (fun x v => x.1 = v.1 ∧ x.2.At R v.2) s vs

/-- Every value is a word. -/
structure Regs.Words (R : Regs) : Prop where
  num : ∀ r, R.num r < wordBound
  arr : ∀ a ws, R.arr a = some ws → ∀ w ∈ ws, w < wordBound
  msg : ∀ m w, R.msg m = some w → w < wordBound

theorem Homes.Hold.find {vs : Homes} {s : Vals} {R : Regs} {x : Name} {v : Val} (h : vs.Hold s R)
    (hs : s.find x = some v) : ∃ o, vs.find x = some o ∧ v.At R o := by
  induction h with
  | nil => cases hs
  | @cons y w ys ws hv _ ih =>
    rw [Vals.find, List.find?_cons] at hs
    rw [Homes.find, List.find?_cons, ← hv.1]
    by_cases hn : (y.1 == x) = true
    · rw [hn] at hs ⊢
      cases hs
      exact ⟨w.2, rfl, hv.2⟩
    · rw [Bool.not_eq_true] at hn
      rw [hn] at hs ⊢
      exact ih hs

section reads

variable {vs : Homes} {s : Vals} {R : Regs} (h : vs.Hold s R)

include h

theorem Homes.Hold.word {x : Name} {w : Nat} (hs : s.word x = some w) :
    vs.find x = some (.word (vs.word x)) ∧ R.num (vs.word x) = w := by
  rw [Vals.word] at hs
  split at hs
  · rename_i hf
    cases hs
    obtain ⟨o, h1, h2⟩ := h.find hf
    cases o with
    | word r => exact (show vs.word x = r by rw [Homes.word, h1]) ▸ ⟨h1, h2⟩
    | _ => cases h2
  · cases hs

theorem Homes.Hold.array {x : Name} {ws : List Nat} (hs : s.array x = some ws) :
    vs.find x = some (.arr (vs.handle x) (vs.len x)) ∧ R.num (vs.len x) = ws.length ∧
      ∃ rest, R.arr (vs.handle x) = some (ws ++ rest) := by
  rw [Vals.array] at hs
  split at hs
  · rename_i hf
    cases hs
    obtain ⟨o, h1, h2⟩ := h.find hf
    cases o with
    | arr r l =>
      rw [show vs.handle x = r by rw [Homes.handle, h1], show vs.len x = l by rw [Homes.len, h1]]
      exact ⟨h1, h2⟩
    | _ => cases h2
  · cases hs

theorem Homes.Hold.quest {x : Name} {q : Nat} (hs : s.quest x = some q) :
    vs.find x = some (.ans (vs.quest x)) ∧ R.num (vs.quest x) = q := by
  rw [Vals.quest] at hs
  split at hs
  · rename_i hf
    cases hs
    obtain ⟨o, h1, h2⟩ := h.find hf
    cases o with
    | ans r => exact (show vs.quest x = r by rw [Homes.quest, h1]) ▸ ⟨h1, h2⟩
    | _ => cases h2
  · cases hs

end reads

theorem sub_word {W a b : Nat} (hb : b ≤ a) (ha : a < W) : (a + W - b % W) % W = a - b := by
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb ha), Nat.sub_add_comm hb, Nat.add_mod_right,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]

theorem sub_wrap {W a b : Nat} (hb : b < W) : (a + W - b % W) % W = (a + (W - b)) % W := by
  rw [Nat.mod_eq_of_lt hb, Nat.add_sub_assoc (Nat.le_of_lt hb)]

/-- The instruction of an operator computes its result. -/
theorem Op.run_eval {o : Op} {a b c : Nat} (ha : a < wordBound) (hb : b < wordBound) (h : o.run a b = some c) :
    o.arith.eval a b % wordBound = c ∧ c < wordBound := by
  have hw : 0 < wordBound := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  cases o with
  | add | mul =>
    rw [Op.run] at h
    split at h
    · rename_i hc
      cases h
      exact ⟨Nat.mod_eq_of_lt hc, hc⟩
    · cases h
  | sub =>
    rw [Op.run] at h
    split at h
    · rename_i hc
      cases h
      exact ⟨sub_word hc ha, Nat.lt_of_le_of_lt (Nat.sub_le a b) ha⟩
    · cases h
  | div =>
    rw [Op.run] at h
    split at h
    · cases h
    · cases h
      have hc := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
      exact ⟨Nat.mod_eq_of_lt hc, hc⟩
  | mod =>
    rw [Op.run] at h
    split at h
    · cases h
    · cases h
      have hc := Nat.lt_of_le_of_lt (Nat.mod_le a b) ha
      exact ⟨Nat.mod_eq_of_lt hc, hc⟩
  | addW | mulW =>
    cases h
    exact ⟨rfl, Nat.mod_lt _ hw⟩
  | subW =>
    cases h
    exact ⟨sub_wrap hb, Nat.mod_lt _ hw⟩

/-- The text of a number computes its value. -/
theorem num_val {vs : Homes} {s : Vals} {R : Regs} (h : vs.Hold s R) (hR : R.Words) (e : Num) :
    ∀ {w}, e.run s = some w → (e.low vs).val R = w ∧ w < wordBound := by
  induction e with
  | lit n =>
    intro w hw
    rw [Num.run] at hw
    split at hw
    · rename_i hn
      cases hw
      exact ⟨Nat.mod_eq_of_lt hn, hn⟩
    · cases hw
  | var x =>
    intro w hw
    have := (h.word hw).2
    exact ⟨this, this ▸ hR.num _⟩
  | len a =>
    intro w hw
    obtain ⟨ws, hs, rfl⟩ := Option.map_eq_some_iff.mp hw
    have := (h.array hs).2.1
    exact ⟨this, this ▸ hR.num _⟩
  | paren e ih => exact ih
  | cast e t ih => exact ih
  | bin o a b iha ihb =>
    intro w hw
    obtain ⟨x, hx, hw⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨y, hy, hw⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨h1, h2⟩ := iha hx
    obtain ⟨h3, h4⟩ := ihb hy
    show o.arith.eval ((a.low vs).val R) ((b.low vs).val R) % wordBound = w ∧ _
    rw [h1, h3]
    exact Op.run_eval h2 h4 hw

/-- The number of a truth value. -/
def bit (b : Bool) : Nat := if b then 1 else 0

theorem one_lt_word : 1 < wordBound := Nat.one_lt_two_pow (Nat.succ_ne_zero _)

theorem bit_lt (b : Bool) : bit b < wordBound := by
  cases b
  · exact Nat.lt_trans Nat.zero_lt_one one_lt_word
  · exact one_lt_word

theorem bit_mod (b : Bool) : bit b % wordBound = bit b := Nat.mod_eq_of_lt (bit_lt b)

theorem isZero_val {R : Regs} {e : KExpr} {b : Bool} (h : e.val R = bit b) : e.isZero.val R = bit (!b) := by
  show (if e.val R = 0 % wordBound then 1 else 0) % wordBound = bit (!b)
  rw [h, Nat.zero_mod]
  cases b
  · exact bit_mod true
  · exact bit_mod false

theorem lt_val {R : Regs} {e f : KExpr} : (KExpr.bin .lt e f).val R = bit (decide (e.val R < f.val R)) := by
  show (if e.val R < f.val R then 1 else 0) % wordBound = _
  by_cases h : e.val R < f.val R
  · rw [if_pos h, decide_eq_true h]
    exact bit_mod true
  · rw [if_neg h, decide_eq_false h]
    exact bit_mod false

theorem eq_val {R : Regs} {e f : KExpr} : (KExpr.bin .eq e f).val R = bit (e.val R == f.val R) := by
  show (if e.val R = f.val R then 1 else 0) % wordBound = _
  by_cases h : e.val R = f.val R
  · rw [if_pos h, beq_iff_eq.mpr h]
    exact bit_mod true
  · rw [if_neg h, beq_eq_false_iff_ne.mpr h]
    exact bit_mod false

theorem not_lt_bool (a b : Nat) : (!decide (a < b)) = decide (b ≤ a) := by
  rw [← decide_not]
  exact decide_eq_decide.mpr Nat.not_lt

/-- The text of a comparison computes whether it holds. -/
theorem cmp_val {vs : Homes} {s : Vals} {R : Regs} (h : vs.Hold s R) (hR : R.Words) {c : Cmp} {b : Bool}
    (hc : c.run s = some b) : (c.low vs).val R = bit b := by
  obtain ⟨x, hx, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hc
  have hx := (num_val h hR _ hx).1
  have hy := (num_val h hR _ hy).1
  obtain ⟨o, a, b⟩ := c
  subst hx hy
  cases o
  · exact eq_val
  · exact isZero_val eq_val
  · exact lt_val
  · exact (isZero_val lt_val).trans (congrArg bit (not_lt_bool _ _))
  · exact lt_val
  · exact (isZero_val lt_val).trans (congrArg bit (not_lt_bool _ _))

end Gabbro.Core.Lang.M0a
