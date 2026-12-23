module

public import Core.Lang.M0a.Code
public import Core.Trusted.Proofs.Decl.PrintDeclText

/-
  Decimal numbers read back.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem isDigit_index : ∀ (d : Nat) (h : d < 10),
    (['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][d]'h).isDigit = true
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl

theorem isDigit_digit (n : Nat) : (digit n).isDigit = true := isDigit_index _ _

theorem decimal_spec (n : Nat) : digitsValue (decimal n) = n ∧ ∀ c ∈ decimal n, c.isDigit = true := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [decimal]
    split
    · rename_i h
      refine ⟨?_, fun c hc => ?_⟩
      · have := digitsValue_append_digit (ws := []) (Nat.mod_lt n (Nat.succ_pos 9))
        simp only [List.nil_append, digitsValue, Nat.zero_mul, Nat.zero_add] at this
        exact this.trans (Nat.mod_eq_of_lt h)
      · rw [List.mem_singleton.mp hc]
        exact isDigit_digit n
    · rename_i h
      have ih := ih (n / 10) (Nat.div_lt_self (Nat.lt_of_lt_of_le (Nat.succ_pos 9) (Nat.not_lt.mp h)) (Nat.lt_add_left 8 Nat.one_lt_two))
      refine ⟨?_, fun c hc => ?_⟩
      · have := digitsValue_append_digit (ws := decimal (n / 10)) (Nat.mod_lt n (Nat.succ_pos 9))
        rw [ih.1] at this
        exact this.trans (Nat.div_add_mod' n 10)
      · rcases List.mem_append.mp hc with hc | hc
        · exact ih.2 c hc
        · rw [List.mem_singleton.mp hc]
          exact isDigit_digit n

theorem isDigit_decimal (n : Nat) : ∀ c ∈ decimal n, c.isDigit = true := (decimal_spec n).2

theorem decimal_ne_nil (n : Nat) : decimal n ≠ [] := by
  rw [decimal]
  split
  · exact List.cons_ne_nil _ _
  · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

theorem decimal_inj {m n : Nat} (h : decimal m = decimal n) : m = n := by
  rw [← (decimal_spec m).1, h, (decimal_spec n).1]

theorem natWord_decimal (n : Nat) : natWord (decimal n) = some n := by
  rw [natWord_of_ne_nil (decimal_ne_nil n), natWord_digitsValue (isDigit_decimal n), (decimal_spec n).1, Nat.zero_mul,
    Nat.zero_add]

theorem decimal_zero : decimal 0 = ['0'] := by
  rw [decimal]
  rfl

theorem decimal_one : decimal 1 = ['1'] := by
  rw [decimal]
  rfl

theorem natOfChars_eq_natWord {w : List Char} (hd : ∀ c ∈ w, c.isDigit = true) : natOfChars w = natWord w := by
  by_cases hw : w = []
  · subst hw
    rfl
  · have hall : w.all (fun ch => decide ('0'.toNat ≤ ch.toNat ∧ ch.toNat ≤ '9'.toNat)) = true :=
      List.all_eq_true.mpr fun c hc => decide_eq_true (Char.isDigit_iff_toNat.mp (hd c hc))
    have he : w.isEmpty = false := by
      cases w with
      | nil => exact absurd rfl hw
      | cons _ _ => rfl
    rw [natWord_of_ne_nil hw, natOfChars, he, hall]
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    suffices h : ∀ (w : List Char) (i : Nat), (∀ c ∈ w, c.isDigit = true) →
        some (w.foldl (fun n ch => 10 * n + (ch.toNat - '0'.toNat)) i) =
          w.foldl (fun o ch => o.bind fun m =>
            if ch.isDigit then some (m * 10 + (ch.toNat - '0'.toNat)) else none) (some i) from h w 0 hd
    intro w
    induction w with
    | nil => exact fun _ _ => rfl
    | cons c w ih =>
      intro i h
      simp only [List.foldl_cons, Option.bind_some, h c List.mem_cons_self, ↓reduceIte]
      rw [Nat.mul_comm i 10]
      exact ih _ fun x hx => h x (List.mem_cons_of_mem c hx)

theorem natOfChars_decimal (n : Nat) : natOfChars (decimal n) = some n := by
  rw [natOfChars_eq_natWord (isDigit_decimal n), natWord_decimal]

theorem regName_inj {m n : Nat} (h : regName m = regName n) : m = n := decimal_inj (List.cons.inj h).2

theorem isWordChar_of_isAlphanum {c : Char} (h : c.isAlphanum = true) : isWordChar c = true := by
  simp only [isWordChar, h, Bool.true_or]

theorem isAlphanum_decimal (n : Nat) : ∀ c ∈ decimal n, c.isAlphanum = true :=
  fun c hc => isAlphanum_of_isDigit (isDigit_decimal n c hc)

theorem isAlphanum_regName (n : Nat) : ∀ c ∈ regName n, c.isAlphanum = true := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  · exact isAlphanum_decimal n c hc

theorem isWordChar_decimal (n : Nat) : ∀ c ∈ decimal n, isWordChar c = true :=
  fun c hc => isWordChar_of_isAlphanum (isAlphanum_decimal n c hc)

theorem isWordChar_regName (n : Nat) : ∀ c ∈ regName n, isWordChar c = true :=
  fun c hc => isWordChar_of_isAlphanum (isAlphanum_regName n c hc)

theorem natWord_regName (r : Nat) : natWord (regName r) = none := by
  rw [natWord_of_ne_nil (w := regName r) (List.cons_ne_nil _ _), regName, List.foldl_cons]
  show List.foldl _ none (decimal r) = none
  generalize decimal r = w
  induction w with
  | nil => rfl
  | cons c w ih => exact ih

end Gabbro.Core.Lang.M0a
