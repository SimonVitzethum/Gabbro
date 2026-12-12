module

public import Core.Trusted.Decl.Ast
import Mathlib.Tactic.IntervalCases

/-
  Printing at skeleton depth: the decimal word of a numeral and its round trip through `natWord`
  (the foundation the canonicalisation of forms rests on).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The decimal word of a number, most significant digit first. -/
def numWord : Nat → List Char
  | 0 => ['0']
  | n + 1 => numWord ((n + 1) / 10) ++ [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'(Nat.mod_lt _ (by decide))]
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos _) (by decide)

/-- The value of a digit word as the fold in `natWord` accumulates it. -/
def digitsValue : List Char → Nat
  | [] => 0
  | c :: rest => (c.toNat - '0'.toNat) * 10 ^ rest.length + digitsValue rest

theorem natWord_of_ne_nil {w : List Char} (hw : w ≠ []) :
    natWord w = w.foldl (fun o ch => o.bind fun m =>
      if ch.isDigit then some (m * 10 + (ch.toNat - '0'.toNat)) else none) (some 0) := by
  unfold natWord
  rw [ite_eq_right (by rw [List.isEmpty_iff]; exact hw)]

theorem natWord_digitsValue {ws : List Char} (hws : ∀ c ∈ ws, c.isDigit) {init : Nat} :
    ws.foldl (fun o ch => o.bind fun m => if ch.isDigit then some (m * 10 + (ch.toNat - '0'.toNat)) else none)
        (some init) = some (init * 10 ^ ws.length + digitsValue ws) := by
  induction ws generalizing init with
  | nil => simp only [List.foldl_nil, List.length_nil, digitsValue, pow_zero, Nat.mul_one, Nat.add_zero]
  | cons c rest ih =>
    have hc : c.isDigit := hws c (List.mem_cons_self c rest)
    have hrest : ∀ x ∈ rest, x.isDigit := fun x hx => hws x (List.mem_cons_of_mem _ hx)
    have hpow : ∀ k : Nat, 10 ^ (k + 1) = 10 ^ k * 10 := fun k => rfl
    simp only [List.foldl_cons, hc, ite_true, Option.bind_some, digitsValue, List.length_cons, hpow,
      ih hrest, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.add_assoc]

theorem digitsValue_append_digit {ws : List Char} {d : Nat} (hd : d < 10) :
    digitsValue (ws ++ [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][d]'hd]) =
      digitsValue ws * 10 + d := by
  induction ws with
  | nil =>
    interval_cases d <;> rfl
  | cons c rest ih =>
    have hpow : ∀ k : Nat, 10 ^ (k + 1) = 10 ^ k * 10 := fun k => rfl
    simp only [List.cons_append, digitsValue, List.length_cons, List.length_append, List.length_nil,
      Nat.zero_add, hpow, ih, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem numWord_digitsValue (n : Nat) :
    digitsValue (numWord n) = n ∧ ∀ c ∈ numWord n, c.isDigit := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have h0 : numWord 0 = ['0'] := by simp only [numWord]
      rw [h0]
      constructor
      · rfl
      · intro c hc
        simp only [List.mem_singleton] at hc
        rw [hc]
        rfl
    | succ n =>
      have hlt : (n + 1) / 10 < n + 1 := Nat.div_lt_self (Nat.succ_pos _) (by decide)
      have hdig : (n + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
      have h1 : numWord (n + 1) = numWord ((n + 1) / 10) ++
          [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'hdig] := by simp only [numWord]
      obtain ⟨ihv, ihd⟩ := ih _ hlt
      constructor
      · calc digitsValue (numWord (n + 1))
            = digitsValue (numWord ((n + 1) / 10)) * 10 + (n + 1) % 10 := by
              rw [h1]; exact digitsValue_append_digit hdig
          _ = n + 1 := by
              rw [ihv, Nat.mul_comm ((n + 1) / 10) 10, Nat.add_comm]
              exact Nat.mod_add_div _ _
      · intro c hc
        rw [h1] at hc
        rcases List.mem_append.mp hc with hm | hm
        · exact ihd c hm
        · have h2 : c = ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'hdig := by
            simpa using hm
          rw [h2]
          interval_cases h : (n + 1) % 10 <;> rfl

theorem natWord_numWord (n : Nat) : natWord (numWord n) = some n := by
  obtain ⟨hval, hdig⟩ := numWord_digitsValue n
  have hne : numWord n ≠ [] := by
    cases n with
    | zero =>
      have h0 : numWord 0 = ['0'] := by simp only [numWord]
      rw [h0]
      exact List.cons_ne_nil _ _
    | succ n =>
      intro hcon
      have h1 : numWord (n + 1) = numWord ((n + 1) / 10) ++
          [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'(Nat.mod_lt _ (by decide))] := by simp only [numWord]
      have hlen := congrArg List.length hcon
      rw [h1] at hlen
      simp only [List.length_append, List.length_singleton, List.length_nil] at hlen
      exact absurd hlen (Nat.succ_ne_zero _)
  rw [natWord_of_ne_nil hne, natWord_digitsValue hdig, hval, Nat.zero_mul, Nat.zero_add]


end Gabbro.Core.Ref
