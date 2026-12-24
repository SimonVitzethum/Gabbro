module

public import Core.Staged.Decl.Print
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Ref

/-
  The round-trip and satisfiability theorems of `Decl/Print`, proved outside tier 1 (theorems
  are leaves; the definitions they use stay in tier 1).
-/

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
    have hc : c.isDigit := hws c List.mem_cons_self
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
            simpa only [List.mem_singleton] using hm
          rw [h2]
          interval_cases h : (n + 1) % 10 <;> rfl

theorem numWord_ne_nil (n : Nat) : numWord n ≠ [] := by
  cases n with
  | zero =>
    have h0 : numWord 0 = ['0'] := by simp only [numWord]
    rw [h0]
    exact List.cons_ne_nil _ _
  | succ n =>
    intro hcon
    have h1 : numWord (n + 1) = numWord ((n + 1) / 10) ++
        [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'(Nat.mod_lt _ (by decide))] := by
      simp only [numWord]
    have hlen := congrArg List.length hcon
    rw [h1] at hlen
    simp only [List.length_append, List.length_singleton, List.length_nil] at hlen
    exact absurd hlen (Nat.succ_ne_zero _)

theorem natWord_numWord (n : Nat) : natWord (numWord n) = some n := by
  obtain ⟨hval, hdig⟩ := numWord_digitsValue n
  rw [natWord_of_ne_nil (numWord_ne_nil n), natWord_digitsValue hdig, hval, Nat.zero_mul,
    Nat.zero_add]



theorem orderOfWord_wordOfOrder (o : Order) : orderOfWord (wordOfOrder o) = some o := by
  cases o <;> rfl

theorem arithOfWord_wordOfArith (o : ArithOp) : arithOfWord (wordOfArith o) = some o := by
  cases o <;> rfl

theorem parseOperand_printOperand {op : Operand} (h : OperandOk op) :
    parseOperand (printOperand op) = op := by
  cases op with
  | num n =>
    simp only [printOperand, parseOperand, natWord_numWord]
  | name w =>
    have hw : natWord w = none := h
    simp only [printOperand, parseOperand, hw]

theorem parseOptOperand_printOptOperand {o : Option Operand} (h : OptPrintable o) :
    parseOptOperand (printOptOperand o) = o := by
  cases o with
  | none => rfl
  | some op =>
    obtain ⟨hok, hne⟩ := h
    simp only [printOptOperand, parseOptOperand, beq_iff_eq, hne, ite_false,
      parseOperand_printOperand hok]

theorem numWord_ne_of_mem_nondigit {n : Nat} {w : List Char} {c : Char}
    (hc : c ∈ w) (hd : ¬ c.isDigit) : numWord n ≠ w := by
  intro h
  rw [← h] at hc
  exact hd ((numWord_digitsValue n).2 c hc)



/-- The letter `n` is not a digit. -/
theorem char_n_not_digit : ¬ 'n'.isDigit := by
  have hfalse : 'n'.isDigit = false := rfl
  simp only [hfalse, Bool.false_eq_true, not_false_eq_true]

/-- A numeral's decimal word is never the word `none`. -/
theorem numWord_ne_none_word (n : Nat) : numWord n ≠ "none".toList :=
  numWord_ne_of_mem_nondigit (c := 'n') List.mem_cons_self char_n_not_digit

/-- A numeral as an optional operand is printable. -/
theorem optPrintable_num (n : Nat) : OptPrintable (some (.num n)) :=
  ⟨trivial, numWord_ne_none_word n⟩

/-- Every constructor has a printable instance (numeral operands throughout): the joint
    satisfiability of `StmtPrintable` per form. -/
theorem stmtPrintable_const : StmtPrintable (.const (.num 0) 0) := trivial
theorem stmtPrintable_arith : StmtPrintable (.arith .add (.num 0) (.num 0) (.num 0)) := ⟨trivial, trivial, trivial⟩
theorem stmtPrintable_jump : StmtPrintable (.jump 0) := trivial
theorem stmtPrintable_branch : StmtPrintable (.branch (.num 0) 0) := trivial
theorem stmtPrintable_alloc : StmtPrintable (.alloc (.num 0) (.num 0) 0 0 0 false) := ⟨trivial, trivial⟩
theorem stmtPrintable_allocS : StmtPrintable (.allocS (.num 0) (.num 0) (.num 0) 0 0 0 false) := ⟨trivial, trivial, trivial⟩
theorem stmtPrintable_free : StmtPrintable (.free (.num 0)) := trivial
theorem stmtPrintable_load : StmtPrintable (.load (.num 0) (.num 0) (.num 0) .na 0 0) := ⟨trivial, trivial, trivial,
    trivial⟩
theorem stmtPrintable_store : StmtPrintable (.store (.num 0) (.num 0) (.num 0) .na 0 0 (some (.num 0))) := ⟨trivial,
    trivial, trivial, optPrintable_num 0, trivial⟩
theorem stmtPrintable_swap : StmtPrintable (.rmw .swap (.num 0) (.num 0) (.num 0) (.num 0) .na 0 0) :=
  ⟨fun _ h => (by cases h), trivial, trivial, trivial, trivial, trivial⟩
theorem stmtPrintable_fence : StmtPrintable (.fence .na) := trivial
theorem stmtPrintable_send : StmtPrintable (.send (.num 0) (.num 0) 0 0 false (some (.num 0))) := ⟨trivial, trivial, optPrintable_num 0⟩
theorem stmtPrintable_ask : StmtPrintable (.ask (.num 0)) := trivial
theorem stmtPrintable_take : StmtPrintable (.take (.num 0) (.num 0)) := ⟨trivial, trivial⟩
theorem stmtPrintable_grant : StmtPrintable (.grant (.num 0) (.num 0) (some (.num 0))) := ⟨trivial, trivial, optPrintable_num 0⟩
theorem stmtPrintable_pick : StmtPrintable (.pick (.num 0) (.num 0)) := ⟨trivial, trivial⟩
theorem stmtPrintable_quarantine : StmtPrintable (.quarantine (.num 0)) := trivial
theorem stmtPrintable_revoke : StmtPrintable (.revoke (.num 0)) := trivial
theorem stmtPrintable_erase : StmtPrintable (.erase (.num 0)) := trivial
theorem stmtPrintable_persist : StmtPrintable (.persist (.num 0)) := trivial
theorem stmtPrintable_protect : StmtPrintable (.protect (.num 0)) := trivial
theorem stmtPrintable_spawn : StmtPrintable (.spawn (.num 0) (.num 0) 0) := ⟨trivial, trivial⟩
theorem stmtPrintable_join : StmtPrintable (.join (.num 0)) := trivial
theorem stmtPrintable_stop : StmtPrintable (.stop) := trivial
theorem stmtPrintable_switchDomain : StmtPrintable (.switchDomain 0) := trivial
theorem stmtPrintable_clock : StmtPrintable (.clock (.num 0)) := trivial
theorem stmtPrintable_crypto : StmtPrintable (.crypto (.num 0) (some (.num 0)) 0 (some (.num 0))) := ⟨trivial, optPrintable_num 0, optPrintable_num 0⟩
theorem stmtPrintable_wrap : StmtPrintable (.wrap (.num 0) (.num 0)) := ⟨trivial, trivial⟩
theorem stmtPrintable_lock : StmtPrintable (.lock 0 0) := trivial
theorem stmtPrintable_unlock : StmtPrintable (.unlock 0) := trivial
theorem stmtPrintable_ctEq : StmtPrintable (.ctEq (.num 0) (.num 0) (.num 0)) := ⟨trivial, trivial, trivial⟩
theorem stmtPrintable_mark : StmtPrintable (.mark 0) := trivial
theorem stmtPrintable_require : StmtPrintable (.require 0) := trivial
theorem stmtPrintable_assert : StmtPrintable (.assert (.num 0)) := trivial
theorem stmtPrintable_msgPayload : StmtPrintable (.msgPayload (.num 0) (.num 0)) := ⟨trivial, trivial⟩
theorem stmtPrintable_msgPresent : StmtPrintable (.msgPresent (.num 0) (.num 0)) := ⟨trivial, trivial⟩
theorem stmtPrintable_share : StmtPrintable (.share (.num 0) (.num 0)) := ⟨trivial, trivial⟩
theorem stmtPrintable_hash : StmtPrintable (.hash (.num 0) (.num 0) (.num 0)) := ⟨trivial, trivial, trivial⟩
theorem stmtPrintable_mac : StmtPrintable (.mac (.num 0) (.num 0) (.num 0) 0) := ⟨trivial, trivial, trivial⟩
theorem stmtPrintable_flushTiming : StmtPrintable (.flushTiming) := trivial
theorem stmtPrintable_preempt : StmtPrintable (.preempt (.num 0)) := trivial
theorem stmtPrintable_allocP : StmtPrintable (.allocP (.num 0) (.num 0) (.num 0) 0 0) := ⟨trivial, trivial, trivial⟩

end Gabbro.Core.Ref
