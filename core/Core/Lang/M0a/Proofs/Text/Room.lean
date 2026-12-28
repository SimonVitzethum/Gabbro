module

public import Core.Lang.M0a.Proofs.Text.Ruled
public import Core.Lang.M0a.Header

/-
  An upper bound for the characters of a core text, from its numbers alone.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem decimal_short (n : Nat) : (decimal n).length ≤ n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [decimal]
    split
    · exact Nat.succ_le_succ (Nat.zero_le n)
    · rename_i hn
      have hlt : n / 10 < n := Nat.div_lt_self (Nat.lt_of_lt_of_le (Nat.succ_pos 9) (Nat.not_lt.mp hn))
        (Nat.lt_add_left 8 Nat.one_lt_two)
      rw [List.length_append]
      exact Nat.succ_le_succ (Nat.le_trans (ih (n / 10) hlt) hlt)

theorem numWord_short (n : Nat) : (numWord n).length ≤ n + 1 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => rw [numWord]; exact Nat.le_refl 1
    | succ n =>
      have h := Nat.div_lt_self (Nat.succ_pos n) (Nat.lt_add_left 8 Nat.one_lt_two)
      rw [numWord, List.length_append]
      exact Nat.succ_le_succ (Nat.le_trans (ih _ h) h)

/-- A number below `10 ^ k` has at most `k` digits, behind a zero. -/
theorem numWord_digits : ∀ (k n : Nat), n < 10 ^ k → (numWord n).length ≤ k + 1
  | k, 0, _ => by rw [numWord]; exact Nat.succ_le_succ (Nat.zero_le k)
  | 0, n + 1, h => absurd h (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le n)))
  | k + 1, n + 1, h => by
    rw [numWord, List.length_append]
    exact Nat.succ_le_succ (numWord_digits k _ (Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ, Nat.mul_comm] at h)))

theorem regName_short (n : Nat) : (regName n).length ≤ n + 2 := Nat.succ_le_succ (decimal_short n)

theorem joinWords_short : ∀ ws : List (List Char), (joinWords ws).length ≤ (ws.map fun w => w.length + 1).sum
  | [] => Nat.le_refl _
  | w :: ws => by
    have ih := joinWords_short ws
    rw [joinWords, List.length_append, List.map_cons, List.sum_cons]
    split
    · exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
    · rw [List.length_cons]
      omega

theorem joinLines_short : ∀ ls : List (List Char), (joinLines ls).length ≤ (ls.map fun l => l.length + 1).sum
  | [] => Nat.le_refl _
  | l :: ls => by
    have ih := joinLines_short ls
    rw [joinLines, List.length_append, List.map_cons, List.sum_cons]
    split
    · exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
    · rw [List.length_cons]
      omega

/-- Room for an expression. -/
def KExpr.room : KExpr → Nat
  | .lit n | .reg n => n + 2
  | .bin _ a b => a.room + b.room + 5

theorem KExpr.text_short : ∀ e : KExpr, e.text.length ≤ e.room
  | .lit n => Nat.le_succ_of_le (decimal_short n)
  | .reg n => regName_short n
  | .bin _ a b => by
    have h1 := a.text_short
    have h2 := b.text_short
    simp only [KExpr.text, KExpr.room, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Room for a line of the code. -/
def KLine.room : KLine → Nat
  | .set r e => r + e.room + 8
  | .atom (.load a b c) | .atom (.store a b c) | .atom (.allocS a b c) | .atom (.send a b c) => a + b + c + 32
  | .atom (.take a b) | .atom (.present a b) | .atom (.payload a b) => a + b + 32
  | .atom (.free a) | .atom (.ask a) | .atom (.assert a) | .ifL a | .whileL a => a + 32
  | .atom .stop | .elseL | .endL => 32
  | .atom (.more (.spawn a b c) _) => a + b + c + 32
  | .atom (.more (.join a) _) | .atom (.more (.unlock a) _) => a + 32
  | .atom (.more (.lock a b) _) | .atom (.more (.share a b) _) | .atom (.more (.pick a b) _)
  | .atom (.more (.grant a b) _) => a + b + 32
  | .atom (.more (.allocL a b c d e f) _) => a + b + c + d + e + f + 32
  | .atom (.more x _) => (x.words.map fun w => w.length + 1).sum + 1

theorem KLine.text_short : ∀ l : KLine, l.text.length + 1 ≤ l.room
  | .set r e => by
    have h1 := regName_short r
    have h2 := e.text_short
    simp only [KLine.text, KLine.room, List.length_append, List.length_cons]
    omega
  | .ifL r | .whileL r => by
    have h1 := regName_short r
    simp only [KLine.text, KLine.room, List.length_append, List.length_cons, List.length_nil]
    omega
  | .elseL | .endL => Nat.le_of_ble_eq_true rfl
  | .atom a => by
    have h0 := joinWords_short a.words
    have r := regName_short
    have d := decimal_short
    have d0 : (decimal 0).length ≤ 1 := d 0
    have d1 : (decimal 1).length ≤ 2 := d 1
    have w1 : "load".toList.length = 4 := rfl
    have w2 : "store".toList.length = 5 := rfl
    have w3 : "allocS".toList.length = 6 := rfl
    have w4 : "free".toList.length = 4 := rfl
    have w5 : "send".toList.length = 4 := rfl
    have w6 : "ask".toList.length = 3 := rfl
    have w7 : "take".toList.length = 4 := rfl
    have w8 : "msgPresent".toList.length = 10 := rfl
    have w9 : "msgPayload".toList.length = 10 := rfl
    have w10 : "assert".toList.length = 6 := rfl
    have w11 : "stop".toList.length = 4 := rfl
    have w12 : "na".toList.length = 2 := rfl
    rw [KLine.text]
    generalize (joinWords a.words).length = N at h0 ⊢
    cases a
    case more x hx =>
      cases x with
      | spawn s c n =>
        have h0 : N ≤ 5 + 1 + ((regName s).length + 1 + ((regName c).length + 1 + ((numWord n).length + 1 + 0))) := h0
        have := r s; have := r c; have := numWord_short n
        show N + 1 ≤ s + c + n + 32
        omega
      | join c =>
        have h0 : N ≤ 4 + 1 + ((regName c).length + 1 + 0) := h0
        have := r c
        show N + 1 ≤ c + 32
        omega
      | lock a b =>
        have h0 : N ≤ 4 + 1 + ((numWord a).length + 1 + ((numWord b).length + 1 + 0)) := h0
        have := numWord_short a; have := numWord_short b
        show N + 1 ≤ a + b + 32
        omega
      | unlock a =>
        have h0 : N ≤ 6 + 1 + ((numWord a).length + 1 + 0) := h0
        have := numWord_short a
        show N + 1 ≤ a + 32
        omega
      | share a b | grant a b =>
        have h0 : N ≤ 5 + 1 + ((regName a).length + 1 + ((regName b).length + 1 + 0)) := h0
        have := r a; have := r b
        show N + 1 ≤ a + b + 32
        omega
      | pick a b =>
        have h0 : N ≤ 4 + 1 + ((regName a).length + 1 + ((regName b).length + 1 + 0)) := h0
        have := r a; have := r b
        show N + 1 ≤ a + b + 32
        omega
      | allocL a b c d e f =>
        have h0 : N ≤ 6 + 1 + ((regName a).length + 1 + ((regName b).length + 1 + ((regName c).length + 1 +
          ((numWord d).length + 1 + ((numWord e).length + 1 + ((numWord f).length + 1 + 0)))))) := h0
        have := r a; have := r b; have := r c; have := numWord_short d; have := numWord_short e
        have := numWord_short f
        show N + 1 ≤ a + b + c + d + e + f + 32
        omega
      | _ => exact Nat.succ_le_succ h0
    all_goals simp only [Atom.words, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, w1, w2, w3, w4, w5,
      w6, w7, w8, w9, w10, w11, w12] at h0 <;> simp only [KLine.room]
    case load x a i => have := r x; have := r a; have := r i; omega
    case store x a i => have := r x; have := r a; have := r i; omega
    case allocS x a i => have := r x; have := r a; have := r i; omega
    case free x => have := r x; omega
    case send x a i => have := r x; have := r a; have := d i; omega
    case ask x => have := r x; omega
    case take x a => have := r x; have := r a; omega
    case present x a => have := r x; have := r a; omega
    case payload x a => have := r x; have := r a; omega
    case assert x => have := r x; omega
    case stop => omega

/-- Room for a line of the header. -/
def HLine.room : HLine → Nat
  | .more (.entry c l n) _ => 20 + (c + 2 + (l + 2 + if n = 1 then 0 else n + 2))
  | .more (.terminates c) _ => 20 + (c + 2)
  | .more (.expected c n) _ => 20 + (c + 2 + if n < 2 ^ 64 then 22 else n + 2)
  | .more d _ => ((printDeclWords d).map fun w => w.length + 1).sum + 1
  | l => 20 + (l.parts.2.map (· + 2)).sum

theorem numbers_short : ∀ ns : List Nat,
    ((ns.map decimal).map fun w => w.length + 1).sum ≤ (ns.map (· + 2)).sum
  | [] => Nat.le_refl _
  | n :: ns => by
    have h1 := decimal_short n
    have h2 := numbers_short ns
    simp only [List.map_cons, List.sum_cons]
    omega

theorem HLine.text_short (l : HLine) : (joinWords l.words).length + 1 ≤ l.room := by
  have h1 := joinWords_short l.words
  have h4 : "declare".toList.length = 7 := rfl
  have fixed : ∀ {w : List Char} {ns : List Nat}, w.length ≤ 8 →
      ((("declare".toList :: w :: ns.map decimal).map fun w => w.length + 1).sum) + 1 ≤ 20 + (ns.map (· + 2)).sum := by
    intro w ns h3
    have h2 := numbers_short ns
    simp only [List.map_cons, List.sum_cons, h4]
    omega
  cases l with
  | more d hd =>
    cases d
    case entry c l n =>
      have h2 := numWord_short c; have h3 := numWord_short l; have h5 := numWord_short n
      have h6 : "entry".toList.length = 5 := rfl
      refine Nat.le_trans (Nat.succ_le_succ h1) ?_
      show (("declare".toList :: declWordsOf (.entry c l n)).map fun w => w.length + 1).sum + 1 ≤
        20 + (c + 2 + (l + 2 + if n = 1 then 0 else n + 2))
      simp only [declWordsOf]
      split <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h4, h6] <;> omega
    case terminates c =>
      have h2 := numWord_short c
      have h6 : "terminates".toList.length = 10 := rfl
      refine Nat.le_trans (Nat.succ_le_succ h1) ?_
      show (("declare".toList :: declWordsOf (.terminates c)).map fun w => w.length + 1).sum + 1 ≤ 20 + (c + 2 : Nat)
      simp only [declWordsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h4, h6]
      exact (fun (l n : Nat) (h : l ≤ n + 1) => (by omega : 7 + 1 + (10 + 1 + (l + 1 + 0)) + 1 ≤ 20 + (n + 2))) _ _ h2
    case expected c n =>
      have h2 := numWord_short c
      have h3 : (numWord n).length + 1 ≤ if n < 2 ^ 64 then 22 else n + 2 := by
        split
        · rename_i hn
          exact Nat.succ_le_succ (numWord_digits 20 n (Nat.lt_trans hn (Nat.le_of_ble_eq_true rfl)))
        · exact Nat.succ_le_succ (numWord_short n)
      have h6 : "expected".toList.length = 8 := rfl
      refine Nat.le_trans (Nat.succ_le_succ h1) ?_
      show (("declare".toList :: declWordsOf (.expected c n)).map fun w => w.length + 1).sum + 1 ≤
        20 + (c + 2 + if n < 2 ^ 64 then 22 else n + 2 : Nat)
      simp only [declWordsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h4, h6]
      exact (fun (l n l' n' : Nat) (h : l ≤ n + 1) (h' : l' + 1 ≤ n') =>
        (by omega : 7 + 1 + (8 + 1 + (l + 1 + (l' + 1 + 0))) + 1 ≤ 20 + (n + 2 + n'))) _ _ _ _ h2 h3
    all_goals exact Nat.succ_le_succ h1
  | _ => exact Nat.le_trans (Nat.succ_le_succ h1) (fixed (Nat.le_of_ble_eq_true rfl))

theorem sum_short {α : Type} {f g : α → Nat} (h : ∀ a, f a ≤ g a) : ∀ l : List α, (l.map f).sum ≤ (l.map g).sum
  | [] => Nat.le_refl _
  | a :: l => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a) (sum_short h l)

/-- A core text has no more characters than the rooms of its lines. -/
theorem coreText_short (h : List HLine) (k : KCode) :
    (coreText h k).toList.length ≤ (h.map HLine.room).sum + (k.lines.map KLine.room).sum := by
  rw [coreText, String.toList_ofList]
  refine Nat.le_trans (joinLines_short _) ?_
  rw [List.map_append, List.map_map, List.map_map, List.sum_append]
  exact Nat.add_le_add (sum_short HLine.text_short h) (sum_short KLine.text_short k.lines)

end Gabbro.Core.Lang.M0a
