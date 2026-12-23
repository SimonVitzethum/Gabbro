module

public import Core.Lang.M0a.Code
public import Core.Lang.M0a.Proofs.Text.Digits

/-
  A printed expression reads back as the expression.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The expression of the trusted base an expression is. -/
def KExpr.expr : KExpr → Expr
  | .lit n => .lit n
  | .reg r => .reg (regName r)
  | .bin o a b => .bin o a.expr b.expr

/-- The tokens of a printed expression. -/
def KExpr.toks : KExpr → List Ref.Tok
  | .lit n => [.word (decimal n)]
  | .reg r => [.word (regName r)]
  | .bin o a b => .lp :: a.toks ++ (.op o :: b.toks ++ [.rp])

/-- The tokens so far, the open word included. -/
def flush (st : List Ref.Tok × List Char) : List Ref.Tok := if st.2.isEmpty then st.1 else .word st.2 :: st.1

theorem foldl_tokStep_word {w : List Char} (hw : ∀ c ∈ w, isWordChar c = true) (ts : List Ref.Tok) (v : List Char) :
    w.foldl tokStep (ts, v) = (ts, v ++ w) := by
  induction w generalizing v with
  | nil => rw [List.append_nil]; rfl
  | cons c w ih =>
    rw [List.foldl_cons, tokStep, if_pos (hw c List.mem_cons_self), ih fun x hx => hw x (List.mem_cons_of_mem c hx),
      List.append_assoc]
    rfl

theorem tokStep_flush {c : Char} (hc : isWordChar c = false) (st : List Ref.Tok × List Char) :
    tokStep st c = tokStep (flush st, []) c := by
  simp only [tokStep, hc, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, flush]

theorem tokStep_space (ts : List Ref.Tok) : tokStep (ts, []) ' ' = (ts, []) := rfl
theorem tokStep_lp (ts : List Ref.Tok) : tokStep (ts, []) '(' = (.lp :: ts, []) := rfl
theorem tokStep_rp (ts : List Ref.Tok) : tokStep (ts, []) ')' = (.rp :: ts, []) := rfl
theorem tokStep_op (o : ArithOp) (ts : List Ref.Tok) : tokStep (ts, []) (opSign o) = (.op o :: ts, []) := by
  cases o <;> rfl
theorem isWordChar_opSign (o : ArithOp) : isWordChar (opSign o) = false := by cases o <;> rfl

theorem flush_word {w : List Char} (hw : w ≠ []) (ts : List Ref.Tok) : flush (ts, w) = .word w :: ts := by
  cases w with
  | nil => exact absurd rfl hw
  | cons c w => rfl

theorem foldl_text (e : KExpr) (ts : List Ref.Tok) :
    flush (e.text.foldl tokStep (ts, [])) = e.toks.reverse ++ ts := by
  induction e generalizing ts with
  | lit n =>
    rw [KExpr.text, foldl_tokStep_word (isWordChar_decimal n)]
    exact flush_word (decimal_ne_nil n) ts
  | reg r =>
    rw [KExpr.text, foldl_tokStep_word (isWordChar_regName r)]
    exact flush_word (List.cons_ne_nil _ _) ts
  | bin o a b iha ihb =>
    have h : (KExpr.bin o a b).text = '(' :: (a.text ++ ([' ', opSign o, ' '] ++ (b.text ++ [')']))) := by
      simp only [KExpr.text, List.cons_append, List.append_assoc, List.nil_append]
    rw [h, List.foldl_cons, tokStep_lp, List.foldl_append, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [tokStep_flush rfl (a.text.foldl tokStep (.lp :: ts, [])), iha, tokStep_space, tokStep_op, tokStep_space,
      tokStep_flush rfl (b.text.foldl tokStep _), ihb, tokStep_rp]
    simp only [flush, List.isEmpty_nil, ↓reduceIte, KExpr.toks, List.reverse_cons, List.reverse_append,
      List.append_assoc, List.cons_append, List.nil_append, List.reverse_nil]

theorem tokenize_text (e : KExpr) : tokenize (' ' :: e.text) = e.toks := by
  show (flush (e.text.foldl tokStep (tokStep ([], []) ' '))).reverse = _
  rw [tokStep_space, foldl_text, List.append_nil, List.reverse_reverse]

/-- How deep the parser has to go for an expression. -/
def KExpr.height : KExpr → Nat
  | .lit _ | .reg _ => 0
  | .bin _ a b => 1 + max a.height (1 + b.height)

theorem KExpr.height_lt (e : KExpr) : e.height < e.toks.length := by
  induction e with
  | lit n => exact Nat.one_pos
  | reg r => exact Nat.one_pos
  | bin o a b iha ihb =>
    simp only [height, toks, List.length_append, List.length_cons, List.length_nil]
    omega

theorem wordExpr_decimal (n : Nat) : wordExpr (decimal n) = .lit n := by simp only [wordExpr, natWord_decimal]
theorem wordExpr_regName (r : Nat) : wordExpr (regName r) = .reg (regName r) := by
  simp only [wordExpr, natWord_regName]

theorem climb_rp (sub : Nat → List Ref.Tok → Option (Expr × List Ref.Tok)) (n mp : Nat) (e : Expr)
    (r : List Ref.Tok) : climb sub (n + 1) mp e (.rp :: r) = some (e, .rp :: r) := rfl

theorem climb_op {sub : Nat → List Ref.Tok → Option (Expr × List Ref.Tok)} {n : Nat} {o : ArithOp} {e e' : Expr}
    {r r' : List Ref.Tok} (h : sub (o.prec + 1) r = some (e', r')) :
    climb sub (n + 1) 0 e (.op o :: r) = climb sub n 0 (.bin o e e') r' := by
  simp only [climb, Nat.not_lt_zero, ↓reduceIte, h]

theorem parseExpr_lp {f mp : Nat} {e : Expr} {r r' : List Ref.Tok} (h : parseExpr f 0 r = some (e, .rp :: r')) :
    parseExpr (f + 1) mp (.lp :: r) = climb (fun mp ts => parseExpr f mp ts) (r'.length + 1) mp e r' := by
  simp only [parseExpr, h]

theorem parseExpr_toks (e : KExpr) : ∀ (fuel mp : Nat) (rest : List Ref.Tok), e.height ≤ fuel →
    parseExpr (fuel + 1) mp (e.toks ++ rest) = climb (fun mp ts => parseExpr fuel mp ts) (rest.length + 1) mp e.expr
      rest := by
  induction e with
  | lit n =>
    intro fuel mp rest _
    simp only [KExpr.toks, List.cons_append, List.nil_append, parseExpr, wordExpr_decimal, KExpr.expr]
  | reg r =>
    intro fuel mp rest _
    simp only [KExpr.toks, List.cons_append, List.nil_append, parseExpr, wordExpr_regName, KExpr.expr]
  | bin o a b iha ihb =>
    intro fuel mp rest hf
    simp only [KExpr.height] at hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 + 1 := ⟨fuel - 2, by omega⟩
    have hb := (ihb f (o.prec + 1) (.rp :: rest) (by omega)).trans (climb_rp _ _ _ _ _)
    have ha := iha (f + 1) 0 (.op o :: (b.toks ++ (.rp :: rest))) (by omega)
    rw [climb_op hb] at ha
    have hl : (Ref.Tok.op o :: (b.toks ++ (.rp :: rest))).length = (b.toks ++ rest).length + 1 + 1 := by
      simp only [List.length_cons, List.length_append]
      omega
    rw [hl, climb_rp] at ha
    have he : (KExpr.bin o a b).toks ++ rest = .lp :: (a.toks ++ (.op o :: (b.toks ++ (.rp :: rest)))) := by
      simp only [KExpr.toks, List.cons_append, List.append_assoc, List.nil_append]
    rw [he, parseExpr_lp ha]
    rfl

theorem parseWholeExpr_text (e : KExpr) : parseWholeExpr (' ' :: e.text) = some e.expr := by
  have h := parseExpr_toks e e.toks.length 0 [] (Nat.le_of_lt e.height_lt)
  rw [List.append_nil] at h
  simp only [parseWholeExpr, tokenize_text, h]
  rfl

end Gabbro.Core.Lang.M0a
