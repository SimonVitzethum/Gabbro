module

public import Core.Lang.M0a.Proofs.Place.Code

/-
  Different registers of a tree elaborate to different machine registers, below the intermediate ones.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem splitChars_sep_append {sep : Char → Bool} {c : Char} (hc : sep c = true) (a b : List Char) :
    splitChars sep (a ++ c :: b) = splitChars sep a ++ splitChars sep b := by
  have h : ∀ (a : List Char) (acc : List (List Char)), ∃ w ws, a.foldr (pieceStep sep) [[]] = w :: ws ∧
      a.foldr (pieceStep sep) ([] :: acc) = w :: (ws ++ acc) := by
    intro a acc
    induction a with
    | nil => exact ⟨[], [], rfl, rfl⟩
    | cons d a ih =>
      obtain ⟨w, ws, h1, h2⟩ := ih
      by_cases hd : sep d = true
      · exact ⟨[], w :: ws, by rw [List.foldr_cons, h1, pieceStep_sep hd],
          by rw [List.foldr_cons, h2, pieceStep_sep hd]; rfl⟩
      · exact ⟨d :: w, ws, by rw [List.foldr_cons, h1, pieceStep_word hd],
          by rw [List.foldr_cons, h2, pieceStep_word hd]⟩
  obtain ⟨w, ws, h1, h2⟩ := h a (b.foldr (pieceStep sep) [[]])
  rw [splitChars_eq, splitChars_eq, splitChars_eq, List.foldr_append, List.foldr_cons, pieceStep_sep hc, h1, h2,
    ← List.filter_append]
  rfl

/-- The words of a piece of text, as the register table reads them. -/
abbrev pieces (cs : List Char) : List (List Char) := splitChars (fun ch => !isWordChar ch) cs

theorem pieces_reg (r : Nat) : pieces (regName r) = [regName r] := by
  have h := splitChars_words (ws := [regName r]) fun w hw => by rw [List.mem_singleton.mp hw]; exact .reg r
  rwa [joinWords_one] at h

theorem mem_pieces_reg (r : Nat) : regName r ∈ pieces (regName r) := by
  rw [pieces_reg]
  exact List.mem_singleton.mpr rfl

theorem isWordChar_op (o : ArithOp) : (!isWordChar (opSign o)) = true := by cases o <;> rfl

theorem mem_pieces_expr (e : KExpr) : ∀ r ∈ e.regs, regName r ∈ pieces e.text := by
  induction e with
  | lit n => intro r hr; cases hr
  | reg s =>
    intro r hr
    rw [List.mem_singleton.mp hr, KExpr.text, pieces_reg]
    exact List.mem_singleton.mpr rfl
  | bin o a b iha ihb =>
    intro r hr
    have h : (KExpr.bin o a b).text = [] ++ '(' :: (a.text ++ ' ' :: ([] ++ opSign o :: ([] ++ ' ' ::
      (b.text ++ ')' :: [])))) := by
      simp only [KExpr.text, List.cons_append, List.append_assoc, List.nil_append]
    rw [h, pieces, splitChars_sep_append rfl, splitChars_sep_append rfl, splitChars_sep_append (isWordChar_op o),
      splitChars_sep_append rfl, splitChars_sep_append rfl]
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_right _ (List.mem_append_left _ (iha r hr))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (ihb r hr)))))

theorem mem_pieces_line (l : KLine) : ∀ r ∈ l.regs, regName r ∈ pieces l.text := by
  cases l with
  | set s e =>
    intro r hr
    rw [show (KLine.set s e).text = regName s ++ ' ' :: ([] ++ '=' :: ([] ++ ' ' :: e.text)) from rfl, pieces,
      splitChars_sep_append rfl, splitChars_sep_append rfl, splitChars_sep_append rfl]
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_append_left _ (mem_pieces_reg _)
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (mem_pieces_expr e r hr)))
  | atom a =>
    intro r hr
    rw [KLine.text, pieces, splitChars_words (alnum_atom a)]
    cases a
    case more x _ =>
      cases x <;>
        simp only [KLine.regs, Atom.reads, Atom.writes, Extra.reads, Extra.writes, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, false_or] at hr <;>
        simp only [Atom.words, Extra.words, Extra.stmt, printStmt, rmwWords, List.cons_append, List.nil_append, opReg,
            printOperand, optSuffix, printOptOperand,
          List.mem_cons] <;>
        first
          | exact hr.elim
          | (rcases hr with hr | hr | hr | hr <;> rw [hr] <;> simp only [true_or, or_true])
          | (rcases hr with (hr | hr | hr) | hr <;> rw [hr] <;> simp only [true_or, or_true])
          | (rcases hr with hr | hr | hr <;> rw [hr] <;> simp only [true_or, or_true])
          | (rcases hr with (hr | hr) | hr <;> rw [hr] <;> simp only [true_or, or_true])
          | (rcases hr with hr | hr <;> rw [hr] <;> simp only [true_or, or_true])
          | (rw [hr]; simp only [true_or, or_true])
    all_goals
    simp only [KLine.regs, Atom.reads, Atom.writes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      false_or] at hr <;>
    simp only [Atom.words, List.mem_cons]
    all_goals first
      | exact hr.elim
      | (rcases hr with hr | hr | hr <;> rw [hr] <;>
          simp only [true_or, or_true])
      | (rcases hr with hr | hr <;> rw [hr] <;> simp only [true_or, or_true])
      | (rcases hr with (hr | hr) | hr <;> rw [hr] <;> simp only [true_or, or_true])
      | (rw [hr]; simp only [true_or, or_true])
  | ifL s =>
    intro r hr
    rw [List.mem_singleton.mp hr, show (KLine.ifL s).text = ['i', 'f'] ++ ' ' :: (regName s ++ ' ' :: ['{']) from rfl,
      pieces, splitChars_sep_append rfl, splitChars_sep_append rfl]
    exact List.mem_append_right _ (List.mem_append_left _ (mem_pieces_reg _))
  | whileL s =>
    intro r hr
    rw [List.mem_singleton.mp hr,
      show (KLine.whileL s).text = ['w', 'h', 'i', 'l', 'e'] ++ ' ' :: (regName s ++ ' ' :: ['{']) from rfl,
      pieces, splitChars_sep_append rfl, splitChars_sep_append rfl]
    exact List.mem_append_right _ (List.mem_append_left _ (mem_pieces_reg _))
  | elseL | endL => intro r hr; cases hr

/-- The table of names: each word at its first appearance. -/
def addNew (acc : List (List Char)) (w : List Char) : List (List Char) := if acc.contains w then acc else acc ++ [w]

theorem mem_foldl_addNew (ws : List (List Char)) : ∀ (acc : List (List Char)) (w : List Char),
    w ∈ ws.foldl addNew acc ↔ w ∈ acc ∨ w ∈ ws := by
  induction ws with
  | nil => exact fun acc w => by simp only [List.foldl_nil, List.not_mem_nil, or_false]
  | cons x ws ih =>
    intro acc w
    rw [List.foldl_cons, ih, addNew]
    split
    · rename_i hx
      rw [List.contains_iff_mem] at hx
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem x h)
      · rintro (h | h)
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl hx
          · exact .inr h
    · rw [List.mem_append, List.mem_singleton, List.mem_cons, or_assoc]

theorem length_foldl_addNew (ws : List (List Char)) : ∀ acc, (ws.foldl addNew acc).length ≤ acc.length + ws.length := by
  induction ws with
  | nil => exact fun _ => Nat.le_refl _
  | cons x ws ih =>
    intro acc
    rw [List.foldl_cons, List.length_cons]
    refine (ih _).trans ?_
    rw [addNew]
    split
    · omega
    · rw [List.length_append, List.length_singleton]
      omega

theorem regNames_core {h : List HLine} (hh : h ≠ []) (k : KCode) :
    regNames (coreText h k) = (k.lines.flatMap fun l => pieces l.text).foldl addNew [] := by
  have : regNames (coreText h k) = ((((splitChars (· == '\n') (stripText 0 (coreText h k).toList)).dropWhile
      headerLine).flatMap pieces).foldl addNew []) := rfl
  rw [this, pieces_core hh, dropWhile_core, List.flatMap_map]

/-- The registers of a tree are among the names of its text. -/
theorem mem_namedRegs {h : List HLine} (hh : h ≠ []) {k : KCode} {r : Nat} (hr : r ∈ k.regs) :
    regName r ∈ namedRegs (coreText h k) := by
  obtain ⟨l, hl, hr⟩ := List.mem_flatMap.mp hr
  rw [namedRegs, regNames_core hh]
  exact List.mem_append_right _ ((mem_foldl_addNew _ _ _).mpr (.inr (List.mem_flatMap.mpr
    ⟨l, hl, mem_pieces_line l r hr⟩)))

theorem wordReg_lt {h : List HLine} (hh : h ≠ []) {k : KCode} {r : Nat} (hr : r ∈ k.regs) :
    wordReg (coreText h k) r < (namedRegs (coreText h k)).length :=
  List.findIdx_lt_length_of_exists ⟨_, mem_namedRegs hh hr, beq_self_eq_true _⟩

theorem getElem?_wordReg {h : List HLine} (hh : h ≠ []) {k : KCode} {r : Nat} (hr : r ∈ k.regs) :
    (namedRegs (coreText h k))[wordReg (coreText h k) r]? = some (regName r) := by
  have h1 := List.findIdx_getElem (w := wordReg_lt hh hr)
  rw [List.getElem?_eq_getElem (wordReg_lt hh hr)]
  exact congrArg some (beq_iff_eq.mp h1)

theorem wordReg_inj {h : List HLine} (hh : h ≠ []) {k : KCode} {r s : Nat} (hr : r ∈ k.regs) (hs : s ∈ k.regs)
    (he : wordReg (coreText h k) r = wordReg (coreText h k) s) : r = s := by
  have h1 := getElem?_wordReg hh hr
  rw [he, getElem?_wordReg hh hs] at h1
  exact (regName_inj (Option.some.inj h1)).symm

/-- The intermediate registers lie above those of the text. -/
theorem wordReg_lt_tempBase {h : List HLine} (hh : h ≠ []) {k : KCode} {r : Nat} (hr : r ∈ k.regs) :
    wordReg (coreText h k) r < tempBase (coreText h k) :=
  Nat.lt_succ_of_lt (wordReg_lt hh hr)

end Gabbro.Core.Lang.M0a
