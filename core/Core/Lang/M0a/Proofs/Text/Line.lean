module

public import Core.Lang.M0a.Proofs.Text.Expr
public import Core.Lang.M0a.Proofs.Text.Extra
public import Core.Lang.M0a.Proofs.Text.Strip

/-
  Each line of the code tree reads as its form.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The form a line reads as. -/
def KLine.form : KLine → LineForm
  | .set r e => .assign (.name (regName r)) e.expr
  | .atom a => .atom a.stmt
  | .ifL r => .ifL (.name (regName r))
  | .elseL => .elseL
  | .whileL r => .whileL (.name (regName r))
  | .endL => .endL

/-- A word of letters and digits. -/
def Alnum (w : List Char) : Prop := w ≠ [] ∧ ∀ c ∈ w, c.isAlphanum = true

theorem Alnum.reg (r : Nat) : Alnum (regName r) := ⟨List.cons_ne_nil _ _, isAlphanum_regName r⟩
theorem Alnum.dec (n : Nat) : Alnum (decimal n) := ⟨decimal_ne_nil n, isAlphanum_decimal n⟩
theorem Alnum.lit {w : List Char} (h : (!w.isEmpty && w.all Char.isAlphanum) = true) : Alnum w := by
  rw [Bool.and_eq_true] at h
  refine ⟨?_, fun c hc => List.all_eq_true.mp h.2 c hc⟩
  rintro rfl
  exact Bool.false_ne_true h.1

theorem ne_of_alnum {c d : Char} (h : c.isAlphanum = true) (hd : d.isAlphanum = false) : c ≠ d := by
  rintro rfl
  exact Bool.false_ne_true (hd.symm.trans h)

/-- The characters of a line of words: letters, digits, spaces. -/
def Wordy (cs : List Char) : Prop := ∀ c ∈ cs, c = ' ' ∨ c.isAlphanum = true

theorem Wordy.join {ws : List (List Char)} (h : ∀ w ∈ ws, Alnum w) : Wordy (joinWords ws) := by
  intro c hc
  rcases mem_joinWords hc with hc | ⟨w, hw, hc⟩
  · exact .inl hc
  · exact .inr ((h w hw).2 c hc)

theorem contains_false {cs : List Char} {d : Char} (h : ∀ c ∈ cs, c ≠ d) : cs.contains d = false := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]
  exact fun hd => h d hd rfl

theorem Wordy.ne {cs : List Char} (h : Wordy cs) {d : Char} (hd : d.isAlphanum = false) (hs : ' ' ≠ d) :
    ∀ c ∈ cs, c ≠ d := by
  intro c hc
  rcases h c hc with rfl | hc
  · exact hs
  · exact ne_of_alnum hc hd

theorem Wordy.all {cs : List Char} (h : Wordy cs) : cs.all (fun ch => isWordChar ch || isSepChar ch) = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  rcases h c hc with rfl | hc
  · rfl
  · rw [isWordChar_of_isAlphanum hc, Bool.true_or]

theorem splitChars_words {ws : List (List Char)} (h : ∀ w ∈ ws, Alnum w) :
    splitChars (fun ch => !isWordChar ch) (joinWords ws) = ws := by
  refine splitChars_joinWords_gen rfl fun w hw => ⟨(h w hw).1, fun c hc => ?_⟩
  rw [isWordChar_of_isAlphanum ((h w hw).2 c hc)]
  exact Bool.false_ne_true

/-- One step of `splitChars`. -/
def pieceStep (sep : Char → Bool) (ch : Char) (acc : List (List Char)) : List (List Char) :=
  if sep ch then [] :: acc else
    match acc with
    | [] => [[ch]]
    | w :: ws => (ch :: w) :: ws

theorem pieceStep_sep {sep : Char → Bool} {c : Char} (h : sep c = true) (acc : List (List Char)) :
    pieceStep sep c acc = [] :: acc := if_pos h

theorem pieceStep_word {sep : Char → Bool} {c : Char} (h : ¬ sep c = true) (w : List Char) (ws : List (List Char)) :
    pieceStep sep c (w :: ws) = (c :: w) :: ws := if_neg h

theorem splitChars_eq (sep : Char → Bool) (cs : List Char) :
    splitChars sep cs = (cs.foldr (pieceStep sep) [[]]).filter fun w => !w.isEmpty := rfl

theorem foldr_pieceStep_seps {sep : Char → Bool} : ∀ {b : List Char}, b.all sep = true →
    ∃ n, b.foldr (pieceStep sep) [[]] = List.replicate (n + 1) []
  | [], _ => ⟨0, rfl⟩
  | c :: b, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨n, hn⟩ := foldr_pieceStep_seps h.2
    refine ⟨n + 1, ?_⟩
    rw [List.foldr_cons, hn, pieceStep_sep h.1]
    rfl

theorem foldr_pieceStep_replicate (sep : Char → Bool) (n : Nat) : ∀ a : List Char, ∃ w ws,
    a.foldr (pieceStep sep) [[]] = w :: ws ∧
      a.foldr (pieceStep sep) (List.replicate (n + 1) []) = w :: (ws ++ List.replicate n [])
  | [] => ⟨[], [], rfl, rfl⟩
  | c :: a => by
    obtain ⟨w, ws, h1, h2⟩ := foldr_pieceStep_replicate sep n a
    by_cases hc : sep c = true
    · refine ⟨[], w :: ws, ?_, ?_⟩
      · rw [List.foldr_cons, h1, pieceStep_sep hc]
      · rw [List.foldr_cons, h2, pieceStep_sep hc]
        rfl
    · refine ⟨c :: w, ws, ?_, ?_⟩
      · rw [List.foldr_cons, h1, pieceStep_word hc]
      · rw [List.foldr_cons, h2, pieceStep_word hc]

theorem splitChars_append_seps {sep : Char → Bool} {a b : List Char} (hb : b.all sep = true) :
    splitChars sep (a ++ b) = splitChars sep a := by
  obtain ⟨n, hn⟩ := foldr_pieceStep_seps hb
  obtain ⟨w, ws, h1, h2⟩ := foldr_pieceStep_replicate sep n a
  have hnil : (List.replicate n ([] : List Char)).filter (fun w => !w.isEmpty) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by rw [List.eq_of_mem_replicate hx]; exact Bool.false_ne_true
  rw [splitChars_eq, splitChars_eq, List.foldr_append, hn, h1, h2, List.filter_cons, List.filter_cons,
    List.filter_append, hnil, List.append_nil]

theorem joinWords_one (w : List Char) : joinWords [w] = w := by
  simp only [joinWords, List.isEmpty_nil, ↓reduceIte, List.append_nil]

/-- A line of words that names a statement reads as it. -/
theorem classifyLine_words {ws : List (List Char)} {s : Stmt} (h : ∀ w ∈ ws, Alnum w)
    (hs : parseLineWords ws = some s) : classifyLine (joinWords ws) = .atom s := by
  have hw := Wordy.join h
  simp only [classifyLine, contains_false (hw.ne (d := '{') rfl (cne rfl)),
    contains_false (hw.ne (d := '}') rfl (cne rfl)), contains_false (hw.ne (d := '=') rfl (cne rfl)), hw.all,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, parseLine, splitChars_words h, hs]

theorem parseOperand_regName (r : Nat) : parseOperand (regName r) = .name (regName r) := by
  simp only [parseOperand, natWord_regName]

theorem natWord_zero : natWord ['0'] = some 0 := rfl
theorem natWord_one : natWord ['1'] = some 1 := rfl

theorem execFlag_zero (a b c : List Char) :
    execFlag [a, b, c, ['0'], ['0'], ['0']] = (false, [a, b, c, ['0'], ['0'], ['0']]) := by
  simp only [execFlag, List.getLast?_cons_cons, List.getLast?_singleton, beq_iff_eq, String.reduceToList,
    List.cons.injEq, Char.reduceEq, false_and, ↓reduceIte]

theorem parseLineWords_atom (a : Atom) : parseLineWords a.words = some a.stmt := by
  cases a
  case more x _ => exact parseLineWords_extra x
  all_goals
  simp only [Atom.words, parseLineWords, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq,
    List.cons_ne_nil, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
    execFlag_zero, parseOperand_regName, natWord_decimal, decimal_zero, decimal_one, ite_true, ite_false, ↓reduceIte] <;> rfl

theorem alnum_atom (a : Atom) : ∀ w ∈ a.words, Alnum w := by
  cases a
  case more x _ => exact alnum_extra x
  all_goals
  simp only [Atom.words, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
  repeat' (first | exact Alnum.reg _ | exact Alnum.dec _ | exact Alnum.lit rfl | apply And.intro)

theorem classifyLine_atom (a : Atom) : classifyLine (joinWords a.words) = .atom a.stmt :=
  classifyLine_words (alnum_atom a) (parseLineWords_atom a)

/-- The words `w r {`. -/
theorem classifyLine_open {w : List Char} (hw : Alnum w) (r : Nat) :
    classifyLine (joinWords [w, regName r] ++ [' ', '{']) = blockForm 1 0 [w, regName r] := by
  have hws : ∀ x ∈ [w, regName r], Alnum x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hw, .reg r⟩
  have hc := Wordy.join hws
  have h1 := hc.ne (d := '{') rfl (cne rfl)
  have h2 := hc.ne (d := '}') rfl (cne rfl)
  have hsplit : splitChars (fun ch => !isWordChar ch) (joinWords [w, regName r] ++ [' ', '{']) = [w, regName r] := by
    rw [splitChars_append_seps rfl, splitChars_words hws]
  have hopen : (joinWords [w, regName r] ++ [' ', '{']).contains '{' = true :=
    List.contains_iff_mem.mpr (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hclose : (joinWords [w, regName r] ++ [' ', '{']).contains '}' = false := by
    refine contains_false fun c h => ?_
    rcases List.mem_append.mp h with h | h
    · exact h2 c h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact cne rfl
  have hlast : ((joinWords [w, regName r] ++ [' ', '{']).filter fun ch => !isSepChar ch).getLast? = some '{' := by
    rw [List.filter_append, show ([' ', '{'].filter fun ch => !isSepChar ch) = ['{'] from rfl, List.getLast?_append]
    rfl
  have hall : (joinWords [w, regName r] ++ [' ', '{']).all
      (fun ch => isWordChar ch || isSepChar ch || ch == '{' || ch == '}') = true := by
    rw [List.all_append, Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr fun c h => ?_, rfl⟩
    rw [List.all_eq_true.mp hc.all c h, Bool.true_or, Bool.true_or]
  have hn1 : (joinWords [w, regName r] ++ [' ', '{']).countP (· == '{') = 1 := by
    rw [List.countP_append, List.countP_eq_zero.mpr fun c h => by rw [beq_iff_eq]; exact h1 c h]
    rfl
  have hn2 : (joinWords [w, regName r] ++ [' ', '{']).countP (· == '}') = 0 := by
    rw [List.countP_append, List.countP_eq_zero.mpr fun c h => by rw [beq_iff_eq]; exact h2 c h]
    rfl
  simp only [classifyLine, hopen, hclose, hall, hlast, hn1, hn2, hsplit, Bool.or_false, ↓reduceIte, Bool.not_true,
    Bool.false_or, beq_self_eq_true, Bool.not_false, Bool.true_or, Bool.and_self]

/-- The characters of an expression. -/
theorem mem_exprText (e : KExpr) : ∀ c ∈ e.text, c.isAlphanum = true ∨ c = ' ' ∨ c = '(' ∨ c = ')' ∨
    ∃ o, c = opSign o := by
  induction e with
  | lit n => exact fun c hc => .inl (isAlphanum_decimal n c hc)
  | reg r => exact fun c hc => .inl (isAlphanum_regName r c hc)
  | bin o a b iha ihb =>
    intro c hc
    simp only [KExpr.text, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ((rfl | hc) | rfl | rfl | rfl | hc) | rfl
    · exact .inr (.inr (.inl rfl))
    · exact iha c hc
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (.inr ⟨o, rfl⟩)))
    · exact .inr (.inl rfl)
    · exact ihb c hc
    · exact .inr (.inr (.inr (.inl rfl)))

theorem exprText_ne (e : KExpr) {d : Char} (hd : d.isAlphanum = false) (h1 : ' ' ≠ d) (h2 : '(' ≠ d) (h3 : ')' ≠ d)
    (h4 : ∀ o, opSign o ≠ d) : ∀ c ∈ e.text, c ≠ d := by
  intro c hc
  rcases mem_exprText e c hc with h | rfl | rfl | rfl | ⟨o, rfl⟩
  · exact ne_of_alnum h hd
  · exact h1
  · exact h2
  · exact h3
  · exact h4 o

theorem takeWhile_append_stop {p : Char → Bool} {a b : List Char} {c : Char} (ha : ∀ x ∈ a, p x = true)
    (hc : p c = false) : (a ++ c :: b).takeWhile p = a ∧ (a ++ c :: b).dropWhile p = c :: b := by
  induction a with
  | nil => simp only [List.nil_append, List.takeWhile_cons, List.dropWhile_cons, hc, Bool.false_eq_true, ↓reduceIte,
      and_self]
  | cons x a ih =>
    have ih := ih fun y hy => ha y (List.mem_cons_of_mem x hy)
    simp only [List.cons_append, List.takeWhile_cons, List.dropWhile_cons, ha x List.mem_cons_self, ↓reduceIte, ih,
      and_self]

theorem classifyLine_set (r : Nat) (e : KExpr) :
    classifyLine (KLine.set r e).text = .assign (.name (regName r)) e.expr := by
  have ht : (KLine.set r e).text = (regName r ++ [' ']) ++ '=' :: (' ' :: e.text) := by
    simp only [KLine.text, List.append_assoc, List.cons_append, List.nil_append]
  have hne : ∀ {d : Char}, d.isAlphanum = false → ' ' ≠ d → ∀ c ∈ regName r ++ [' '], c ≠ d := by
    intro d hd hs c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ne_of_alnum (isAlphanum_regName r c hc) hd
    · rw [List.mem_singleton.mp hc]
      exact hs
  have hno : ∀ {d : Char}, d.isAlphanum = false → ' ' ≠ d → '=' ≠ d → '(' ≠ d → ')' ≠ d → (∀ o, opSign o ≠ d) →
      (KLine.set r e).text.contains d = false := by
    intro d hd h1 h2 h3 h4 h5
    refine contains_false fun c hc => ?_
    rw [ht] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hne hd h1 c hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact h2
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact h1
        · exact exprText_ne e hd h1 h3 h4 h5 c hc
  have h1 := hno (d := '{') rfl (cne rfl) (cne rfl) (cne rfl) (cne rfl) (by intro o; cases o <;> exact cne rfl)
  have h2 := hno (d := '}') rfl (cne rfl) (cne rfl) (cne rfl) (cne rfl) (by intro o; cases o <;> exact cne rfl)
  have h3 : (KLine.set r e).text.contains '=' = true := by
    rw [ht]
    exact List.contains_iff_mem.mpr (List.mem_append_right _ List.mem_cons_self)
  have hstop := takeWhile_append_stop (p := (· != '=')) (b := ' ' :: e.text) (c := '=')
    (fun c hc => bne_iff_ne.mpr (hne (d := '=') rfl (cne rfl) c hc)) rfl
  rw [← ht] at hstop
  have hwords : splitChars (fun ch => !isWordChar ch) (regName r ++ [' ']) = [regName r] := by
    have h := splitChars_words (ws := [regName r]) fun w hw => by rw [List.mem_singleton.mp hw]; exact .reg r
    rw [joinWords_one] at h
    rw [splitChars_append_seps rfl, h]
  have hall : (regName r ++ [' ']).all (fun ch => isWordChar ch || isSepChar ch) = true := by
    rw [List.all_append, Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr fun c h => ?_, rfl⟩
    rw [isWordChar_regName r c h, Bool.true_or]
  simp only [classifyLine, h1, h2, h3, hstop, hwords, hall, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    List.drop_succ_cons, List.drop_zero, parseWholeExpr_text, parseOperand_regName]

theorem blockForm_open (w r : List Char) : blockForm 1 0 [w, r] =
    if w == "if".toList then .ifL (parseOperand r)
    else if w == "while".toList then .whileL (parseOperand r) else .bad := rfl

theorem classifyLine_text (l : KLine) : classifyLine l.text = l.form := by
  cases l with
  | set r e => exact classifyLine_set r e
  | atom a => exact classifyLine_atom a
  | ifL r =>
    refine (congrArg classifyLine ?_).trans ((classifyLine_open (w := ['i', 'f']) (.lit rfl) r).trans ?_)
    · simp only [KLine.text, joinWords, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, List.cons_append, List.nil_append]
    · simp only [blockForm_open, String.reduceToList, beq_self_eq_true, ↓reduceIte, parseOperand_regName, KLine.form]
  | whileL r =>
    refine (congrArg classifyLine ?_).trans
      ((classifyLine_open (w := ['w', 'h', 'i', 'l', 'e']) (.lit rfl) r).trans ?_)
    · simp only [KLine.text, joinWords, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, List.cons_append, List.nil_append]
    · simp only [blockForm_open, String.reduceToList, beq_iff_eq, List.cons.injEq, Char.reduceEq, false_and, ↓reduceIte,
        parseOperand_regName, KLine.form]
  | elseL => rfl
  | endL => rfl

end Gabbro.Core.Lang.M0a
