module

public import Core.Lang.M0a.Proofs.Text.Ruled
public import Core.Lang.M0a.Proofs.Text.Line

/-
  The lines of the header read as their declarations, and no line of the code is a header line.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem not_isSepChar {c : Char} (h : c.isAlphanum = true) : isSepChar c = false := by
  simp only [isSepChar, isWordChar_of_isAlphanum h, Bool.not_true, Bool.false_and]

theorem wordsOf_words {ws : List (List Char)} (h : ∀ w ∈ ws, Alnum w) : wordsOf (joinWords ws) = ws := by
  refine splitChars_joinWords_gen (sep := isSepChar) rfl fun w hw => ⟨(h w hw).1, fun c hc => ?_⟩
  rw [not_isSepChar ((h w hw).2 c hc)]
  exact Bool.false_ne_true

theorem alnum_head (l : HLine) : ∀ w ∈ l.words, Alnum w := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .lit rfl
  · rcases List.mem_cons.mp hw with rfl | hw
    · cases l with
      | more d hd => obtain ⟨c, l, n, rfl⟩ := decl_ruled hd; exact .lit rfl
      | _ => exact .lit rfl
    · obtain ⟨n, _, rfl⟩ := List.mem_map.mp hw
      exact .dec n

theorem declOfWords_one {k : List Char} (n : Nat) (hk : k = "row".toList ∨ k = "confined".toList) :
    declOfWords [k, decimal n] = some (.row (if k = "row".toList then n else 32 * n)) := by
  rcases hk with rfl | rfl <;>
  simp only [declOfWords, natOfChars_decimal, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq,
    List.cons_ne_nil, and_false, false_and, and_true, ↓reduceIte]

theorem all_decimal (ns : List Nat) : ((ns.map decimal).map natOfChars) = ns.map some := by
  rw [List.map_map]
  exact List.map_congr_left fun n _ => natOfChars_decimal n

theorem all_some (ns : List Nat) : (ns.map some).all Option.isSome = true ∧ (ns.map some).filterMap id = ns := by
  induction ns with
  | nil => exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.all_cons, ih.1]
      rfl
    · rw [List.map_cons, List.filterMap_cons]
      exact congrArg (n :: ·) ih.2

theorem declList_sends (c : Nat) (ns : List Nat) :
    declList "sends".toList ((c :: ns).map decimal) = some (.sends c ns) := by
  simp only [declList, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, List.cons_ne_nil, and_false,
    false_and, ↓reduceIte, Bool.or_eq_true, true_or, natOfChars_decimal, all_decimal, List.map_cons, (all_some ns).1, (all_some ns).2]

theorem declList_asks (c : Nat) (ns : List Nat) :
    declList "asks".toList ((c :: ns).map decimal) = some (.asks c ns) := by
  simp only [declList, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, List.cons_ne_nil, and_false,
    false_and, ↓reduceIte, Bool.or_eq_true, or_true, natOfChars_decimal, all_decimal, List.map_cons, (all_some ns).1, (all_some ns).2]

/-- A word with no one-, two- or three-number form of its own. -/
theorem declOfWords_list {k : List Char} (hk : k = "sends".toList ∨ k = "asks".toList) (ns : List Nat) :
    declOfWords (k :: ns.map decimal) = declList k (ns.map decimal) := by
  rcases hk with rfl | rfl
  all_goals
    match ns with
    | [] => simp only [declOfWords, List.map_nil, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq,
        false_and, and_false, ↓reduceIte]
    | [a] => simp only [declOfWords, List.map_nil, List.map_cons, natOfChars_decimal, beq_iff_eq, String.reduceToList,
        List.cons.injEq, Char.reduceEq, false_and, and_false, ↓reduceIte]
    | [a, b] => simp only [declOfWords, List.map_nil, List.map_cons, natOfChars_decimal, beq_iff_eq,
        String.reduceToList, List.cons.injEq, Char.reduceEq, false_and, and_false, ↓reduceIte]
    | a :: b :: c :: r => rfl

theorem declOfWords_head (l : HLine) : declOfWords (l.parts.1 :: l.parts.2.map decimal) = some l.toDecl := by
  cases l with
  | row i => exact declOfWords_one i (.inl rfl)
  | confined p =>
    refine (declOfWords_one p (.inr rfl)).trans ?_
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq, false_and, ↓reduceIte, HLine.toDecl]
  | sends c ns => exact (declOfWords_list (.inl rfl) (c :: ns)).trans (declList_sends c ns)
  | asks c ns => exact (declOfWords_list (.inr rfl) (c :: ns)).trans (declList_asks c ns)
  | channel n p l =>
    simp only [HLine.parts, List.map_cons, List.map_nil, declOfWords, declList, beq_iff_eq, String.reduceToList,
      List.cons.injEq, Char.reduceEq, List.cons_ne_nil, and_false, false_and, ↓reduceIte, natOfChars_decimal,
      HLine.toDecl, Bool.or_eq_true, or_false]
  | more d h =>
    obtain ⟨c, l, n, rfl⟩ := decl_ruled h
    by_cases hn : n = 1
    · subst hn
      simp only [HLine.parts, moreParts, List.map_cons, List.map_nil, declOfWords, beq_iff_eq, String.reduceToList,
        List.cons.injEq, Char.reduceEq, List.cons_ne_nil, and_false, false_and, ↓reduceIte, natOfChars_decimal,
        HLine.toDecl]
    · simp only [HLine.parts, moreParts, List.map_cons, List.map_nil, declOfWords, declList, hn, beq_iff_eq,
        String.reduceToList, List.cons.injEq, Char.reduceEq, List.cons_ne_nil, and_false, false_and, ↓reduceIte,
        natOfChars_decimal, HLine.toDecl]
  | domain c d | level c d | memLimit c d | outside c d =>
    simp only [HLine.parts, List.map_cons, List.map_nil, declOfWords, beq_iff_eq, String.reduceToList,
      List.cons.injEq, Char.reduceEq, List.cons_ne_nil, and_false, false_and, ↓reduceIte, natOfChars_decimal,
      HLine.toDecl]

theorem headerLine_head (l : HLine) : headerLine (joinWords l.words) = true := by
  have hw := alnum_head l
  have hn : isAssignHead (joinWords l.words) = false := by
    simp only [isAssignHead, contains_false ((Wordy.join hw).ne (d := '=') rfl (cne rfl)), Bool.false_and]
  have hk : (l.parts.1 == "=".toList) = false := by
    cases l with
    | more d hd =>
      obtain ⟨c, l, n, rfl⟩ := decl_ruled hd
      simp only [HLine.parts, moreParts, String.reduceToList, beq_eq_false_iff_ne, ne_eq, List.cons.injEq,
        Char.reduceEq, false_and, not_false_eq_true]
    | _ =>
      simp only [HLine.parts, String.reduceToList, beq_eq_false_iff_ne, ne_eq, List.cons.injEq, Char.reduceEq,
      false_and, not_false_eq_true]
  simp only [headerLine, hn, Bool.false_eq_true, ↓reduceIte, wordsOf_words hw]
  simp only [HLine.words, beq_self_eq_true, hk, Bool.not_false, Bool.and_self]

theorem foldr_word {sep : Char → Bool} : ∀ {w : List Char} (x : List Char) (xs : List (List Char)),
    (∀ c ∈ w, ¬ sep c = true) → w.foldr (pieceStep sep) (x :: xs) = (w ++ x) :: xs
  | [], _, _, _ => rfl
  | c :: w, x, xs, h => by
    rw [List.foldr_cons, foldr_word x xs fun d hd => h d (List.mem_cons_of_mem c hd),
      pieceStep_word (h c List.mem_cons_self)]
    rfl

/-- The first word of a line. -/
theorem splitChars_word {sep : Char → Bool} {w : List Char} {c : Char} (r : List Char) (hw : w ≠ [])
    (h : ∀ c ∈ w, ¬ sep c = true) (hc : sep c = true) : splitChars sep (w ++ c :: r) = w :: splitChars sep r := by
  have he : (!w.isEmpty) = true := by
    cases w with
    | nil => exact absurd rfl hw
    | cons _ _ => rfl
  rw [splitChars_eq, splitChars_eq, List.foldr_append, List.foldr_cons, pieceStep_sep hc, foldr_word _ _ h,
    List.append_nil, List.filter_cons, if_pos he]

theorem headerLine_false {line w : List Char} {ws : List (List Char)} (h : wordsOf line = w :: ws)
    (hw : (w == "declare".toList) = false) : headerLine line = false := by
  simp only [headerLine, h]
  split
  · rfl
  · cases ws with
    | nil => exact hw
    | cons r ws => simp only [hw, Bool.false_and]

theorem headerLine_reg (r : Nat) (cs : List Char) : headerLine (regName r ++ ' ' :: cs) = false := by
  refine headerLine_false (w := regName r) (ws := splitChars isSepChar cs) (splitChars_word cs (List.cons_ne_nil _ _)
    (fun c hc => ?_) rfl) ?_
  · rw [not_isSepChar (isAlphanum_regName r c hc)]
    exact Bool.false_ne_true
  · simp only [regName, String.reduceToList, beq_eq_false_iff_ne, ne_eq, List.cons.injEq, Char.reduceEq, false_and,
      not_false_eq_true]

theorem headerLine_lit {w : List Char} (hw : (!w.isEmpty && w.all fun c => !isSepChar c) = true)
    (hd : (w == "declare".toList) = false) (cs : List Char) : headerLine (w ++ ' ' :: cs) = false := by
  rw [Bool.and_eq_true] at hw
  refine headerLine_false (splitChars_word cs ?_ (fun c hc => ?_) rfl) hd
  · rintro rfl
    exact Bool.false_ne_true hw.1
  · have := List.all_eq_true.mp hw.2 c hc
    rw [Bool.not_eq_true'] at this
    rw [this]
    exact Bool.false_ne_true

theorem headerLine_text (l : KLine) : headerLine l.text = false := by
  cases l with
  | set r e => exact headerLine_reg r _
  | atom a =>
    have h := wordsOf_words (alnum_atom a)
    cases a
    case more x hx => cases x <;> exact headerLine_false h rfl
    all_goals exact headerLine_false h rfl
  | ifL r => exact headerLine_lit (w := ['i', 'f']) rfl rfl _
  | whileL r => exact headerLine_lit (w := ['w', 'h', 'i', 'l', 'e']) rfl rfl _
  | elseL => exact headerLine_lit (w := ['}']) rfl rfl _
  | endL => rfl

/-- A line of the header is no statement. -/
theorem classifyLine_head (l : HLine) : classifyLine (joinWords l.words) = .bad := by
  have hw := Wordy.join (alnum_head l)
  have hr : ∀ a ws, parseRmw ['d', 'e', 'c', 'l', 'a', 'r', 'e'] (a :: ws) = none := fun _ _ => rfl
  have hp : parseLineWords l.words = none := by
    simp only [HLine.words, parseLineWords, hr, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq,
        false_and,
      and_false, ↓reduceIte, Bool.or_eq_true, or_false]
  simp only [classifyLine, contains_false (hw.ne (d := '{') rfl (cne rfl)),
    contains_false (hw.ne (d := '}') rfl (cne rfl)), contains_false (hw.ne (d := '=') rfl (cne rfl)), hw.all,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, parseLine, splitChars_words (alnum_head l), hp]
  rfl

end Gabbro.Core.Lang.M0a
