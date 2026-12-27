module

public import Core.Lang.M0a.Proofs.Text.Head

/-
  A core text read back: its lines, their forms, its header and its declarations.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The lines of a core text. -/
def coreLines (h : List HLine) (k : KCode) : List (List Char) :=
  h.map (fun l => joinWords l.words) ++ k.lines.map KLine.text

theorem Seg.wordy {cs : List Char} (h : Wordy cs) : Seg cs := by
  refine Seg.of_forall fun c hc => ⟨?_, ?_, ?_⟩
  · exact h.ne rfl (cne rfl) c hc
  · exact h.ne rfl (cne rfl) c hc
  · exact h.ne rfl (cne rfl) c hc

theorem Seg.alnum {cs : List Char} (h : ∀ c ∈ cs, c.isAlphanum = true) : Seg cs := Seg.wordy fun c hc => .inr (h c hc)

theorem Seg.op (o : ArithOp) {a : List Char} (h : Seg a) : Seg (opSign o :: ' ' :: a) := by
  have h' : Seg (' ' :: a) := Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ h
  cases o with
  | div => exact Seg.slash h
  | _ => exact Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ h'

theorem Seg.expr (e : KExpr) : Seg e.text := by
  induction e with
  | lit n => exact Seg.alnum (isAlphanum_decimal n)
  | reg r => exact Seg.alnum (isAlphanum_regName r)
  | bin o a b iha ihb =>
    have h1 : Seg [')'] := Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ Seg.nil
    have h2 : Seg (' ' :: (opSign o :: ' ' :: b.text)) := Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ (Seg.op o ihb)
    exact Seg.cons (c := '(') ⟨cne rfl, cne rfl, cne rfl⟩ iha |>.append h2 |>.append h1

theorem Seg.line (l : KLine) : Seg l.text := by
  cases l with
  | set r e =>
    exact (Seg.alnum (isAlphanum_regName r)).append (Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩
      (Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ (Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ (Seg.expr e))))
  | atom a => exact Seg.wordy (Wordy.join (alnum_atom a))
  | ifL r =>
    have h : Seg [' ', '{'] := Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ (Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ Seg.nil)
    exact Seg.cons (c := 'i') ⟨cne rfl, cne rfl, cne rfl⟩ (Seg.cons (c := 'f') ⟨cne rfl, cne rfl, cne rfl⟩
      (Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ (Seg.alnum (isAlphanum_regName r)))) |>.append h
  | whileL r =>
    have h : Seg [' ', '{'] := Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ (Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ Seg.nil)
    have hw : Seg ['w', 'h', 'i', 'l', 'e'] := Seg.alnum (Alnum.lit rfl).2
    exact hw.append (Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ (Seg.alnum (isAlphanum_regName r))) |>.append h
  | elseL =>
    exact Seg.of_forall fun c hc => by
      simp only [KLine.text, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨cne rfl, cne rfl, cne rfl⟩
  | endL => exact Seg.cons ⟨cne rfl, cne rfl, cne rfl⟩ Seg.nil

/-- The characters of a line: letters, digits, spaces and the signs. -/
def inLine (c : Char) : Bool :=
  c.isAlphanum || c == ' ' || c == '=' || c == '{' || c == '}' || c == '(' || c == ')' ||
    [ArithOp.add, .sub, .mul, .div, .mod, .eq, .lt, .land, .lor].any fun o => c == opSign o

theorem inLine_alnum {c : Char} (h : c.isAlphanum = true) : inLine c = true := by
  simp only [inLine, h, Bool.true_or]

theorem inLine_expr (e : KExpr) : ∀ c ∈ e.text, inLine c = true := by
  intro c hc
  rcases mem_exprText e c hc with h | rfl | rfl | rfl | ⟨o, rfl⟩
  · exact inLine_alnum h
  · rfl
  · rfl
  · rfl
  · cases o <;> rfl

theorem inLine_wordy {cs : List Char} (h : Wordy cs) : ∀ c ∈ cs, inLine c = true := by
  intro c hc
  rcases h c hc with rfl | h
  · rfl
  · exact inLine_alnum h

theorem inLine_text (l : KLine) : ∀ c ∈ l.text, inLine c = true := by
  cases l with
  | set r e =>
    intro c hc
    simp only [KLine.text, List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | rfl | rfl | hc
    · exact inLine_alnum (isAlphanum_regName r c hc)
    · rfl
    · rfl
    · rfl
    · exact inLine_expr e c hc
  | atom a => exact inLine_wordy (Wordy.join (alnum_atom a))
  | ifL r =>
    intro c hc
    simp only [KLine.text, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl | hc) | rfl | rfl
    all_goals first | rfl | exact inLine_alnum (isAlphanum_regName r c hc)
  | whileL r =>
    intro c hc
    simp only [KLine.text, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | hc) | rfl | rfl
    all_goals first | rfl | exact inLine_alnum (isAlphanum_regName r c hc)
  | elseL => exact fun c hc => List.all_eq_true.mp (show KLine.elseL.text.all inLine = true from rfl) c hc
  | endL => exact fun c hc => List.all_eq_true.mp (show KLine.endL.text.all inLine = true from rfl) c hc

theorem inLine_core {h : List HLine} {k : KCode} : ∀ l ∈ coreLines h k, ∀ c ∈ l, inLine c = true := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    exact inLine_wordy (Wordy.join (alnum_head x))
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    exact inLine_text x

theorem plain_core (h : List HLine) (k : KCode) : Plain (joinLines (coreLines h k)) := by
  refine (Seg.joinLines fun l hl => ?_).plain
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    exact Seg.wordy (Wordy.join (alnum_head x))
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    exact Seg.line x

theorem coreText_toList (h : List HLine) (k : KCode) : (coreText h k).toList = joinLines (coreLines h k) :=
  String.toList_ofList

theorem strip_core (h : List HLine) (k : KCode) :
    stripText 0 (coreText h k).toList = joinLines (coreLines h k) := by
  rw [coreText_toList, stripText_plain (plain_core h k)]

theorem strip?_core (h : List HLine) (k : KCode) : (stripText? 0 (coreText h k).toList).isSome = true := by
  rw [coreText_toList, stripText?_plain (plain_core h k)]
  rfl

theorem no_newline {h : List HLine} {k : KCode} : ∀ l ∈ coreLines h k, '\n' ∉ l :=
  fun l hl hn => Bool.false_ne_true (inLine_core l hl _ hn)

theorem rawLines_core {h : List HLine} (hh : h ≠ []) (k : KCode) : rawLines (coreText h k) = coreLines h k := by
  rw [rawLines, strip_core]
  refine splitCharsAll_joinLines ?_ no_newline
  intro he
  exact hh (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1)

theorem coreLines_ne {h : List HLine} {k : KCode} : ∀ l ∈ coreLines h k, l ≠ [] := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    intro he
    have := wordsOf_words (alnum_head x)
    obtain ⟨a, ws, hw⟩ := head_words x
    rw [he, hw] at this
    cases this
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    intro he
    have := headerLine_text x
    rw [he] at this
    exact Bool.noConfusion this

/-- Without empty lines, the lines and the pieces are the same. -/
theorem pieces_core {h : List HLine} (hh : h ≠ []) (k : KCode) :
    splitChars (· == '\n') (stripText 0 (coreText h k).toList) = coreLines h k := by
  show (rawLines (coreText h k)).filter (fun w => !w.isEmpty) = _
  rw [rawLines_core hh]
  refine List.filter_eq_self.mpr fun l hl => ?_
  cases l with
  | nil => exact absurd rfl (coreLines_ne [] hl)
  | cons _ _ => rfl

theorem takeWhile_core (h : List HLine) (k : KCode) :
    (coreLines h k).takeWhile headerLine = h.map fun l => joinWords l.words := by
  unfold coreLines
  induction h with
  | nil =>
    cases k.lines with
    | nil => rfl
    | cons l ls => simp only [List.map_nil, List.nil_append, List.map_cons, List.takeWhile_cons, headerLine_text,
        Bool.false_eq_true, ↓reduceIte]
  | cons l h ih => simp only [List.map_cons, List.cons_append, List.takeWhile_cons, headerLine_head, ↓reduceIte, ih]

theorem dropWhile_core (h : List HLine) (k : KCode) :
    (coreLines h k).dropWhile headerLine = k.lines.map KLine.text := by
  unfold coreLines
  induction h with
  | nil =>
    cases k.lines with
    | nil => rfl
    | cons l ls => simp only [List.map_nil, List.nil_append, List.map_cons, List.dropWhile_cons, headerLine_text,
        Bool.false_eq_true, ↓reduceIte]
  | cons l h ih => simp only [List.map_cons, List.cons_append, List.dropWhile_cons, headerLine_head, ↓reduceIte, ih]

theorem headerLen_core {h : List HLine} (hh : h ≠ []) (k : KCode) : headerLen (coreText h k) = h.length := by
  rw [headerLen, rawLines_core hh, takeWhile_core, List.length_map]

theorem lineForms_core {h : List HLine} (hh : h ≠ []) (k : KCode) :
    lineForms (coreText h k) = h.map (fun _ => LineForm.bad) ++ k.lines.map KLine.form := by
  rw [lineForms, rawLines_core hh, coreLines, List.map_append, List.map_map, List.map_map]
  exact congrArg₂ (· ++ ·) (List.map_congr_left fun l _ => classifyLine_head l)
    (List.map_congr_left fun l _ => classifyLine_text l)

theorem declsOf_core {h : List HLine} (hh : h ≠ []) (k : KCode) :
    declsOf (coreText h k) = h.map fun l => some l.toDecl := by
  rw [declsOf, headerOf, pieces_core hh, takeWhile_core]
  clear hh
  induction h with
  | nil => rfl
  | cons l h ih =>
    rw [List.map_cons, List.map_cons, List.filterMap_cons, ih, wordsOf_words (alnum_head l)]
    obtain ⟨a, ws, he⟩ := head_words l
    have hd := declOfWords_head l
    rw [he] at hd ⊢
    simp only [beq_self_eq_true, ↓reduceIte]
    exact congrArg (· :: _) hd

theorem toNat_alnum {c : Char} (h : c.isAlphanum = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 122 := by
  have h65 : 'A'.val.toNat = 65 := rfl
  have h90 : 'Z'.val.toNat = 90 := rfl
  have h97 : 'a'.val.toNat = 97 := rfl
  have h122 : 'z'.val.toNat = 122 := rfl
  have h48 : '0'.val.toNat = 48 := rfl
  have h57 : '9'.val.toNat = 57 := rfl
  simp only [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le] at h
  show 48 ≤ c.val.toNat ∧ c.val.toNat ≤ 122
  omega

theorem toNat_inLine {c : Char} (h : inLine c = true) : 32 ≤ c.toNat ∧ c.toNat ≤ 126 := by
  simp only [inLine, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((h | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | h
  · have h := toNat_alnum h
    omega
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · obtain ⟨o, _, ho⟩ := List.any_eq_true.mp h
    rw [beq_iff_eq.mp ho]
    cases o <;> exact ⟨by decide, by decide⟩

theorem ascii_core (h : List HLine) (k : KCode) :
    ∀ c ∈ (coreText h k).toList, c = '\n' ∨ c = '\t' ∨ (32 ≤ c.toNat ∧ c.toNat ≤ 126) := by
  intro c hc
  rw [coreText_toList] at hc
  rcases mem_joinLines hc with rfl | ⟨l, hl, hc⟩
  · exact .inl rfl
  · exact .inr (.inr (toNat_inLine (inLine_core l hl c hc)))

end Gabbro.Core.Lang.M0a
