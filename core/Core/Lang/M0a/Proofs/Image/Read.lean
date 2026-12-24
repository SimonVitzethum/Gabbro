module

public import Core.Lang.M0a.Image.Rules
public import Core.Lang.M0a.Proofs.Text.Core

/-
  The code tree of a program comes back from its text: the text is cut after its header, and the lines after the cut
  read as the tree they were written from.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem regOf_regName (r : Nat) : regOf (regName r) = some r := natWord_decimal r

theorem readExpr_expr : ∀ e : KExpr, readExpr e.expr = some e
  | .lit _ => rfl
  | .reg r => by
    show Functor.map KExpr.reg (regOf (regName r)) = _
    rw [regOf_regName]
    rfl
  | .bin o a b => by
    show (readExpr a.expr >>= fun x => readExpr b.expr >>= fun y => pure (KExpr.bin o x y)) = _
    rw [readExpr_expr a, readExpr_expr b]
    rfl

theorem readAtom_stmt (a : Atom) : readAtom a.stmt = some a := by
  cases a
  case more x h => exact readAtom_extra x h
  all_goals simp only [readAtom, Atom.stmt, regOfOperand, regOf_regName] <;> rfl

/-- What may follow a block: its end, or the end of the text. -/
def EndsBlock : List LineForm → Prop
  | [] | .elseL :: _ | .endL :: _ => True
  | _ => False

theorem readTree_end {n : Nat} {r : List LineForm} (h : EndsBlock r) : readTree (n + 1) r = some (.done, r) := by
  cases r with
  | nil => rfl
  | cons l r => cases l with
    | elseL => rfl
    | endL => rfl
    | _ => exact h.elim

/-- The lines of a tree read as the tree, whatever block they stand in. -/
theorem readTree_lines : ∀ (k : KCode) (n : Nat) (r : List LineForm), EndsBlock r → k.lines.length < n →
    readTree n (k.lines.map KLine.form ++ r) = some (k, r)
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | .done, n + 1, r, hr, _ => readTree_end hr
  | .set x e k, n + 1, r, hr, h => by
    simp only [KCode.lines, List.length_cons] at h
    simp only [KCode.lines, List.map_cons, List.cons_append, KLine.form, readTree, regOfOperand, regOf_regName,
      readExpr_expr, readTree_lines k n r hr (by omega)]
    rfl
  | .atom a k, n + 1, r, hr, h => by
    simp only [KCode.lines, List.length_cons] at h
    simp only [KCode.lines, List.map_cons, List.cons_append, KLine.form, readTree, readAtom_stmt,
      readTree_lines k n r hr (by omega)]
    rfl
  | .cond x t k, n + 1, r, hr, h => by
    simp only [KCode.lines, List.cons_append, List.length_cons, List.length_append] at h
    have h1 := readTree_lines t n (.endL :: (k.lines.map KLine.form ++ r)) trivial (by omega)
    have h2 := readTree_lines k n r hr (by omega)
    simp only [KCode.lines, List.map_cons, List.map_append, List.cons_append, List.append_assoc, KLine.form, readTree,
      regOfOperand, regOf_regName, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | .loop x t k, n + 1, r, hr, h => by
    simp only [KCode.lines, List.cons_append, List.length_cons, List.length_append] at h
    have h1 := readTree_lines t n (.endL :: (k.lines.map KLine.form ++ r)) trivial (by omega)
    have h2 := readTree_lines k n r hr (by omega)
    simp only [KCode.lines, List.map_cons, List.map_append, List.cons_append, List.append_assoc, KLine.form, readTree,
      regOfOperand, regOf_regName, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | .alt x t e k, n + 1, r, hr, h => by
    simp only [KCode.lines, List.cons_append, List.length_cons, List.length_append] at h
    have h1 := readTree_lines t n (.elseL :: (e.lines.map KLine.form ++ .endL :: (k.lines.map KLine.form ++ r)))
      trivial (by omega)
    have h2 := readTree_lines e n (.endL :: (k.lines.map KLine.form ++ r)) trivial (by omega)
    have h3 := readTree_lines k n r hr (by omega)
    simp only [KCode.lines, List.map_cons, List.map_append, List.cons_append, List.append_assoc, KLine.form, readTree,
      regOfOperand, regOf_regName, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- Behind the last line of a form there is nothing, or a line end. -/
def Tail (t : List (List Char)) : Prop := t = [] ∨ t = [[]]

theorem rawLines_tail {h : List HLine} {k : KCode} {t : List (List Char)} (ht : Tail t) (hk : coreLines h k ≠ []) :
    rawLines (String.ofList (joinLines (coreLines h k ++ t))) = coreLines h k ++ t := by
  have h1 : Seg (joinLines (coreLines h k ++ t)) := Seg.joinLines fun l hl => by
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
        exact Seg.wordy (Wordy.join (alnum_head x))
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
        exact Seg.line x
    · rcases ht with rfl | rfl
      · cases hl
      · rw [List.mem_singleton.mp hl]
        exact Seg.nil
  rw [rawLines, String.toList_ofList, stripText_plain h1.plain]
  refine splitCharsAll_joinLines (List.append_ne_nil_of_left_ne_nil hk _) fun l hl => ?_
  rcases List.mem_append.mp hl with hl | hl
  · exact no_newline l hl
  · rcases ht with rfl | rfl
    · cases hl
    · rw [List.mem_singleton.mp hl]
      exact List.not_mem_nil

theorem form_ne (l : KLine) : l.form ≠ .empty := by cases l <;> exact nofun

/-- The forms of the lines of a tree alone. -/
theorem codeForms_code {k : KCode} {t : List (List Char)} (ht : Tail t) (hk : k.lines ≠ []) :
    codeForms (String.ofList (joinLines (k.lines.map KLine.text ++ t))) = k.lines.map KLine.form := by
  have h1 : lineForms (String.ofList (joinLines (k.lines.map KLine.text ++ t))) =
      k.lines.map KLine.form ++ t.map classifyLine := by
    have h2 : rawLines (String.ofList (joinLines (k.lines.map KLine.text ++ t))) = k.lines.map KLine.text ++ t :=
      rawLines_tail (h := []) (k := k) ht fun he => hk (List.map_eq_nil_iff.mp he)
    rw [lineForms, h2, List.map_append, List.map_map]
    refine congrArg (· ++ _) ?_
    exact List.map_congr_left fun l _ => classifyLine_text l
  rw [codeForms, h1]
  rcases ht with rfl | rfl
  · rw [List.map_nil, List.append_nil]
    split
    · rename_i h2
      obtain ⟨l, _, h3⟩ := List.mem_map.mp (List.mem_of_getLast? h2)
      exact absurd h3 (form_ne l)
    · rfl
  · rw [List.map_cons, List.map_nil, show classifyLine [] = .empty from rfl, List.getLast?_concat, List.dropLast_concat]

theorem readCode_tail {k : KCode} {t : List (List Char)} (ht : Tail t) (hk : k.lines ≠ []) :
    readCode (String.ofList (joinLines (k.lines.map KLine.text ++ t))) = some k := by
  have h := readTree_lines k (k.lines.length + 1) [] trivial (Nat.lt_succ_self _)
  rw [List.append_nil] at h
  simp only [readCode, codeForms_code ht hk, List.length_map, h]

theorem readCode_lines {k : KCode} (hk : k.lines ≠ []) :
    readCode (String.ofList (joinLines (k.lines.map KLine.text))) = some k := by
  have h := readCode_tail (t := []) (.inl rfl) hk
  rwa [List.append_nil] at h

/-- A line without a line end inside it, and the line end after it. -/
theorem cutLines_line (n : Nat) : ∀ {l : List Char} (r : List Char), '\n' ∉ l →
    cutLines (n + 1) (l ++ '\n' :: r) = (l ++ '\n' :: (cutLines n r).1, (cutLines n r).2)
  | [], r, _ => by simp only [List.nil_append, cutLines, beq_self_eq_true, ↓reduceIte]
  | c :: l, r, h => by
    have hc : (c == '\n') = false := beq_eq_false_iff_ne.mpr fun e => h (e ▸ List.mem_cons_self)
    have ih := cutLines_line n (l := l) r fun e => h (List.mem_cons_of_mem c e)
    simp only [List.cons_append, cutLines, hc, Bool.false_eq_true, ↓reduceIte, ih]

/-- Lines with a line end after each. -/
def endLines (ls : List (List Char)) : List Char := ls.flatMap fun l => l ++ ['\n']

theorem cutLines_join : ∀ {a b : List (List Char)}, (∀ l ∈ a, '\n' ∉ l) → b ≠ [] →
    cutLines a.length (joinLines (a ++ b)) = (endLines a, joinLines b)
  | [], _, _, _ => by simp only [List.length_nil, cutLines, List.nil_append, endLines, List.flatMap_nil]
  | l :: a, b, h, hb => by
    have hne : (a ++ b).isEmpty = false := by
      cases a with
      | nil => cases b with
        | nil => exact absurd rfl hb
        | cons _ _ => rfl
      | cons _ _ => rfl
    have ih := cutLines_join (a := a) (fun l' hl => h l' (List.mem_cons_of_mem l hl)) hb
    rw [List.cons_append, joinLines, hne, List.length_cons]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cutLines_line _ _ (h l List.mem_cons_self), ih]
    simp only [endLines, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]

theorem takeWhile_left {α : Type} {f : α → Bool} (b : List α) : ∀ {a : List α}, a.takeWhile f ≠ a →
    (a ++ b).takeWhile f = a.takeWhile f
  | [], h => absurd rfl h
  | x :: a, h => by
    rw [List.cons_append, List.takeWhile_cons, List.takeWhile_cons]
    rw [List.takeWhile_cons] at h
    split
    · rename_i hx
      rw [if_pos hx] at h
      rw [takeWhile_left b fun he => h (congrArg (x :: ·) he)]
    · rfl

/-- A form is cut into its header and its code lines. -/
theorem splitText_tail {h : List HLine} {k : KCode} (hk : k.lines ≠ []) {t : List (List Char)} (ht : Tail t) :
    splitText (String.ofList (joinLines (coreLines h k ++ t))) =
      (String.ofList (endLines (h.map fun l => joinWords l.words)),
        String.ofList (joinLines (k.lines.map KLine.text ++ t))) := by
  have hne : k.lines.map KLine.text ≠ [] := fun he => hk (List.map_eq_nil_iff.mp he)
  have h1 : (coreLines h k ++ t).takeWhile headerLine = h.map fun l => joinWords l.words := by
    rw [← takeWhile_core h k]
    refine takeWhile_left _ ?_
    rw [takeWhile_core, coreLines]
    exact fun he => hne (List.append_right_eq_self.mp he.symm)
  have hl : headerLen (String.ofList (joinLines (coreLines h k ++ t))) = (h.map fun l => joinWords l.words).length := by
    rw [headerLen, rawLines_tail ht (List.append_ne_nil_of_right_ne_nil _ hne), h1]
  rw [splitText, hl, String.toList_ofList, coreLines, List.append_assoc, cutLines_join ?_ ?_]
  · intro l hl' hn
    exact no_newline (h := h) (k := k) l (List.mem_append_left _ hl') hn
  · exact List.append_ne_nil_of_left_ne_nil hne _

/-- A core text is cut into its header and its code lines. -/
theorem splitText_core {h : List HLine} {k : KCode} (hk : k.lines ≠ []) :
    splitText (coreText h k) = (String.ofList (endLines (h.map fun l => joinWords l.words)),
      String.ofList (joinLines (k.lines.map KLine.text))) := by
  have h1 := splitText_tail (h := h) hk (t := []) (.inl rfl)
  rwa [List.append_nil, List.append_nil] at h1

end Gabbro.Core.Lang.M0a
