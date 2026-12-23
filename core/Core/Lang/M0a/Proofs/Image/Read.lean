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
  cases a <;> simp only [readAtom, Atom.stmt, regOfOperand, regOf_regName] <;> rfl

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

/-- The forms of the lines of a tree alone. -/
theorem lineForms_code {k : KCode} (hk : k.lines ≠ []) :
    lineForms (String.ofList (joinLines (k.lines.map KLine.text))) = k.lines.map KLine.form := by
  have h : String.ofList (joinLines (k.lines.map KLine.text)) = coreText [] k := rfl
  rw [h, lineForms, rawLines, strip_core, splitCharsAll_joinLines ?_ no_newline, coreLines, List.map_nil,
    List.nil_append, List.map_map]
  · exact List.map_congr_left fun l _ => classifyLine_text l
  · intro he
    exact hk (List.map_eq_nil_iff.mp he)

theorem readCode_lines {k : KCode} (hk : k.lines ≠ []) :
    readCode (String.ofList (joinLines (k.lines.map KLine.text))) = some k := by
  have h := readTree_lines k (k.lines.length + 1) [] trivial (Nat.lt_succ_self _)
  rw [List.append_nil] at h
  simp only [readCode, lineForms_code hk, List.length_map, h]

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

/-- A core text is cut into its header and its code lines. -/
theorem splitText_core {h : List HLine} (hh : h ≠ []) {k : KCode} (hk : k.lines ≠ []) :
    splitText (coreText h k) = (String.ofList (endLines (h.map fun l => joinWords l.words)),
      String.ofList (joinLines (k.lines.map KLine.text))) := by
  have hl : headerLen (coreText h k) = (h.map fun l => joinWords l.words).length := by
    rw [headerLen_core hh, List.length_map]
  rw [splitText, hl, coreText_toList, coreLines, cutLines_join ?_ ?_]
  · intro l hl' hn
    exact no_newline (h := h) (k := k) l (List.mem_append_left _ hl') hn
  · intro he
    exact hk (List.map_eq_nil_iff.mp he)

theorem endLines_eq : ∀ ls : List (List Char), endLines ls = joinLines (ls ++ [[]])
  | [] => rfl
  | l :: ls => by
    have hne : (ls ++ [[]]).isEmpty = false := by cases ls <;> rfl
    rw [List.cons_append, joinLines, hne, ← endLines_eq ls]
    simp only [endLines, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append, Bool.false_eq_true,
      ↓reduceIte]

/-- The header has no code. -/
theorem readCode_head {h : List HLine} (hh : h ≠ []) :
    readCode (String.ofList (endLines (h.map fun l => joinWords l.words))) = none := by
  have hs : ∀ l ∈ (h.map fun l => joinWords l.words) ++ [[]], Seg l ∧ '\n' ∉ l := by
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · refine ⟨?_, no_newline (h := h) (k := .done) l (List.mem_append_left _ hl)⟩
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
      exact Seg.wordy (Wordy.join (alnum_head x))
    · rw [List.mem_singleton.mp hl]
      exact ⟨Seg.nil, List.not_mem_nil⟩
  have hf : lineForms (String.ofList (endLines (h.map fun l => joinWords l.words))) =
      ((h.map fun (l : HLine) => joinWords l.words) ++ [[]]).map classifyLine := by
    rw [lineForms, rawLines, String.toList_ofList, endLines_eq,
      stripText_plain (Seg.joinLines fun l hl => (hs l hl).1).plain,
      splitCharsAll_joinLines (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) fun l hl => (hs l hl).2]
  cases h with
  | nil => exact absurd rfl hh
  | cons x h =>
    rw [readCode, hf]
    simp only [List.map_cons, List.cons_append, classifyLine_head, readTree]

end Gabbro.Core.Lang.M0a
