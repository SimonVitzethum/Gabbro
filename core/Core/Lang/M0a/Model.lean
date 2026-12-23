module

public import Core.Lang.M0a.Raise
public import Core.Trusted.Goal.Legs

/-
  The model of the language of the stage: the checker, the trusted elaboration, and the forms of the translation to
  machine S. The first form of a text is its header with the code of context `0`, and each further one the code from an
  entry line on; so every entry is the start of a form.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- The characters up to the `n`-th end of line, and those after it. -/
def cutLines : Nat → List Char → List Char × List Char
  | 0, cs => ([], cs)
  | _ + 1, [] => ([], [])
  | n + 1, c :: cs =>
    let r := cutLines (if c == '\n' then n else n + 1) cs
    (c :: r.1, r.2)

/-- The text from line `at` on, cut before each of the lines given. -/
def cutForms : Nat → List Nat → List Char → List String
  | _, [], cs => [String.ofList cs]
  | n, l :: ls, cs => String.ofList (cutLines (l - n) cs).1 :: cutForms (max n l) ls (cutLines (l - n) cs).2

/-- The forms of a text: its header with the code of context `0`, and the code from each entry line on. -/
def formsOf (text : String) : List String := cutForms 0 ((entriesOfText text).map Prod.snd) text.toList

/-- The rules of the translation to machine S, for the code `image` gives each form. -/
def rules (image : String → List (S.SInstr × Option S.SOp)) : S.Rules := ⟨formsOf, image⟩

/-- The model of the stage for the code `image` gives each form, without private memory of the image (`stage`). -/
def model (image : String → List (S.SInstr × Option S.SOp)) : CodeModel where
  elaborate := elaborateText
  accepts := accepts
  siteOf := siteOfAddr
  srules := rules image

theorem cutLines_append : ∀ (cs : List Char) (n : Nat), (cutLines n cs).1 ++ (cutLines n cs).2 = cs
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | c :: cs, n + 1 => congrArg (c :: ·) (cutLines_append cs _)

/-- The first part has as many ends of line as asked for, where the text has them. -/
theorem cutLines_count : ∀ (cs : List Char) (n : Nat), n ≤ (cs.filter (· == '\n')).length →
    ((cutLines n cs).1.filter (· == '\n')).length = n
  | [], 0, _ => rfl
  | _ :: _, 0, _ => rfl
  | [], _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | c :: cs, n + 1, h => by
    rw [cutLines]
    dsimp only
    cases hc : c == '\n' with
    | true =>
      rw [List.filter_cons, hc, if_pos rfl, List.length_cons] at h ⊢
      rw [if_pos rfl]
      exact congrArg (· + 1) (cutLines_count cs n (Nat.le_of_succ_le_succ h))
    | false =>
      rw [List.filter_cons, hc, if_neg Bool.false_ne_true] at h ⊢
      rw [if_neg Bool.false_ne_true]
      exact cutLines_count cs (n + 1) h

theorem join_cutForms : ∀ (ls : List Nat) (n : Nat) (cs : List Char),
    String.join (cutForms n ls cs) = String.ofList cs
  | [], _, cs => by
    rw [cutForms, ← String.toList_inj, String.join_cons, String.join_nil, String.toList_append]
    exact List.append_nil _
  | l :: ls, n, cs => by
    rw [cutForms, String.join_cons, join_cutForms ls, ← String.toList_inj, String.toList_append, String.toList_ofList,
      String.toList_ofList, String.toList_ofList, cutLines_append]

/-- The forms of every text make it up. -/
theorem splits (image : String → List (S.SInstr × Option S.SOp)) (text : String) : (rules image).Splits text := by
  show String.join (formsOf text) = text
  rw [formsOf, join_cutForms, String.ofList_toList]

/-- A text without an entry line is one form. -/
theorem formsOf_one {text : String} (h : entriesOfText text = []) : formsOf text = [text] := by
  rw [formsOf, h, List.map_nil, cutForms, String.ofList_toList]

end Gabbro.Core.Lang.M0a
