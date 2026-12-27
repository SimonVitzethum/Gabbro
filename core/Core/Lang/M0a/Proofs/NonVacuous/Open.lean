module

public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Text

/-
  A text whose last line is no stop: the rules of the translation give it an image that runs past its end, so the image
  is not closed, and the checker refuses the text (`open_end`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The header of the text. -/
def openHead : List HLine := namedHead steerDecls (named_printable steer_named)

/-- One line, and no stop. -/
def openTree : KCode := .set 1 (.lit 0) .done

/-- The text. -/
@[irreducible] def endlessText : String := coreText openHead openTree

theorem open_code : srules.code endlessText = openTree.fullImage := by
  have hk : openTree.lines ≠ [] := nofun
  have hh : openHead ≠ [] := named_ne steer_named
  have ho : endlessText = coreText openHead openTree := by unfold endlessText; rfl
  have he : entriesOfText endlessText = [] := by
    rw [ho, entriesOfText, families_eq,
      show declLines (coreText openHead openTree) = _ from (head_reads hh openTree).declLines]
    rfl
  have ht : template endlessText = openTree.fullImage := by
    rw [template, headed_text hh ho hk, ho, splitText_core hk, readCode_lines hk]
    rfl
  rw [S.Rules.code, srules_forms, formsOf_one he, S.layout, S.layout, List.append_nil, reloc_zero, srules_template, ht]

theorem open_end : ∃ p, ¬ stage.accepts p ∧ ¬ S.codeClosed (stage.simage p).code := by
  have no : ¬ S.codeClosed (stage.simage endlessText).code := fun h => by
    have hn : openTree.fullImage[openTree.fullImage.length - 1]? = some (putI 1 .rax, none) := rfl
    obtain ⟨j, h1, -⟩ := (h _ _ ((image_of open_code _).1.trans (congrArg (Option.map Prod.fst) hn))).2 _ (.head _)
    rw [(image_of open_code _).1, List.getElem?_eq_none (Nat.le_of_ble_eq_true rfl)] at h1
    cases h1
  exact ⟨endlessText, fun ha => no (goal_image stage (fun _ => rfl) stage_srules _ ha).2, no⟩

end Gabbro.Core.Lang.M0a
