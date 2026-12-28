module

public import Core.Lang.M0a.Proofs.Image.Program
public import Core.Lang.M0a.Proofs.Decls.Contexts

/-
  The forms of the text of a program of several contexts (`Prog.formsOf_crew`): the first is the header with the lines
  of context 0, and each further one the lines of a context it starts; and the code the rules give each of them
  (`template_main`, `template_worker`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core

variable {p : Prog}

/-- The family of an entry line: its first context, its line and its number. -/
def entryOf : DeclLine → Option (Nat × Nat × Nat)
  | .entry c l n => some (c, l, n)
  | _ => none

theorem families_eq (t : String) : familiesOfText t = (declLines t).filterMap entryOf := rfl

theorem crewLines_entries (hon : Thin.contexts.on = true) (links questions : List Nat) : ∀ (es : List Nat) (c : Nat),
    ((crewLines links questions c es).map HLine.toDecl).filterMap entryOf = (es.zipIdx c).map fun x => (x.2, x.1, 1)
  | [], _ => rfl
  | l :: es, c => by
    have h : entryLine c l = [.more (.entry c l) trivial] := if_pos hon
    rw [crewLines, h, List.map_append, List.filterMap_append, crewLines_entries hon links questions es (c + 1)]
    rfl

/-- **The families the text of a program names**: the contexts it starts, at the first line of the code of each. -/
theorem Prog.families_crew (p : Prog) :
    familiesOfText p.text = (p.starts.zipIdx p.firstStarted).map fun x => (x.2, x.1, 1) := by
  have h0 : ∀ {limit parties : Nat} {links questions : List Nat},
      ((headerLines limit parties links questions).map HLine.toDecl).filterMap entryOf = [] := by
    intro limit parties links questions
    refine List.filterMap_eq_nil_iff.mpr fun d hd => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    have h1 := shape_with (es := []) (b := (false, none)) (show x ∈ headerWith limit parties links questions [] _ from
      List.mem_append_left _ hx)
    generalize x.toDecl = d at h1
    cases d with
    | entry c l n => cases h1.2.2.symm.trans List.getElem?_nil
    | _ => rfl
  have h2 : ((boundLines p.bound).map HLine.toDecl).filterMap entryOf = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun d hd => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    rcases mem_boundLines hx with ⟨h, _⟩ | ⟨_, h, _⟩ <;> rw [h] <;> rfl
  rw [families_eq, show p.text = coreText p.headLines p.whole from rfl, p.headLines_eq, declLines_core, headerWith,
    List.map_append, List.map_append, List.filterMap_append, List.filterMap_append, h0, h2, List.nil_append,
    List.append_nil]
  by_cases hc : p.crew = []
  · have h1 : p.starts = [] := List.length_eq_zero_iff.mp (by rw [p.starts_length, hc]; rfl)
    rw [h1]
    rfl
  · refine crewLines_entries (Body.started_on p.body fun h => hc ?_) _ _ _ _
    rw [Prog.crew, h]
    rfl

theorem Prog.entries_crew (p : Prog) :
    entriesOfText p.text = (p.starts.zipIdx p.firstStarted).map fun x => (x.2, x.1) := by
  rw [entriesOfText, p.families_crew, List.map_map]
  rfl

/-- The pieces of a text whose lines are `a` and those of `bs`, cut before each of `bs`. -/
def formPieces : List (List Char) → List (List (List Char)) → List String
  | a, [] => [String.ofList (joinLines a)]
  | a, b :: bs => String.ofList (joinLines (a ++ [[]])) :: formPieces b bs

theorem endLines_join : ∀ a : List (List Char), endLines a = joinLines (a ++ [[]])
  | [] => rfl
  | l :: a => by
    have h : a ++ [[]] ≠ [] := List.append_ne_nil_of_right_ne_nil _ nofun
    rw [List.cons_append, joinLines, if_neg (by rw [List.isEmpty_iff]; exact h),
      ← endLines_join a, endLines, List.flatMap_cons, List.append_assoc]
    rfl

theorem cutForms_formPieces : ∀ (bs : List (List (List Char))) (a : List (List Char)) (n : Nat),
    (∀ l ∈ a, '\n' ∉ l) → (∀ b ∈ bs, b ≠ [] ∧ ∀ l ∈ b, '\n' ∉ l) →
    cutForms n (linesFrom (n + a.length) (bs.map List.length)) (joinLines (a ++ bs.flatten)) = formPieces a bs
  | [], a, n, _, _ => by
    rw [List.map_nil, linesFrom, cutForms, List.flatten_nil, List.append_nil]
    rfl
  | b :: bs, a, n, ha, hb => by
    obtain ⟨h1, h2⟩ := hb b List.mem_cons_self
    rw [List.map_cons, linesFrom, cutForms, Nat.add_sub_cancel_left, List.flatten_cons,
      cutLines_join ha (List.append_ne_nil_of_left_ne_nil h1 _), Nat.max_eq_right (Nat.le_add_right _ _),
      cutForms_formPieces bs b _ h2 fun b' hb' => hb b' (List.mem_cons_of_mem _ hb'), endLines_join]
    rfl

theorem chain_lines : ∀ ks : List KCode, (chain ks).lines = (ks.map KCode.lines).flatten
  | [] => rfl
  | k :: ks => by
    rw [show chain (k :: ks) = k.app (chain ks) from rfl, app_lines, chain_lines ks]
    rfl

theorem crew_lines_ne (p : Prog) (b : Body) : (p.crewCode b).lines ≠ [] := fun h => by
  have := (p.crewCode_ending b).pos
  rw [← sum_sizes "", KCode.forms, h] at this
  exact Nat.lt_irrefl 0 this

/-- The lines the header names are those at which the lines of each form begin. -/
theorem Prog.starts_forms (p : Prog) : p.starts = linesFrom (0 + (coreLines p.headLines p.code).length)
    ((p.crew.map fun b => (p.crewCode b).lines.map KLine.text).map List.length) := by
  rw [Prog.starts, Prog.entries, p.headAt_length 0 (p.headAt 0).length, Nat.zero_add, coreLines, List.length_append,
    List.length_map, List.length_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun b _ => ?_)
  exact (List.length_map _).symm

/-- **The forms of the text of a program.** -/
theorem Prog.formsOf_crew (p : Prog) : formsOf p.text =
    formPieces (coreLines p.headLines p.code) (p.crew.map fun b => (p.crewCode b).lines.map KLine.text) := by
  have h1 : p.text.toList = joinLines (coreLines p.headLines p.code ++
      (p.crew.map fun b => (p.crewCode b).lines.map KLine.text).flatten) := by
    rw [show p.text = coreText p.headLines p.whole from rfl, coreText_toList, coreLines, coreLines, List.append_assoc]
    refine congrArg (fun x => joinLines ((p.headLines.map fun l => joinWords l.words) ++ x)) ?_
    show (p.code.app (chain (p.crew.map p.crewCode))).lines.map _ = _
    rw [app_lines, chain_lines, List.map_append, List.map_flatten, List.map_map, List.map_map]
    rfl
  have h3 : (entriesOfText p.text).map Prod.snd = p.starts := by
    rw [p.entries_crew, List.map_map]
    exact List.zipIdx_map_fst _ _
  rw [formsOf, h3, h1, p.starts_forms]
  refine cutForms_formPieces _ _ 0 no_newline fun b hb => ?_
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
  exact ⟨fun he => crew_lines_ne p x (List.map_eq_nil_iff.mp he),
    fun l hl => no_newline (h := []) (k := p.crewCode x) l hl⟩

/-- The code of the form with the header. -/
theorem template_main {h : List HLine} (hh : h ≠ []) {k : KCode} (hk : k.lines ≠ []) {t : List (List Char)}
    (ht : Tail t) : template (String.ofList (joinLines (coreLines h k ++ t))) =
      if k.alone then k.fullImage else k.mainImage := by
  have h1 : (String.ofList (endLines (h.map fun l => joinWords l.words))).toList.isEmpty = false := by
    rw [String.toList_ofList]
    cases h with
    | nil => exact absurd rfl hh
    | cons l h =>
      rw [List.map_cons, endLines]
      cases joinWords l.words <;> rfl
  rw [template, splitText_tail hk ht, readCode_tail ht hk, Option.elim_some, h1]
  rfl

/-- The code of a form without one. -/
theorem template_worker {k : KCode} (hk : k.lines ≠ []) {t : List (List Char)} (ht : Tail t) :
    template (String.ofList (joinLines (k.lines.map KLine.text ++ t))) = k.workerImage := by
  have h1 := splitText_tail (h := []) hk ht
  rw [show coreLines [] k = k.lines.map KLine.text from rfl] at h1
  rw [template, h1, readCode_tail ht hk]
  rfl

end Gabbro.Core.Lang.M0a
