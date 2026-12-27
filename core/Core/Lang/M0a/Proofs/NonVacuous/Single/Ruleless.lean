module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.Plain
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Base

/-
  A text with a statement no tree of code has: machine A runs it, and its image on S is the call that stands for a line
  without a rule (`ruleless`). So the image shows no mark where the program has one (`realises_broken`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

variable {ds : List DeclLine} {ss : List Stmt}

/-- A tree of statements alone has each of them read. -/
theorem readTree_atoms : ∀ {ss : List Stmt} {n : Nat} {k : KCode} {r : List LineForm},
    readTree n (ss.map LineForm.atom) = some (k, r) → ∀ s ∈ ss, (readAtom s).isSome = true
  | [], _, _, _, _ => fun _ h => (List.not_mem_nil h).elim
  | s :: ss, 0, _, _, h => by cases h
  | s :: ss, n + 1, k, r, h => by
    rw [List.map_cons, readTree] at h
    obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨k', r'⟩, h2, -⟩ := Option.bind_eq_some_iff.mp h
    intro s' hs
    rcases List.mem_cons.mp hs with rfl | hs
    · rw [h1]
      rfl
    · exact readTree_atoms h2 s' hs

/-- The lines of the code alone. -/
theorem code_forms (R : Readable ds ss) (h : ss ≠ []) :
    codeForms (splitText (refText ds ss)).2 = ss.map LineForm.atom := by
  have hne : ss.map stmtLine ≠ [] := fun he => h (List.map_eq_nil_iff.mp he)
  have hw : ∀ l ∈ ss.map stmtLine, Wordy l := fun l hl => R.wordy l (List.mem_append_right _ hl)
  have h1 : (splitText (refText ds ss)).2 = String.ofList (joinLines (ss.map stmtLine)) := by
    have h2 := cutLines_join (a := ds.map declLine) (b := ss.map stmtLine) (fun l hl hn => by
      exact (R.wordy l (List.mem_append_left _ hl)).ne rfl (cne rfl) _ hn rfl) hne
    rw [List.length_map] at h2
    rw [splitText, R.headerLen, refText_toList, refLines, h2]
  have h2 : lineForms (String.ofList (joinLines (ss.map stmtLine))) = ss.map LineForm.atom := by
    rw [Ref.lineForms, Ref.rawLines, String.toList_ofList, stripText_plain (Seg.joinLines fun l hl =>
      Seg.wordy (hw l hl)).plain, splitCharsAll_joinLines hne fun l hl hn => (hw l hl).ne rfl (cne rfl) _ hn rfl,
      List.map_map]
    exact List.map_congr_left fun s hs => classifyLine_stmt (R.code s hs)
  rw [h1, codeForms, h2]
  split
  · rename_i h3
    obtain ⟨s, _, h3⟩ := List.mem_map.mp (List.mem_of_getLast? h3)
    cases h3
  · rfl

/-- **The image of a text with a statement no tree has stands for a line without a rule.** -/
theorem ruleless (R : Readable ds ss) (he : entriesOfText (refText ds ss) = [])
    (h : ss.any (fun s => (readAtom s).isNone) = true) : srules.code (refText ds ss) = noRule := by
  obtain ⟨s, hs, hn⟩ := List.any_eq_true.mp h
  have hr : readCode (splitText (refText ds ss)).2 = none := by
    rw [readCode, code_forms R (fun e => by rw [e] at hs; cases hs)]
    split
    · rename_i h1
      have h2 := readTree_atoms h1 s hs
      rw [Option.isNone_iff_eq_none.mp hn] at h2
      cases h2
    · rfl
  have ht : template (refText ds ss) = noRule := by
    rw [template, hr]
    rfl
  rw [S.Rules.code, srules_forms, formsOf_one he, S.layout, S.layout, List.append_nil, reloc_zero, srules_template, ht]

/-- No instruction of that image has a mark, so no run of it shows one. -/
theorem ruleless_marks {t : String} (h : srules.code t = noRule) (tr : S.STrace) (c : Nat) :
    sMarksOf (stage.simage t) tr c = [] := by
  have ha : ∀ a, (stage.simage t).ann a = none := fun a => by
    rw [(image_of h a).2]
    match a with
    | 0 | 1 | 2 => rfl
    | _ + 3 => rfl
  refine List.filterMap_eq_nil_iff.mpr fun i _ => ?_
  have ho : tr.op (stage.simage t) i = none := by
    unfold S.STrace.op
    split
    · rw [ha]
      rfl
    · rename_i s k _ _ _ _ _
      cases s.threads k with
      | none => rfl
      | some u => rw [Option.bind_some, ha]; rfl
    · rename_i s k _
      cases s.threads k with
      | none => rfl
      | some u => rw [Option.bind_some, ha]; rfl
    · rename_i s k _
      cases s.threads k with
      | none => rfl
      | some u => rw [Option.bind_some, ha]; rfl
    · rfl
  rw [ho]
  split
  · split <;> rfl
  · rfl

/-- A text that marks a point and jumps on. -/
def pointText : List Stmt := [.mark 5, .jump 27, .const (.num 0) 0, .stop]

theorem realises_broken : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ Selects stage p ∧ ¬ stage.SRealises p := by
  have F := full_of (ds := fullHead []) (ss := pointText) rfl
  have S := F.solo
  have R : Readable (fullHead []) pointText := readable_of F.pin.ok
  have hr : srules.code (refText (fullHead []) pointText) = noRule :=
    ruleless R (by
      rw [entriesOfText, families_eq, R.declLines]
      rfl) rfl
  refine ⟨_, F.pin.no, F.pin.well, ⟨F.steady, F.forced⟩, fun h => ?_⟩
  have X := S.one (h := refHw (refText (fullHead []) pointText) false) (refHw_steady _ _) rfl (.mark 5)
  rw [← S.init, ← initFrom_zero] at X
  obtain ⟨os, tr, s, -, -, -, -, -, -, h1, -⟩ := h.2.1 (fun _ => 0) _ _ _ (fun _ => Nat.two_pow_pos 64) (F.crash false)
    X
    (fun k pt _ => ⟨[], Nat.zero_le _, fun l v h => by cases List.mem_singleton.mp h⟩)
    (fun es₁ c m es₂ h => by
      cases es₁ with
      | nil => cases h
      | cons _ es₁ => cases es₁ <;> cases h)
    (fun c d cap a shp _ h => by
      rcases List.mem_cons.mp h with h | h
      · cases h
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · cases List.mem_singleton.mp h)
    (fun c d cap shp _ h => by
      rcases List.mem_cons.mp h with h | h
      · cases h
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · cases List.mem_singleton.mp h) rfl
    (calmHw _ false)
    (calm_ok F.pin.head rfl (by rw [stage_srules, hr]; exact Nat.le_of_ble_eq_true rfl) false nofun) rfl rfl
    rfl rfl rfl rfl rfl
  have h2 := h1 0 S.inside (S.device 0)
  rw [ruleless_marks hr] at h2
  cases h2

end Gabbro.Core.Lang.M0a
