module

public import Core.Lang.M0a.Model
public import Core.Lang.M0a.Proofs.Decls.Image
public import Core.Lang.M0a.Proofs.Flow.Tree
public import Core.Trusted.Goal.Legs2

/-
  The entry of an accepted text: every context starts at the first line after the header, and a form begins there.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- Lines joined to a text have an end of line between each two. -/
theorem joinLines_ends : ∀ ls : List (List Char), ls.length ≤ ((joinLines ls).filter (· == '\n')).length + 1
  | [] => Nat.zero_le _
  | l :: ls => by
    have ih := joinLines_ends ls
    rw [joinLines, List.filter_append, List.length_append, List.length_cons]
    split
    · rename_i he
      rw [List.isEmpty_iff.mp he, List.length_nil]
      omega
    · rw [List.filter_cons, if_pos (beq_self_eq_true _), List.length_cons]
      omega

variable {p : Prog}

theorem Prog.headLines_ne (p : Prog) : p.headLines ≠ [] := headerLines_ne

theorem Prog.header_length (p : Prog) : headerLen p.text = p.headLines.length := headerLen_core p.headLines_ne p.code

theorem Prog.addr_length (p : Prog) : addrOfText p.text p.headLines.length = p.headLines.length :=
  addrOfText_core p.headLines_ne p.code

theorem Prog.Ok.entries (hp : p.Ok) {c l : Nat} (h : (c, l) ∈ entriesOfText p.text) :
    c = 0 ∧ l = p.headLines.length := by
  obtain ⟨d, hd, hc⟩ := List.mem_filterMap.mp h
  have hs := hp.headed d hd
  cases d with
  | entry c' l' => cases hc; exact hs
  | _ => cases hc

theorem Prog.entry_instr (p : Prog) : (elaborateText p.text).instr p.headLines.length ≠ none := by
  have h := placed_whole p.headLines_ne p.lowBody.1 (Nat.le_refl _) (Nat.le_add_right _ _)
  intro hn
  rw [elaborateText_instr] at hn
  rw [show coreText p.headLines p.lowBody.1.whole = p.text from rfl, hn] at h
  cases h

/-- The line after the header of an accepted text begins its second form. -/
theorem Prog.Ok.formStart (hp : p.Ok) (image : String → List (S.SInstr × Option S.SOp)) :
    p.headLines.length ∈ (rules image).formStartLines p.text := by
  have h1 := joinLines_ends (coreLines p.headLines p.code)
  rw [← coreText_toList, show coreText p.headLines p.code = p.text from rfl, coreLines, List.length_append,
    List.length_map, List.length_map] at h1
  have h2 : 0 < p.code.lines.length := by
    have h := length_forms p.code
    rw [KCode.forms, List.length_map, Prog.code_whole, KCode.whole, len_app] at h
    rw [Prog.code_whole, KCode.whole, h]
    exact Nat.succ_pos _
  have h3 := cutLines_count p.text.toList p.headLines.length (by omega)
  have h4 : ((String.ofList (cutLines (headerLen p.text) p.text.toList).1).toList.filter
      (· == '\n')).length = p.headLines.length := by
    rw [String.toList_ofList, p.header_length, h3]
  refine List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl ?_))
  exact (h4.symm.trans (Nat.zero_add _).symm)

/-- Where the forms of the rules begin at every declared entry. -/
theorem accepts_formStart (image : String → List (S.SInstr × Option S.SOp)) {t : String} (h : accepts t = true)
    {c l : Nat} (hc : (c, l) ∈ entriesOfText t) : l ∈ (rules image).formStartLines t := by
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  rw [(hp.entries hc).2]
  exact hp.formStart image

/-- The conjunct `EntryBound` of the goal, for rules under which every declared entry begins a form. -/
theorem goal_entryBound (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t)
    (hs : ∀ t, accepts t = true → ∀ c l, (c, l) ∈ entriesOfText t → l ∈ M.srules.formStartLines t) :
    ∀ p, M.accepts p → M.EntryBound p := by
  intro t h
  rw [ha] at h
  have hs := hs t h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, he]
    rfl
  have h1 := p.addr_length
  have h2 := p.entry_instr
  have h3 : p.headLines.length < 2 ^ 40 := by
    cases hi : (elaborateText p.text).instr p.headLines.length with
    | none => exact absurd hi h2
    | some i => exact (hp.placed hi).1
  have one : ∀ {c₁ l₁ c₂ l₂}, (c₁, l₁) ∈ entriesOfText p.text → (c₂, l₂) ∈ entriesOfText p.text → c₁ ≠ c₂ → False :=
    fun h h' hn => hn ((hp.entries h).1.trans (hp.entries h').1.symm)
  rw [CodeModel.EntryBound, hcode, hp.headed.deviceBase]
  refine ⟨fun c l hc _ => ?_, fun _ _ _ _ h h' hn => (one h h' hn).elim, fun c _ => ?_, fun c _ _ => ?_, fun c _ => ?_,
    hs, fun _ _ _ _ h h' hn => (one h h' hn).elim⟩
  · rw [(hp.entries hc).2, h1, hp.entry]
    exact ⟨rfl, h3, h2⟩
  · rw [hp.entry]
    exact h3
  · rw [hp.entry, p.header_length, h1]
  · rw [hp.entry]
    exact h2

end Gabbro.Core.Lang.M0a
