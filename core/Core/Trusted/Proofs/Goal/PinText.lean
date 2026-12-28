module

public import Core.Trusted.Proofs.Goal.Lengths
public import Core.Trusted.Proofs.Decl.PrintDeclText
public import Core.Trusted.Proofs.Decl.PrintAscii

/- Generic header and well-formedness facts for the row-pin witness texts: a printed declaration
   text whose declared lines all lie in the pin line set (`pinLine`) is well formed,
   provided its declaration keys do not
   repeat. The per-pin texts in `Goal.BlindContract`, `Goal.Row28Pin` and `Goal.RowPins` are
   instances; the row, label and os lines are printable, carry no other declaration clause, and
   satisfy the row clauses (`pinLine_row`). -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Every kind `0`–`31` lies in `rowKinds`. -/
theorem mem_rowKinds_of_le {k : Nat} (hk : k ≤ 31) : k ∈ rowKinds := by
  show k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega

/-- The header facts of a printed declaration text: it strips, every line is a header line (so
    header length is line count, nothing follows it), and it declares no entry. -/
theorem printDeclText_headerFacts {ds : List DeclLine} (hne : ds ≠ [])
    (hds : ∀ d ∈ ds, DeclPrintable d) (hno : ∀ c l n, DeclLine.entry c l n ∉ ds) :
    (stripText? 0 (printDeclText ds).toList).isSome = true ∧
    headerLen (printDeclText ds) = (lineForms (printDeclText ds)).length ∧
    (splitChars (· == '\n') (stripText 0 (printDeclText ds).toList)).dropWhile
      headerLine = [] ∧
    entriesOfText (printDeclText ds) = [] := by
  have hchars : ∀ c ∈ joinLines (ds.map fun d => joinWords (printDeclWords d)),
      c ≠ '/' ∧ c ≠ '"' ∧ c ≠ '\'' := by
    intro c hc
    rcases mem_joinLines hc with rfl | ⟨l, hl, hc'⟩
    · exact ⟨char_ne_of_toNat_ne (by decide), char_ne_of_toNat_ne (by decide),
        char_ne_of_toNat_ne (by decide)⟩
    · simp only [List.mem_map] at hl
      obtain ⟨d, _, rfl⟩ := hl
      rcases mem_joinWords hc' with rfl | ⟨w, hw, hc''⟩
      · exact ⟨char_ne_of_toNat_ne (by decide), char_ne_of_toNat_ne (by decide),
          char_ne_of_toNat_ne (by decide)⟩
      · have hwok := wordOk_printDeclWords d hw
        refine ⟨?_, ?_, ?_⟩ <;> intro heq
        · exact (hwok.2 _ hc'') (heq ▸ (show wordSep '/' = true from rfl))
        · exact (hwok.2 _ hc'') (heq ▸ (show wordSep '"' = true from rfl))
        · exact (hwok.2 _ hc'') (heq ▸ (show wordSep '\'' = true from rfl))
  have htoList : (printDeclText ds).toList =
      joinLines (ds.map fun d => joinWords (printDeclWords d)) := by
    show (printDeclText ds).toList = _
    exact String.toList_ofList
  have hstrip : stripText 0 (printDeclText ds).toList =
      joinLines (ds.map fun d => joinWords (printDeclWords d)) := by
    rw [htoList]; exact stripText_zero_id hchars
  have hstripSome : (stripText? 0 (printDeclText ds).toList).isSome = true := by
    rw [htoList, stripText?_zero_id hchars]; rfl
  have hmapne : ds.map (fun d => joinWords (printDeclWords d)) ≠ [] := by
    cases ds with
    | nil => exact absurd rfl hne
    | cons d ds => exact List.cons_ne_nil _ _
  have hnoNL : ∀ l ∈ ds.map (fun d => joinWords (printDeclWords d)), '\n' ∉ l := by
    intro l hl hnl
    simp only [List.mem_map] at hl
    obtain ⟨d, _, rfl⟩ := hl
    rcases mem_joinWords hnl with hsp | ⟨w, hw, hc'⟩
    · exact char_ne_of_toNat_ne (by decide) hsp
    · have hwok := wordOk_printDeclWords d hw
      exact (hwok.2 _ hc') (show wordSep '\n' = true from rfl)
  have hsplit : splitChars (· == '\n') (stripText 0 (printDeclText ds).toList) =
      ds.map (fun d => joinWords (printDeclWords d)) := by
    rw [hstrip]
    have hfilter : splitChars (· == '\n')
          (joinLines (ds.map fun d => joinWords (printDeclWords d))) =
        (splitCharsAll (· == '\n')
          (joinLines (ds.map fun d => joinWords (printDeclWords d)))).filter
          (fun w => !w.isEmpty) := rfl
    rw [hfilter, splitCharsAll_joinLines hmapne hnoNL]
    exact filter_isEmpty_map_printDeclWords ds
  have hraw : rawLines (printDeclText ds) = ds.map (fun d => joinWords (printDeclWords d)) := by
    show splitCharsAll (· == '\n') (stripText 0 (printDeclText ds).toList) = _
    rw [hstrip]
    exact splitCharsAll_joinLines hmapne hnoNL
  have hall : ∀ l ∈ ds.map (fun d => joinWords (printDeclWords d)), headerLine l = true := by
    intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨d, _, rfl⟩ := hl
    exact headerLine_joinWords_printDeclWords d
  have hhead : headerLen (printDeclText ds) = (lineForms (printDeclText ds)).length := by
    show ((rawLines (printDeclText ds)).takeWhile headerLine).length =
      ((rawLines (printDeclText ds)).map classifyLine).length
    rw [hraw, takeWhile_all_true hall]
    simp only [List.length_map]
  have hdrop : (splitChars (· == '\n') (stripText 0 (printDeclText ds).toList)).dropWhile headerLine = [] := by
    rw [hsplit]
    exact dropWhile_all_true hall
  have hnil : ∀ (ds : List DeclLine), (∀ c l n, DeclLine.entry c l n ∉ ds) →
      ds.filterMap (fun d => match d with | .entry c l n => some (c, l, n) | _ => none) = [] := by
    intro ds
    induction ds with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro hnoDs
      have ih' := ih (fun c l n h => hnoDs c l n (List.mem_cons_of_mem d h))
      simp only [List.filterMap_cons, ih', List.append_nil]
      cases d <;> first
        | rfl
        | exact (hnoDs _ _ _ List.mem_cons_self).elim
  have hentries : entriesOfText (printDeclText ds) = [] := by
    have h : familiesOfText (printDeclText ds) = [] := by
      show (declLines (printDeclText ds)).filterMap (fun d => match d with
        | .entry c l n => some (c, l, n) | _ => none) = []
      rw [declLines_printDeclText hds]
      exact hnil ds hno
    exact congrArg (List.map fun f => (f.1, f.2.1)) h
  exact ⟨hstripSome, hhead, hdrop, hentries⟩

/-- The lines of the pin texts: the rows they declare, question `0` at label `1`, `os 1`, one budget and one
    durable region of two words. -/
def pinLine : DeclLine → Bool
  | .row i => [3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 31, 37].contains i
  | .label q n => q == 0 && n == 1
  | .os n => n == 1
  | .budget c n => c == 0 && n == 10
  | .durable b n => b == 2 ^ 29 && n == 2
  | _ => false

theorem pinLine_row {i : Nat} (h : pinLine (.row i) = true) :
    i % 32 ≠ 6 ∧ i < 2 ^ 64 ∧ i % 32 ∈ rowKinds ∧ (i % 32 = 4 ∨ i % 32 = 6 → 0 < i / 32) ∧
      (i % 32 = 16 → 9 ≤ i / 32) ∧
      (i % 32 = 0 ∨ i % 32 = 1 ∨ i % 32 = 2 ∨ i % 32 = 4 ∨ i % 32 = 6 ∨ i % 32 = 16 ∨
        i / 32 = 0 ∨ i = 37 ∨ i = 45 ∨ i = 54 ∨ i = 56) := by
  have h1 := List.contains_iff_mem.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by omega, by omega, mem_rowKinds_of_le (by omega), fun hk => by omega, fun hk => by omega, by omega⟩

/-- Pairs whose first components differ. -/
def apart : List (Nat × Nat) → Bool
  | [] => true
  | a :: l => l.all (fun b => a.1 != b.1) && apart l

theorem nodup_of_apart {l : List (Nat × Nat)} (h : apart l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact List.nodup_cons.mpr ⟨fun h3 => bne_iff_ne.mp (List.all_eq_true.mp h1 a h3) rfl, ih h2⟩

/-- A printed declaration text of pin lines (`pinLine`) with no repeated declaration key is well formed. -/
theorem printDeclText_wellFormed {ds : List DeclLine} (hne : ds ≠ []) (hall : ds.all pinLine = true)
    (hnd : (ds.filterMap DeclLine.key).Nodup) :
    WellFormedText (printDeclText ds) := by
  have hmem : ∀ d ∈ ds, pinLine d = true := List.all_eq_true.mp hall
  have hprint : ∀ d ∈ ds, DeclPrintable d := by
    intro d hd
    have h := hmem d hd
    cases d <;> first | exact True.intro | cases h
  have hmemOf : ∀ {d : DeclLine}, some d ∈ declsOf (printDeclText ds) → pinLine d = true := by
    intro d hd
    rw [declsOf_printDeclText hprint] at hd
    simp only [List.mem_map, Option.some.injEq] at hd
    obtain ⟨d', hd', rfl⟩ := hd
    exact hmem d' hd'
  have hrowClause : ∀ i, some (DeclLine.row i) ∈ declsOf (printDeclText ds) →
      i < 2 ^ 64 ∧ i % 32 ∈ rowKinds ∧ (i % 32 = 4 ∨ i % 32 = 6 → 0 < i / 32) ∧
        (i % 32 = 16 → 9 ≤ i / 32) ∧
        (i % 32 = 0 ∨ i % 32 = 1 ∨ i % 32 = 2 ∨ i % 32 = 4 ∨ i % 32 = 6 ∨ i % 32 = 16 ∨
          i / 32 = 0 ∨ i = 37 ∨ i = 45 ∨ i = 54 ∨ i = 56) := by
    intro i h
    exact (pinLine_row (hmemOf h)).2
  have hrowPairClause : ∀ i j,
      some (DeclLine.row i) ∈ declsOf (printDeclText ds) →
      some (DeclLine.row j) ∈ declsOf (printDeclText ds) →
      (i % 32 = 6 → j % 32 = 6 → i / 32 = j / 32) ∧
        (i % 32 = 6 → j % 32 = 4 → i / 32 ≤ j / 32) := by
    intro i j h _
    have hne6 := (pinLine_row (hmemOf h)).1
    exact ⟨fun hi _ => (hne6 hi).elim, fun hi _ => (hne6 hi).elim⟩
  have hno : ∀ c l n, DeclLine.entry c l n ∉ ds := by
    intro c l n h
    exact absurd (hmem _ h) Bool.false_ne_true
  obtain ⟨hstripSome, hhead, hdrop, hentries⟩ := printDeclText_headerFacts hne hprint hno
  have hascii := printDeclText_ascii (ds := ds) fun d hd => by
    have h := hmem d hd
    cases d <;> first
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
      | cases h
  refine ⟨hstripSome, hascii, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      cases d with
      | none =>
        rw [declsOf_printDeclText hprint] at hd
        simp only [List.mem_map] at hd
        obtain ⟨a, _, h⟩ := hd
        cases h
      | some d' =>
        rfl
    · intro dv c ps h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro dv₁ c₁ ps₁ dv₂ c₂ ps₂ h _ _ _ _
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro dv c ps h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro dv c ps h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro b h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c₁ l c₂ n₁ n₂ h _
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c l n h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro k h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c n p r h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro q p r h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro q p r k h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro d n h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro as h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro q ws h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro q p r g h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro q p r ws h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c l n k h _
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c l n h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro n h
      exact absurd (hmemOf h) Bool.false_ne_true
    · exact hrowClause
    · intro n i h _
      exact absurd (hmemOf h) Bool.false_ne_true
    · exact hrowPairClause
    · intro i h hi
      exact absurd hi (pinLine_row (hmemOf h)).1
    · intro c n h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (hmemOf h)
      cases beq_iff_eq.mp h1
      cases beq_iff_eq.mp h2
      exact ⟨Nat.two_pow_pos 64, Nat.lt_of_lt_of_le (show (10 : Nat) < 2 ^ 4 by decide)
        (Nat.pow_le_pow_right (show (0 : Nat) < 2 by decide) (show 4 ≤ 64 by decide))⟩
    · intro l n h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro l n h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c n h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c d h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c ch h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c n h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro d n h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro q ws h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c n p r h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c b h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro q p r h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro q p r k h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro ch ts h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro d n h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro dv c ps h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro b h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro ch q side ts h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c cs h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c qs h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro k pt h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro n h
      cases beq_iff_eq.mp (hmemOf h)
      omega
    · intro q n h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (hmemOf h)
      cases beq_iff_eq.mp h1
      cases beq_iff_eq.mp h2
      exact ⟨by omega, by omega⟩
    · intro b n h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (hmemOf h)
      cases beq_iff_eq.mp h1
      cases beq_iff_eq.mp h2
      exact ⟨by omega, by omega, by omega⟩
    · intro as h _
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro c l n h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro d e h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro n h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro q h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro n p l h
      exact absurd (hmemOf h) Bool.false_ne_true
    · rw [declLines_printDeclText hprint]
      exact hnd
    · intro q p r c k _ h
      exact absurd (hmemOf h) Bool.false_ne_true
    · intro q p r h
      rcases h with h | ⟨g, h⟩ <;>
        exact absurd (hmemOf h) Bool.false_ne_true
    · intro c
      constructor
      · rintro ⟨cs, h⟩
        exact absurd (hmemOf h) Bool.false_ne_true
      · rintro ⟨qs, h⟩
        exact absurd (hmemOf h) Bool.false_ne_true
    · intro line hl
      rw [hdrop] at hl
      exact absurd hl List.not_mem_nil
  · intro i f h
    refine Or.inl ?_
    have hi : i < (lineForms (printDeclText ds)).length := by
      by_contra hc
      have hnone : (lineForms (printDeclText ds))[i]? = none :=
        List.getElem?_eq_none (Nat.le_of_not_lt hc)
      rw [hnone] at h
      cases h
    omega
  · intro c l h
    rw [hentries] at h
    simp only [List.not_mem_nil] at h

end Gabbro.Core.Goal
