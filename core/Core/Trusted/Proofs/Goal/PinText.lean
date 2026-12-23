module

public import Core.Trusted.Proofs.Goal.Lengths
public import Core.Trusted.Proofs.Decl.PrintDeclText
public import Core.Trusted.Proofs.Decl.PrintAscii

/- Generic header and well-formedness facts for the row-pin witness texts: a printed declaration
   text whose declared lines all lie in the pin line set (the rows the pins declare, question `0`
   at label `1`, and optionally `os 1`) is well formed, provided its declaration keys do not
   repeat. The per-pin texts in `Goal.BlindContract`, `Goal.Row28Pin` and `Goal.RowPins` are
   instances; the row, label and os lines are printable, carry no other declaration clause, and
   satisfy the row clauses since every declared row kind lies in `rowKinds` (`0`–`31`). -/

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
    (hds : ∀ d ∈ ds, DeclPrintable d) (hno : ∀ c l, DeclLine.entry c l ∉ ds) :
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
  have hnil : ∀ (ds : List DeclLine), (∀ c l, DeclLine.entry c l ∉ ds) →
      ds.filterMap (fun d => match d with | .entry c l => some (c, l) | _ => none) = [] := by
    intro ds
    induction ds with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro hnoDs
      have ih' := ih (fun c l h => hnoDs c l (List.mem_cons_of_mem d h))
      simp only [List.filterMap_cons, ih', List.append_nil]
      cases d <;> first
        | rfl
        | exact (hnoDs _ _ List.mem_cons_self).elim
  have hentries : entriesOfText (printDeclText ds) = [] := by
    show (declLines (printDeclText ds)).filterMap (fun d => match d with
      | .entry c l => some (c, l) | _ => none) = []
    rw [declLines_printDeclText hds]
    exact hnil ds hno
  exact ⟨hstripSome, hhead, hdrop, hentries⟩

/-- A printed declaration text all of whose lines lie in the pin line set (rows 3, 5, 7, 12, 15,
    18, 19, 24–27, 31, question `0` at label `1`, `os 1`) or declare two durable words, with no repeated
    declaration key, is well formed. -/
theorem printDeclText_wellFormed_durable {ds : List DeclLine} (hne : ds ≠ [])
    (hmem : ∀ d ∈ ds, d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨ d = .row 12 ∨ d = .row 15 ∨
      d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨ d = .row 26 ∨ d = .row 27 ∨
      d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 ∨ d = .budget 0 10 ∨ d = .durable (2 ^ 29) 2)
    (hnd : (ds.filterMap DeclLine.key).Nodup) :
    WellFormedText (printDeclText ds) := by
  have hprint : ∀ d ∈ ds, DeclPrintable d := by
    intro d hd
    rcases hmem d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> exact True.intro
  have hmemOf : ∀ {d : DeclLine}, some d ∈ declsOf (printDeclText ds) →
      d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨ d = .row 12 ∨ d = .row 15 ∨
      d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨ d = .row 26 ∨ d = .row 27 ∨
      d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 ∨ d = .budget 0 10 ∨ d = .durable (2 ^ 29) 2 := by
    intro d hd
    rw [declsOf_printDeclText hprint] at hd
    simp only [List.mem_map, Option.some.injEq] at hd
    obtain ⟨d', hd', rfl⟩ := hd
    exact hmem d' hd'
  have hrowClause : ∀ i, some (DeclLine.row i) ∈ declsOf (printDeclText ds) →
      i < 2 ^ 64 ∧ i % 32 ∈ rowKinds ∧ (i % 32 = 4 ∨ i % 32 = 6 → 0 < i / 32) ∧
        (i % 32 = 16 → 9 ≤ i / 32) ∧
        (i % 32 = 0 ∨ i % 32 = 1 ∨ i % 32 = 2 ∨ i % 32 = 4 ∨ i % 32 = 6 ∨ i % 32 = 16 ∨
          i / 32 = 0) := by
    intro i h
    rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;>
      first
        | (injection hh with hi; subst hi;
            exact ⟨by omega, mem_rowKinds_of_le (by omega), fun hk => by omega,
              fun hk => by omega, by omega⟩)
        | cases hh
  have hrowPairClause : ∀ i j,
      some (DeclLine.row i) ∈ declsOf (printDeclText ds) →
      some (DeclLine.row j) ∈ declsOf (printDeclText ds) →
      (i % 32 = 6 → j % 32 = 6 → i / 32 = j / 32) ∧
        (i % 32 = 6 → j % 32 = 4 → i / 32 ≤ j / 32) := by
    intro i j h _
    have hne6 : ∀ k, some (DeclLine.row k) ∈ declsOf (printDeclText ds) →
        k % 32 ≠ 6 := by
      intro k hk
      rcases hmemOf hk with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;>
        first
          | (injection hh with hk'; subst hk'; omega)
          | cases hh
    exact ⟨fun hi _ => (hne6 i h hi).elim, fun hi _ => (hne6 i h hi).elim⟩
  have hno : ∀ c l, DeclLine.entry c l ∉ ds := by
    intro c l h
    rcases hmem _ h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;>
      cases hh
  obtain ⟨hstripSome, hhead, hdrop, hentries⟩ := printDeclText_headerFacts hne hprint hno
  have hascii := printDeclText_ascii (ds := ds) fun d hd => by
    rcases hmem d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
  refine ⟨hstripSome, hascii, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      cases d with
      | none =>
        rw [declsOf_printDeclText hprint] at hd
        simp only [List.mem_map] at hd
        obtain ⟨a, _, h⟩ := hd
        cases h
      | some d' =>
        rcases hmemOf hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> rfl
    · intro dv c ps h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv₁ c₁ ps₁ dv₂ c₂ ps₂ h _ _ _ _
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv c ps h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv c ps h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro b h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro c₁ l c₂ h _
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro k h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro c n p r h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r k h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro as h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro q ws h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r g h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r ws h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c l k h _
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c l h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro n h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · exact hrowClause
    · intro n i h _
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · exact hrowPairClause
    · intro i h hi
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;>
        first
          | (injection hh with hi'; subst hi'; exact absurd hi (by omega))
          | cases hh
    · intro c n h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh |
        hh | hh <;> cases hh
      exact ⟨Nat.two_pow_pos 64, Nat.lt_of_lt_of_le (show (10 : Nat) < 2 ^ 4 by decide)
        (Nat.pow_le_pow_right (show (0 : Nat) < 2 by decide) (show 4 ≤ 64 by decide))⟩
    · intro l n h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro l n h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro c n h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro c d h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro c ch h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro q ws h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n p r h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro c b h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro q p r h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r k h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro ch ts h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro dv c ps h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro b h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro ch q side ts h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c cs h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c qs h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro k pt h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro n h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
      <;> cases hh <;> omega
    · intro q n h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh |
        hh <;>
        first
          | (injection hh with hq hn; subst hq; subst hn; exact ⟨by omega, by omega⟩)
          | cases hh
    · intro b n h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh |
        hh <;>
        first
          | (injection hh with hb hn; subst hb; subst hn; exact ⟨by omega, by omega, by omega⟩)
          | cases hh
    · intro as h _
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c l h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro d e h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro n h; rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    <;> cases hh
    · intro n p l h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · rw [declLines_printDeclText hprint]
      exact hnd
    · intro q p r c k _ h
      rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h
      rcases h with h | ⟨g, h⟩ <;>
        rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c
      constructor
      · rintro ⟨cs, h⟩
        rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
      · rintro ⟨qs, h⟩
        rcases hmemOf h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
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

/-- A printed declaration text all of whose lines lie in the pin line set (rows 3, 5, 7, 12, 15,
    18, 19, 24–27, 31, question `0` at label `1`, `os 1`), with no repeated declaration key, is
    well formed. -/
theorem printDeclText_wellFormed {ds : List DeclLine} (hne : ds ≠ [])
    (hmem : ∀ d ∈ ds, d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨ d = .row 12 ∨ d = .row 15 ∨
      d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨ d = .row 26 ∨ d = .row 27 ∨
      d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 ∨ d = .budget 0 10)
    (hnd : (ds.filterMap DeclLine.key).Nodup) :
    WellFormedText (printDeclText ds) :=
  printDeclText_wellFormed_durable hne (fun d hd => by
    rcases hmem d hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))) hnd

/-- The blind text with row 31 declared: the blind pin's witness text (every forced row except
    the blind contract, row 31 included). -/
def blindDs31 : List DeclLine := blindDs ++ [.row 31]

theorem blindDs31_printable : ∀ d ∈ blindDs31, DeclPrintable d := by
  intro d hd
  rw [blindDs31, List.mem_append] at hd
  rcases hd with hd | hd
  · exact blindDs_printable d hd
  · simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro

theorem blindDs31_declLines : declLines (printDeclText blindDs31) =
    [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25,
      .row 26, .row 27, .label 0 1, .row 31] :=
  declLines_printDeclText blindDs31_printable

theorem blindDs31_mem : ∀ d ∈ blindDs31, d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨
    d = .row 12 ∨ d = .row 15 ∨ d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨
    d = .row 26 ∨ d = .row 27 ∨ d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 ∨
    d = .budget 0 10 := by
  intro d hd
  rw [blindDs31, List.mem_append] at hd
  rcases hd with hd | hd
  · simp only [blindDs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))
  · simp only [List.mem_singleton] at hd
    subst hd
    (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))

theorem blindDs31_wellFormed : WellFormedText (printDeclText blindDs31) := by
  apply printDeclText_wellFormed
  · unfold blindDs31 blindDs
    exact List.cons_ne_nil _ _
  · exact blindDs31_mem
  · show ((blindDs ++ [DeclLine.row 31]).filterMap DeclLine.key).Nodup
    simp only [blindDs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      DeclLine.key, Option.toList_some, List.append_nil, List.nodup_append, List.nodup_cons,
      List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true, List.mem_cons,
      List.mem_singleton, List.disjoint_left]

theorem blindDs31_rows : rowsOfText (printDeclText blindDs31) =
    [3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 31, 29, 30] := by
  show (declLines (printDeclText blindDs31)).flatMap (fun d => match d with
    | .row i => [i] | .constTime n => [32 * n + 6]
    | .isolated n => [32 * n + 1, 32 * n + 2, 14]
    | _ => []) ++ [29, 30] = _
  rw [blindDs31_declLines]
  rfl

/-- The blind text with `os 1` declared: the row-31 pin's witness text (every forced row,
    the blind contract included, row 31 missing). -/
def blindDsOs : List DeclLine := blindDs ++ [.os 1]

theorem blindDsOs_printable : ∀ d ∈ blindDsOs, DeclPrintable d := by
  intro d hd
  rw [blindDsOs, List.mem_append] at hd
  rcases hd with hd | hd
  · exact blindDs_printable d hd
  · simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro

theorem blindDsOs_declLines : declLines (printDeclText blindDsOs) =
    [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25,
      .row 26, .row 27, .label 0 1, .os 1] :=
  declLines_printDeclText blindDsOs_printable

theorem blindDsOs_mem : ∀ d ∈ blindDsOs, d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨
    d = .row 12 ∨ d = .row 15 ∨ d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨
    d = .row 26 ∨ d = .row 27 ∨ d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 ∨
    d = .budget 0 10 := by
  intro d hd
  rw [blindDsOs, List.mem_append] at hd
  rcases hd with hd | hd
  · simp only [blindDs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))
  · simp only [List.mem_singleton] at hd
    subst hd
    (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))

theorem blindDsOs_wellFormed : WellFormedText (printDeclText blindDsOs) := by
  apply printDeclText_wellFormed
  · unfold blindDsOs blindDs
    exact List.cons_ne_nil _ _
  · exact blindDsOs_mem
  · show ((blindDs ++ [DeclLine.os 1]).filterMap DeclLine.key).Nodup
    simp only [blindDs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      DeclLine.key, Option.toList_some, List.append_nil, List.nodup_append, List.nodup_cons,
      List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true, List.mem_cons,
      List.mem_singleton, List.disjoint_left]
    refine ⟨True.intro, True.intro, ?_⟩
    rintro a (rfl | ha) b (rfl | hb)
    · intro hcon
      simp only [Prod.mk.injEq] at hcon
      omega
    · exact False.elim hb
    · exact False.elim ha
    · exact False.elim ha

theorem blindDsOs_rows : rowsOfText (printDeclText blindDsOs) =
    [3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29, 30] := by
  show (declLines (printDeclText blindDsOs)).flatMap (fun d => match d with
    | .row i => [i] | .constTime n => [32 * n + 6]
    | .isolated n => [32 * n + 1, 32 * n + 2, 14]
    | _ => []) ++ [29, 30] = _
  rw [blindDsOs_declLines]
  rfl

end Gabbro.Core.Goal
