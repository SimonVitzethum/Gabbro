module

public import Core.Trusted.Proofs.Goal.BlindContract

/- The row-28 pin witness text: the blind-contract text plus a declared row 31 (so every row the
   pin carries is present: 7, 18, 19, 24-27, 29 always and 31 declared), still without row 28. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The blind text with row 31 declared. -/
def blind28Ds : List DeclLine := blindDs ++ [.row 31]

theorem blind28Ds_printable : ∀ d ∈ blind28Ds, DeclPrintable d := by
  intro d hd
  rw [blind28Ds, List.mem_append] at hd
  rcases hd with hd | hd
  · exact blindDs_printable d hd
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    subst hd
    exact True.intro

theorem blind28Ds_decls : declsOf (printDeclText blind28Ds) =
    [some (DeclLine.row 3), some (DeclLine.row 5), some (DeclLine.row 7),
      some (DeclLine.row 12), some (DeclLine.row 15), some (DeclLine.row 18),
      some (DeclLine.row 19), some (DeclLine.row 24), some (DeclLine.row 25),
      some (DeclLine.row 26), some (DeclLine.row 27), some (DeclLine.label 0 1), some (DeclLine.row 31)] := by
  rw [declsOf_printDeclText blind28Ds_printable]
  rfl

theorem blind28Ds_mem {d : DeclLine} (h : some d ∈ declsOf (printDeclText blind28Ds)) :
    d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨ d = .row 12 ∨ d = .row 15 ∨ d = .row 18 ∨
      d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨ d = .row 26 ∨ d = .row 27 ∨
      d = .label 0 1 ∨ d = .row 31 := by
  rw [blind28Ds_decls] at h
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, Option.some.injEq,
    or_false] at h
  exact h

theorem blind28RowClause : ∀ i, some (DeclLine.row i) ∈ declsOf (printDeclText blind28Ds) →
    i < 2 ^ 64 ∧ i % 32 ∈ rowKinds ∧ (i % 32 = 4 ∨ i % 32 = 6 → 0 < i / 32) ∧
      (i % 32 = 16 → 9 ≤ i / 32) ∧
      (i % 32 = 0 ∨ i % 32 = 1 ∨ i % 32 = 2 ∨ i % 32 = 4 ∨ i % 32 = 6 ∨ i % 32 = 16 ∨
        i / 32 = 0) := by
  intro i h
  rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inl True.intro ))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro ))))))))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))))))))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inl True.intro ))))))))))))))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inl True.intro )))))))))))))))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inl True.intro ))))))))))))))))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr (Or.inl True.intro )))))))))))))))))))))))))))
  · cases hh
  · injection hh with hi; subst hi
    refine ⟨by omega, by show 31 ∈ rowKinds; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), fun hk => by omega, fun hk => by omega, by omega⟩

theorem blind28RowPairClause : ∀ i j,
    some (DeclLine.row i) ∈ declsOf (printDeclText blind28Ds) →
    some (DeclLine.row j) ∈ declsOf (printDeclText blind28Ds) →
    (i % 32 = 6 → j % 32 = 6 → i / 32 = j / 32) ∧
      (i % 32 = 6 → j % 32 = 4 → i / 32 ≤ j / 32) := by
  intro i j h _
  have hne6 : ∀ k, some (DeclLine.row k) ∈ declsOf (printDeclText blind28Ds) →
      k % 32 ≠ 6 := by
    intro k hk
    rcases blind28Ds_mem hk with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;>
      cases hh <;> omega
  exact ⟨fun hi _ => (hne6 i h hi).elim, fun hi _ => (hne6 i h hi).elim⟩

theorem blind28HeaderFacts :
    (stripText? 0 (printDeclText blind28Ds).toList).isSome = true ∧
    headerLen (printDeclText blind28Ds) = (lineForms (printDeclText blind28Ds)).length ∧
    (splitChars (· == '\n') (stripText 0 (printDeclText blind28Ds).toList)).dropWhile
      headerLine = [] ∧
    entriesOfText (printDeclText blind28Ds) = [] := by
  have hchars : ∀ c ∈ joinLines (blind28Ds.map fun d => joinWords (printDeclWords d)),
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
  have htoList : (printDeclText blind28Ds).toList =
      joinLines (blind28Ds.map fun d => joinWords (printDeclWords d)) := by
    show (printDeclText blind28Ds).toList = _
    exact String.toList_ofList
  have hstrip : stripText 0 (printDeclText blind28Ds).toList =
      joinLines (blind28Ds.map fun d => joinWords (printDeclWords d)) := by
    rw [htoList]; exact stripText_zero_id hchars
  have hstripSome : (stripText? 0 (printDeclText blind28Ds).toList).isSome = true := by
    rw [htoList, stripText?_zero_id hchars]; rfl
  have hmapne : blind28Ds.map (fun d => joinWords (printDeclWords d)) ≠ [] := by
    unfold blind28Ds blindDs; exact List.cons_ne_nil _ _
  have hnoNL : ∀ l ∈ blind28Ds.map (fun d => joinWords (printDeclWords d)), '\n' ∉ l := by
    intro l hl hnl
    simp only [List.mem_map] at hl
    obtain ⟨d, _, rfl⟩ := hl
    rcases mem_joinWords hnl with hsp | ⟨w, hw, hc'⟩
    · exact char_ne_of_toNat_ne (by decide) hsp
    · have hwok := wordOk_printDeclWords d hw
      exact (hwok.2 _ hc') (show wordSep '\n' = true from rfl)
  have hsplit : splitChars (· == '\n') (stripText 0 (printDeclText blind28Ds).toList) =
      blind28Ds.map (fun d => joinWords (printDeclWords d)) := by
    rw [hstrip]
    have hfilter : splitChars (· == '\n')
          (joinLines (blind28Ds.map fun d => joinWords (printDeclWords d))) =
        (splitCharsAll (· == '\n')
          (joinLines (blind28Ds.map fun d => joinWords (printDeclWords d)))).filter
          (fun w => !w.isEmpty) := rfl
    rw [hfilter, splitCharsAll_joinLines hmapne hnoNL]
    exact filter_isEmpty_map_printDeclWords blind28Ds
  have hraw : rawLines (printDeclText blind28Ds) = blind28Ds.map (fun d => joinWords (printDeclWords d)) := by
    show splitCharsAll (· == '\n') (stripText 0 (printDeclText blind28Ds).toList) = _
    rw [hstrip]
    exact splitCharsAll_joinLines hmapne hnoNL
  have hall : ∀ l ∈ blind28Ds.map (fun d => joinWords (printDeclWords d)), headerLine l = true := by
    intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨d, _, rfl⟩ := hl
    exact headerLine_joinWords_printDeclWords d
  have hhead : headerLen (printDeclText blind28Ds) = (lineForms (printDeclText blind28Ds)).length := by
    show ((rawLines (printDeclText blind28Ds)).takeWhile headerLine).length =
      ((rawLines (printDeclText blind28Ds)).map classifyLine).length
    rw [hraw, takeWhile_all_true hall]
    simp only [List.length_map]
  have hdrop : (splitChars (· == '\n') (stripText 0 (printDeclText blind28Ds).toList)).dropWhile headerLine = [] := by
    rw [hsplit]
    exact dropWhile_all_true hall
  have hentries : entriesOfText (printDeclText blind28Ds) = [] := by
    show (declLines (printDeclText blind28Ds)).filterMap (fun d => match d with
      | .entry c l => some (c, l) | _ => none) = []
    rw [declLines_printDeclText blind28Ds_printable]
    rfl
  exact ⟨hstripSome, hhead, hdrop, hentries⟩
/-- The blind-contract witness text is well formed: the declaration clauses hold on its
    twelve declared lines (row clauses: `blind28RowClause`/`blind28RowPairClause`); all in header. -/
theorem blind28WellFormed : WellFormedText (printDeclText blind28Ds) := by
  obtain ⟨hstripSome, hhead, hdrop, hentries⟩ := blind28HeaderFacts
  refine ⟨hstripSome, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      rw [blind28Ds_decls] at hd
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro dv c ps h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv₁ c₁ ps₁ dv₂ c₂ ps₂ h _ _ _ _
      rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv c ps h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv c ps h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro b h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c₁ l c₂ h _
      rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro k h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n p r h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r k h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro as h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q ws h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r g h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r ws h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c l k h _; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c l h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro n h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · exact blind28RowClause
    · intro n i h _; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · exact blind28RowPairClause
    · intro c n h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro l n h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro l n h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c d h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c ch h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q ws h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n p r h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c b h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r k h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro ch ts h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv c ps h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro b h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro ch q side ts h
      rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c cs h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c qs h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro k pt h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro n h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q n h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;>
        first
          | (injection hh with hq hn; subst hq; subst hn; exact ⟨by omega, by omega⟩)
          | cases hh
    · intro b n h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro as h _; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c l h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d e h; rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · rw [declLines_printDeclText blind28Ds_printable]
      simp only [blind28Ds, blindDs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        DeclLine.key, Option.toList_some, List.append_nil, List.nodup_append, List.nodup_cons,
        List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true, List.mem_cons,
        List.mem_singleton, List.disjoint_left]
    · intro q p r c k _ h
      rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h
      rcases h with h | ⟨g, h⟩ <;>
        rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c
      constructor
      · rintro ⟨cs, h⟩
        rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
      · rintro ⟨qs, h⟩
        rcases blind28Ds_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro line hl
      rw [hdrop] at hl
      exact absurd hl List.not_mem_nil
  · intro i f h
    refine Or.inl ?_
    have hi : i < (lineForms (printDeclText blind28Ds)).length := by
      by_contra hc
      have hnone : (lineForms (printDeclText blind28Ds))[i]? = none :=
        List.getElem?_eq_none (Nat.le_of_not_lt hc)
      rw [hnone] at h
      cases h
    omega
  · intro c l h
    rw [hentries] at h
    simp only [List.not_mem_nil] at h
/-- Satisfiable: the full text-side premise bundle of the blind-contract conjunct of `CodeModel.NonVacuous` minus
    `¬M.accepts` — on a model with empty code, a well-formed text declaring rows 3, 5, 7, 12, 15, 18, 19 and 24–27
    and question `0` at label `1` (the secret trigger) satisfies the trigger, `osOfText = 0 ≠ 1`, every forced row
    of the conjunct and `ForcedRows` whole. Row 3 is declared, so it holds unconditionally here; `GabbroGoal` forces
    it only without a fault envelope (`Goal.Statement`, faults line). Refusal is the concrete model's business. -/

theorem blind28Ds_rows : rowsOfText (printDeclText blind28Ds) =
    [3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 31, 29] := by
  show (declLines (printDeclText blind28Ds)).filterMap (fun d => match d with
    | .row i => some i | .constTime n => some (32 * n + 6) | _ => none) ++ [29] ++
    (if (declLines (printDeclText blind28Ds)).any (fun d => match d with
      | .device .. => true | .outside .. => true | _ => false) then [30] else []) = _
  rw [declLines_printDeclText blind28Ds_printable]
  rfl

/-- Satisfiable: the row-28 pin of `CodeModel.NonVacuousRest` minus `¬M.accepts` — on a model whose
    code reads the clock at address `0`, the text above (declaring rows 3, 5, 7, 12, 15, 18, 19,
    24-27 and 31, question `0` at label `1`) reads the clock without selecting row 28, carries
    every other forced row and `ForcedRowsBut28` whole. Refusal is the concrete model's business. -/
theorem row28Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧
    (∃ pc r, (M.code p).instr pc = some (.clock r)) ∧
    28 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut28 M p := by
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun pc => if pc = 0 then some (.clock 0) else none, fun _ => 0⟩,
    accepts := fun _ => false, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => []⟩ } with hMdef
  set P : String := printDeclText blind28Ds with hPdef
  have hdl : declLines P =
      [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25,
        .row 26, .row 27, .label 0 1, .row 31] :=
    declLines_printDeclText blind28Ds_printable
  have hdev : devicesOfText P = [] := by
    show ((declLines P).filterMap (fun d => match d with
        | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none)).foldl
      (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) [] = []
    rw [hdl]
    rfl
  have hcode : (M.code P).instr = fun pc => if pc = 0 then some (.clock 0) else none := by
    show (Gabbro.Core.LibAB.withDevices (M.elaborate P) (deviceBaseOfText P)
      (devicesOfText P)).instr = _
    rw [hdev]
    rfl
  have hsession : ∀ ch, (M.decl P).session ch = none := by
    intro ch
    show (declLines P).foldl (fun o d => match d with
      | .session ch' q side ts => if ch' = ch then some (q, side, ts) else o | _ => o) none =
      none
    rw [hdl]
    rfl
  have hrandom : ∀ q, (M.decl P).random q = [] := by
    intro q
    show (declLines P).foldl (fun o d => match d with
      | .random q' ws => if q' = q then ws else o | _ => o) [] = []
    rw [hdl]
    rfl
  have hguess : ∀ q, (M.decl P).guess q = none := by
    intro q
    show (declLines P).foldl (fun o d => match d with
      | .guess q' p r k => if q' = q then some (p, r, k) else o | _ => o) none = none
    rw [hdl]
    rfl
  have houtside : ∀ c, (M.decl P).outside c = false := by
    intro c
    show (declLines P).any (fun d => match d with | .outside c' _ => c' == c | _ => false) =
      false
    rw [hdl]
    rfl
  have h7 : 7 ∈ rowsOfText P := by rw [blind28Ds_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
  have h18 : 18 ∈ rowsOfText P := by rw [blind28Ds_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))
  have h19 : 19 ∈ rowsOfText P := by rw [blind28Ds_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))
  have h24 : 24 ∈ rowsOfText P := by rw [blind28Ds_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))
  have h25 : 25 ∈ rowsOfText P := by rw [blind28Ds_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))
  have h26 : 26 ∈ rowsOfText P := by rw [blind28Ds_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))
  have h27 : 27 ∈ rowsOfText P := by rw [blind28Ds_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))
  have h29 : 29 ∈ rowsOfText P := by rw [blind28Ds_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))
  have h31 : 31 ∈ rowsOfText P := by rw [blind28Ds_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))
  have hnot28 : 28 ∉ rowsOfText P := by rw [blind28Ds_rows]; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]; omega
  have hSess : ((∃ ch q side ts, (M.decl P).session ch = some (q, side, ts)) →
      20 ∈ rowsOfText P) := by
    rintro ⟨ch, q, side, ts, h⟩
    rw [hsession ch] at h
    cases h
  have hFault : ((M.decl P).faults = none → 3 ∈ rowsOfText P) := fun _ => by
    rw [blind28Ds_rows]; exact List.mem_cons.mpr (Or.inl rfl)
  have hRand : ((∃ q, (M.decl P).random q ≠ []) → 17 ∈ rowsOfText P) := by
    rintro ⟨q, h⟩
    rw [hrandom q] at h
    exact absurd rfl h
  have hGuess : ((∃ q a b k, (M.decl P).guess q = some (a, b, k)) → 17 ∈ rowsOfText P) := by
    rintro ⟨q, a, b, k, h⟩
    rw [hguess q] at h
    cases h
  have hCrypto : (((∃ pc r k d pu, (M.code P).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code P).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code P).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code P).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code P).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText P ∧ 10 ∈ rowsOfText P ∧ 12 ∈ rowsOfText P ∧ 15 ∈ rowsOfText P ∧
        23 ∈ rowsOfText P) := by
    intro h
    rcases h with ⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩ <;>
      rw [hcode] at hpc <;> by_cases h0 : pc = 0 <;> simp only [h0, ↓reduceIte] at hpc <;> cases hpc
  have hOut : (∀ c, (M.decl P).outside c = true → 32 * c ∈ rowsOfText P) := by
    intro c hc
    rw [houtside c] at hc
    cases hc
  have hDev : ((devicesOfText P ≠ [] ∨ (∃ c, (M.decl P).outside c = true)) →
      13 ∈ rowsOfText P ∧ 21 ∈ rowsOfText P ∧ 22 ∈ rowsOfText P ∧ 30 ∈ rowsOfText P) := by
    intro h
    rcases h with h | ⟨c, hc⟩
    · rw [hdev] at h; exact absurd rfl h
    · rw [houtside c] at hc; cases hc
  refine ⟨M, P, blind28WellFormed, ⟨0, 0, by rw [hcode]; exact rfl⟩, hnot28, h7, h18, h19,
    h24, h25, h26, h27, h29, h31,
    ⟨hSess, hFault, hRand, hGuess, hCrypto, fun _ => ⟨by rw [blind28Ds_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))),
      by rw [blind28Ds_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))), by rw [blind28Ds_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))⟩, hOut, hDev⟩⟩

end Gabbro.Core.Goal
