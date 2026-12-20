module

public import Core.Trusted.Goal.StatementNonVacuous
public import Core.Trusted.Proofs.Decl.PrintDeclText
public import Core.Trusted.Proofs.Goal.Lengths

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- The header-shaped facts of the blind-contract witness text: it strips, every line is a
    header line (so header length is line count, nothing follows it), and declares no entry. -/
theorem blindHeaderFacts :
    (stripText? 0 (printDeclText blindDs).toList).isSome = true ∧
    headerLen (printDeclText blindDs) = (lineForms (printDeclText blindDs)).length ∧
    (splitChars (· == '\n') (stripText 0 (printDeclText blindDs).toList)).dropWhile
      headerLine = [] ∧
    entriesOfText (printDeclText blindDs) = [] := by
  have hchars : ∀ c ∈ joinLines (blindDs.map fun d => joinWords (printDeclWords d)),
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
  have htoList : (printDeclText blindDs).toList =
      joinLines (blindDs.map fun d => joinWords (printDeclWords d)) := by
    show (printDeclText ds).toList = _
    exact String.toList_ofList
  have hstrip : stripText 0 (printDeclText blindDs).toList =
      joinLines (blindDs.map fun d => joinWords (printDeclWords d)) := by
    rw [htoList]; exact stripText_zero_id hchars
  have hstripSome : (stripText? 0 (printDeclText blindDs).toList).isSome = true := by
    rw [htoList, stripText?_zero_id hchars]; rfl
  have hmapne : blindDs.map (fun d => joinWords (printDeclWords d)) ≠ [] := by
    unfold blindDs; exact List.cons_ne_nil _ _
  have hnoNL : ∀ l ∈ blindDs.map (fun d => joinWords (printDeclWords d)), '\n' ∉ l := by
    intro l hl hnl
    simp only [List.mem_map] at hl
    obtain ⟨d, _, rfl⟩ := hl
    rcases mem_joinWords hnl with hsp | ⟨w, hw, hc'⟩
    · exact char_ne_of_toNat_ne (by decide) hsp
    · have hwok := wordOk_printDeclWords d hw
      exact (hwok.2 _ hc') (show wordSep '\n' = true from rfl)
  have hsplit : splitChars (· == '\n') (stripText 0 (printDeclText blindDs).toList) =
      blindDs.map (fun d => joinWords (printDeclWords d)) := by
    rw [hstrip]
    have hfilter : splitChars (· == '\n')
          (joinLines (blindDs.map fun d => joinWords (printDeclWords d))) =
        (splitCharsAll (· == '\n')
          (joinLines (blindDs.map fun d => joinWords (printDeclWords d)))).filter
          (fun w => !w.isEmpty) := rfl
    rw [hfilter, splitCharsAll_joinLines hmapne hnoNL]
    exact filter_isEmpty_map_printDeclWords ds
  have hraw : rawLines (printDeclText blindDs) = blindDs.map (fun d => joinWords (printDeclWords d)) := by
    show splitCharsAll (· == '\n') (stripText 0 (printDeclText blindDs).toList) = _
    rw [hstrip]
    exact splitCharsAll_joinLines hmapne hnoNL
  have hall : ∀ l ∈ blindDs.map (fun d => joinWords (printDeclWords d)), headerLine l = true := by
    intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨d, _, rfl⟩ := hl
    exact headerLine_joinWords_printDeclWords d
  have hhead : headerLen (printDeclText blindDs) = (lineForms (printDeclText blindDs)).length := by
    show ((rawLines (printDeclText blindDs)).takeWhile headerLine).length =
      ((rawLines (printDeclText blindDs)).map classifyLine).length
    rw [hraw, takeWhile_all_true hall]
    simp only [List.length_map]
  have hdrop : (splitChars (· == '\n') (stripText 0 (printDeclText blindDs).toList)).dropWhile headerLine = [] := by
    rw [hsplit]
    exact dropWhile_all_true hall
  have hentries : entriesOfText (printDeclText blindDs) = [] := by
    show (declLines (printDeclText blindDs)).filterMap (fun d => match d with
      | .entry c l => some (c, l) | _ => none) = []
    rw [declLines_printDeclText blindDs_printable]
    rfl
  exact ⟨hstripSome, hhead, hdrop, hentries⟩
/-- The blind-contract witness text is well formed: the declaration clauses hold on its
    twelve declared lines (row clauses: `blindRowClause`/`blindRowPairClause`); all in header. -/
theorem blindWellFormed : WellFormedText (printDeclText blindDs) := by
  obtain ⟨hstripSome, hhead, hdrop, hentries⟩ := blindHeaderFacts
  refine ⟨hstripSome, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      rw [hdecls] at hd
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro dv c ps h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv₁ c₁ ps₁ dv₂ c₂ ps₂ h _ _ _ _
      rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv c ps h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv c ps h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro b h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c₁ l c₂ h _
      rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro k h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n p r h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r k h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro as h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q ws h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r g h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r ws h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c l k h _; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c l h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro n h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · exact blindRowClause
    · intro n i h _; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · exact blindRowPairClause
    · intro c n h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro l n h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro l n h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c d h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c ch h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q ws h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n p r h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c b h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r k h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro ch ts h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv c ps h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro b h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro ch q side ts h
      rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c cs h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c qs h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro k pt h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro n h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q n h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;>
        first
          | (injection hh with hq hn; subst hq; subst hn; exact ⟨by omega, by omega⟩)
          | cases hh
    · intro b n h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro as h _; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c l h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d e h; rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · rw [hdl]
      simp only [List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
        List.append_nil, List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true,
        and_true]
    · intro q p r c k _ h
      rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h
      rcases h with h | ⟨g, h⟩ <;>
        rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c
      constructor
      · rintro ⟨cs, h⟩
        rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
      · rintro ⟨qs, h⟩
        rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro line hl
      rw [hdrop] at hl
      exact absurd hl List.not_mem_nil
  · intro c l h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro i h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        exact List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        exact List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        exact List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_self
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        exact List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        exact List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        exact List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        exact List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_self
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        exact List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        exact List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_self
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        exact List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        exact List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| 
          List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self
      · cases hh
    · intro n i h _; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro i j h h'; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;>
        rcases hmem h' with hh' | hh' | hh' | hh' | hh' | hh' | hh' | hh' | hh' | hh' | hh' |
          hh' <;> cases hh <;> cases hh' <;> omega
    · intro c n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro l n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro l n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c d h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c ch h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q ws h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n p r h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c b h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r k h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro ch ts h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv c ps h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro b h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro ch q side ts h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c cs h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c qs h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro k pt h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
      · cases hh
      · cases hh
      · cases hh
      · cases hh
      · cases hh
      · cases hh
      · cases hh
      · cases hh
      · cases hh
      · cases hh
      · cases hh
      · injection hh with hq hn; subst hq; subst hn
        exact ⟨by omega, by omega⟩
    · intro b n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro as h _; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c l h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d e h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · rw [hdl]
      simp only [List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
        List.append_nil, List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true,
        and_true]
    · intro q p r c k _ h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h
      rcases h with h | ⟨g, h⟩ <;>
        rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c
      constructor
      · rintro ⟨cs, h⟩
        rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
      · rintro ⟨qs, h⟩
        rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro line hl
      rw [hdrop] at hl
      exact absurd hl List.not_mem_nil
  · intro i f h
    refine Or.inl ?_
    have hi : i < (lineForms P).length := by
      by_contra hc
      have hnone : (lineForms P)[i]? = none :=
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
theorem blindContractRefuser_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧
    ((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc =
            some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧
            lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) ∧
    osOfText p ≠ 1 ∧
    5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧
    3 ∈ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    ForcedRows M p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧
    ((∃ q, (M.decl p).random q ≠ []) → 17 ∈ rowsOfText p) ∧
    ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧
        23 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p) := by
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => false, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => []⟩ } with hMdef
  set P : String := printDeclText blindDs with hPdef
  have hdl : declLines P =
      [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25,
        .row 26, .row 27, .label 0 1] :=
    declLines_printDeclText blindDs_printable
  have hrows : rowsOfText P = [3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27] := by
    show (declLines P).filterMap (fun d => match d with
      | .row i => some i | .constTime n => some (32 * n + 6) | _ => none) = _
    rw [hdl]
    rfl
  have hlab : labelOfText P 0 = 1 := by
    show (declLines P).foldl (fun n d => match d with
      | .label q' m => if q' = 0 then m else n | _ => n) 0 = 1
    rw [hdl]
    rfl
  have hos : osOfText P = 0 := by
    show (declLines P).foldl (fun b d => match d with | .os n => n | _ => b) 0 = 0
    rw [hdl]
    rfl
  have hdev : devicesOfText P = [] := by
    show ((declLines P).filterMap (fun d => match d with
        | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none)).foldl
      (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) [] = []
    rw [hdl]
    rfl
  have hcode : (M.code P).instr = fun _ => none := by
    show (Gabbro.Core.LibAB.withDevices (M.elaborate P) (deviceBaseOfText P)
      (devicesOfText P)).instr = fun _ => none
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
  have h3 : 3 ∈ rowsOfText P := by rw [hrows]; simp only [List.mem_cons, List.not_mem_nil, or_false] <;> exact
    Or.inl True.intro 
  have h5 : 5 ∈ rowsOfText P := by rw [hrows]; simp only [List.mem_cons, List.not_mem_nil, or_false] <;> exact
    Or.inr ( Or.inl True.intro )
  have h7 : 7 ∈ rowsOfText P := by rw [hrows]; simp only [List.mem_cons, List.not_mem_nil, or_false] <;> exact
    Or.inr ( Or.inr ( Or.inl True.intro ))
  have h12 : 12 ∈ rowsOfText P := by rw [hrows]; simp only [List.mem_cons, List.not_mem_nil, or_false] <;> exact
    Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))
  have h15 : 15 ∈ rowsOfText P := by rw [hrows]; simp only [List.mem_cons, List.not_mem_nil, or_false] <;> exact
    Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro ))))
  have h18 : 18 ∈ rowsOfText P := by rw [hrows]; simp only [List.mem_cons, List.not_mem_nil, or_false] <;> exact
    Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))))
  have h19 : 19 ∈ rowsOfText P := by rw [hrows]; simp only [List.mem_cons, List.not_mem_nil, or_false] <;> exact
    Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro ))))))
  have h24 : 24 ∈ rowsOfText P := by rw [hrows]; simp only [List.mem_cons, List.not_mem_nil, or_false] <;> exact
    Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))))))
  have h25 : 25 ∈ rowsOfText P := by rw [hrows]; simp only [List.mem_cons, List.not_mem_nil, or_false] <;> exact
    Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro ))))))))
  have h26 : 26 ∈ rowsOfText P := by rw [hrows]; simp only [List.mem_cons, List.not_mem_nil, or_false] <;> exact
    Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))))))))
  have h27 : 27 ∈ rowsOfText P := by rw [hrows]; simp only [List.mem_cons, List.not_mem_nil, or_false] <;> exact
    Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro ))))))))))
  have hSess : ((∃ ch q side ts, (M.decl P).session ch = some (q, side, ts)) →
      20 ∈ rowsOfText P) := by
    rintro ⟨ch, q, side, ts, h⟩
    rw [hsession ch] at h
    cases h
  have hFault : ((M.decl P).faults = none → 3 ∈ rowsOfText P) := fun _ => h3
  have hRand : ((∃ q, (M.decl P).random q ≠ []) → 17 ∈ rowsOfText P) := by
    rintro ⟨q, h⟩
    rw [hrandom q] at h
    exact absurd rfl h
  have hGuess : ((∃ q a b k, (M.decl P).guess q = some (a, b, k)) →
      17 ∈ rowsOfText P) := by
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
      rw [hcode] at hpc <;> cases hpc
  have hOut : (∀ c, (M.decl P).outside c = true → 32 * c ∈ rowsOfText P) := by
    intro c hc
    rw [houtside c] at hc
    cases hc
  have hDev : ((devicesOfText P ≠ [] ∨ (∃ c, (M.decl P).outside c = true)) →
      13 ∈ rowsOfText P ∧ 21 ∈ rowsOfText P ∧ 22 ∈ rowsOfText P) := by
    intro h
    rcases h with h | ⟨c, hc⟩
    · rw [hdev] at h; exact absurd rfl h
    · rw [houtside c] at hc; cases hc
  have hForced : ForcedRows M P :=
    ⟨hSess, hFault, hRand, hGuess, hCrypto, fun _ => ⟨h5, h12, h15⟩, hOut, hDev⟩
  have hWF : WellFormedText P := blindWellFormed
  refine ⟨M, P, hWF,
    Or.inl ⟨0, by rw [hlab]; omega⟩, by rw [hos]; omega,
    h5, h12, h15, h3, h7, h18, h19, h24, h25, h26, h27,
    hForced, hSess, hFault, hRand, hGuess, hCrypto, hOut, hDev⟩
end Gabbro.Core.Goal
