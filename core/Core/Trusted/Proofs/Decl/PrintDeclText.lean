module

public import Core.Staged.Decl.PrintDecl
public import Core.Trusted.Proofs.Decl.DeclRoundTrip
public import Core.Trusted.Proofs.Decl.PrintDeclTheorems
public import Core.Trusted.Proofs.Decl.DeviceNamesTheorems

@[expose] public section

namespace Gabbro.Core.Ref

/-
  Word correctness and text reading of printed declarations: every word of a printed
  declaration is a word, its printed line begins a header, and `declsOf` reads a printed
  declaration text back to its declarations.
-/

/-- Every word of a printed declaration is a word. -/
theorem wordOk_declWordsOf (d : DeclLine) {w : List Char} (hw : w ∈ declWordsOf d) :
    WordOk w := by
  cases d with
  | constTime n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl
    · exact wordOk_consttime_word
    · exact wordOk_numWord _
  | budget d n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_budget_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | memLimit d n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_memlimit_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | holdLimit l n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_holdlimit_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | outside c k =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_outside_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | domain c d =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_domain_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | row i =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl
    · exact wordOk_row_word
    · exact wordOk_numWord _
  | release c ch =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_release_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | level d n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_level_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | reveal c n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_reveal_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | terminates c =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl
    · exact wordOk_terminates_word
    · exact wordOk_numWord _
  | endless c =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl
    · exact wordOk_endless_word
    · exact wordOk_numWord _
  | items c =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl
    · exact wordOk_items_word
    · exact wordOk_numWord _
  | expected c b =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_expected_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | share d n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_share_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | os n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl
    · exact wordOk_os_word
    · exact wordOk_numWord _
  | label q n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_label_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | durable b n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_durable_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | switch d e =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_switch_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | entry c line n =>
    simp only [declWordsOf, List.mem_cons] at hw
    rcases hw with rfl | rfl | rfl | hw
    · exact wordOk_entry_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · split at hw
      · exact absurd hw List.not_mem_nil
      · cases List.mem_singleton.mp hw
        exact wordOk_numWord _
  | isolated n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl
    · exact wordOk_isolated_word
    · exact wordOk_numWord _
  | deviceBase b =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl
    · exact wordOk_devicebase_word
    · exact wordOk_numWord _
  | deterministic  =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    · exact wordOk_deterministic_word
  | opens timing =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    cases timing
    · exact wordOk_openfrequency_word
    · exact wordOk_opentiming_word
  | recover atoms =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|hw
    · exact wordOk_recover_word
    · exact wordOk_printAtoms hw
  | random q ws =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|hw
    · exact wordOk_random_word
    · exact wordOk_numWord _
    · exact wordOk_map_numWord hw
  | ends c n p r =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact wordOk_ends_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | privacy q p r =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact wordOk_privacy_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | channel n p l =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact wordOk_channel_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | guess q p r k =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact wordOk_guess_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | protocol ch ts =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|hw
    · exact wordOk_protocol_word
    · exact wordOk_numWord _
    · exact wordOk_flatten3Word hw
  | device d c ps =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|hw
    · exact wordOk_device_word
    · exact wordOk_nameOfDevice _
    · exact wordOk_numWord _
    · exact wordOk_map_numWord hw
  | session ch q side ts =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|hw
    · exact wordOk_session_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_flatten4Word hw
  | sends c chs =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|hw
    · exact wordOk_sends_word
    · exact wordOk_numWord _
    · exact wordOk_map_numWord hw
  | asks c qs =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|hw
    · exact wordOk_asks_word
    · exact wordOk_numWord _
    · exact wordOk_map_numWord hw
  | faults k point =>
    cases point with
    | none =>
      simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact wordOk_faults_word
      · exact wordOk_numWord _
    | some p =>
      simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact wordOk_faults_word
      · exact wordOk_numWord _
      · exact wordOk_numWord _

/-- Every word of a printed declaration line, `declare` included, is a word. -/
theorem wordOk_printDeclWords (d : DeclLine) {w : List Char} (hw : w ∈ printDeclWords d) :
    WordOk w := by
  simp only [printDeclWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | hw
  · exact wordOk_declare_word
  · exact wordOk_declWordsOf d hw


theorem not_sep_of_not_wordSep {c : Char} (h : ¬ wordSep c) :
    ¬ isSepChar c := by
  intro hs
  cases hw : isWordChar c with
  | false =>
    have hweq : wordSep c = !isWordChar c := rfl
    exact h (by simp only [hweq, hw, Bool.not_false])
  | true =>
    simp only [isSepChar, hw, Bool.not_true, Bool.false_and] at hs
    exact Bool.false_ne_true hs

theorem wordsOf_printDeclWords (d : DeclLine) :
    wordsOf (joinWords (printDeclWords d)) = printDeclWords d :=
  splitChars_joinWords_gen (show isSepChar ' ' = true from rfl)
    (fun w hw => ⟨(wordOk_printDeclWords d hw).1,
      fun c hc => not_sep_of_not_wordSep ((wordOk_printDeclWords d hw).2 c hc)⟩)

theorem headerLine_joinWords_printDeclWords (d : DeclLine) :
    headerLine (joinWords (printDeclWords d)) = true := by
  have hno : (joinWords (printDeclWords d)).contains '=' = false := by
    cases hc : (joinWords (printDeclWords d)).contains '=' with
    | false => rfl
    | true =>
      rcases mem_joinWords (List.contains_iff_mem.mp hc) with h | ⟨w, hw, hcw⟩
      · exact absurd h (char_ne_of_toNat_ne (by decide))
      · exact absurd (show wordSep '=' = true from rfl) ((wordOk_printDeclWords d hw).2 '=' hcw)
  have hhead : isAssignHead (joinWords (printDeclWords d)) = false := by
    simp only [isAssignHead, hno, Bool.false_and]
  simp only [headerLine, hhead, ↓reduceIte]
  rw [wordsOf_printDeclWords, printDeclWords]
  cases d <;> first | rfl | (cases ‹Option Nat› <;> rfl) | (cases ‹Bool› <;> rfl)

theorem takeWhile_all_true {p : List Char → Bool} {ls : List (List Char)}
    (h : ∀ l ∈ ls, p l = true) : ls.takeWhile p = ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hl : p l = true := h l List.mem_cons_self
    have hls : ∀ x ∈ ls, p x = true := fun x hx => h x (List.mem_cons_of_mem l hx)
    simp only [List.takeWhile_cons, hl, if_true, ih hls]

theorem isEmpty_joinWords_printDeclWords (d : DeclLine) :
    (joinWords (printDeclWords d)).isEmpty = false := by
  have hmem : 'd' ∈ joinWords (printDeclWords d) := by
    cases hd : declWordsOf d with
    | nil =>
      have hj : joinWords (printDeclWords d) = "declare".toList := by
        simp only [printDeclWords, hd, joinWords, List.isEmpty_nil, ite_true, List.append_nil]
      rw [hj]
      exact List.mem_cons_self
    | cons w ws =>
      have hj : joinWords (printDeclWords d) =
          "declare".toList ++ (' ' :: joinWords (declWordsOf d)) := by
        simp only [printDeclWords, hd, joinWords, List.isEmpty_cons, Bool.false_eq_true,
          ite_false]
      rw [hj]
      exact List.mem_append_left _ List.mem_cons_self
  cases h2 : joinWords (printDeclWords d) with
  | nil =>
    rw [h2] at hmem
    simp only [List.not_mem_nil] at hmem
  | cons c t => rfl

theorem filterMap_printDeclWords {ds : List DeclLine}
    (hds : ∀ d ∈ ds, DeclPrintable d) :
    (ds.map fun d => joinWords (printDeclWords d)).filterMap
      (fun line => match wordsOf line with
        | w :: rest => if w == "declare".toList then some (declOfWords rest) else none
        | [] => none) = ds.map some := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : DeclPrintable d := hds d List.mem_cons_self
    have hds' : ∀ x ∈ ds, DeclPrintable x := fun x hx => hds x (List.mem_cons_of_mem d hx)
    simp only [List.map_cons, List.filterMap_cons, wordsOf_printDeclWords, ih hds']
    simp only [printDeclWords, beq_iff_eq, eq_self_iff_true, ite_true,
      declOfWords_printDecl hd, List.map_cons]

theorem filter_isEmpty_map_printDeclWords (ds : List DeclLine) :
    (ds.map fun d => joinWords (printDeclWords d)).filter (fun w => !w.isEmpty) =
      ds.map fun d => joinWords (printDeclWords d) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.filter_cons, isEmpty_joinWords_printDeclWords, Bool.not_false,
      ite_true, ih]

/-- A printed declaration text reads back to its declarations. -/
theorem declsOf_printDeclText {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d) :
    declsOf (printDeclText ds) = ds.map some := by
  have hstrip : ∀ ds : List DeclLine, stripText 0 (printDeclText ds).toList =
      joinLines (ds.map fun d => joinWords (printDeclWords d)) := by
    intro ds
    rw [show (printDeclText ds).toList =
        joinLines (ds.map fun d => joinWords (printDeclWords d)) from String.toList_ofList]
    apply stripText_zero_id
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
  have hsplit : ∀ ds : List DeclLine, ds ≠ [] →
      splitChars (· == '\n') (stripText 0 (printDeclText ds).toList) =
        ds.map fun d => joinWords (printDeclWords d) := by
    intro ds hne
    rw [hstrip ds]
    have hfilter : splitChars (· == '\n')
          (joinLines (ds.map fun d => joinWords (printDeclWords d))) =
        (splitCharsAll (· == '\n')
          (joinLines (ds.map fun d => joinWords (printDeclWords d)))).filter
          (fun w => !w.isEmpty) := rfl
    rw [hfilter]
    have hmapne : ds.map (fun d => joinWords (printDeclWords d)) ≠ [] := by
      cases ds with
      | nil => exact absurd rfl hne
      | cons d ds => exact List.cons_ne_nil _ _
    rw [splitCharsAll_joinLines hmapne (by
      intro l hl hnl
      simp only [List.mem_map] at hl
      obtain ⟨d, _, rfl⟩ := hl
      rcases mem_joinWords hnl with hsp | ⟨w, hw, hc'⟩
      · exact char_ne_of_toNat_ne (by decide) hsp
      · have hwok := wordOk_printDeclWords d hw
        exact (hwok.2 _ hc') (show wordSep '\n' = true from rfl))]
    exact filter_isEmpty_map_printDeclWords ds
  cases ds with
  | nil => rfl
  | cons d ds =>
    simp only [declsOf, headerOf, hsplit (d :: ds) (List.cons_ne_nil _ _)]
    rw [takeWhile_all_true (p := headerLine) (by
      intro l hl
      simp only [List.mem_map] at hl
      obtain ⟨d', _, rfl⟩ := hl
      exact headerLine_joinWords_printDeclWords d')]
    exact filterMap_printDeclWords hds

/-- The declarations a printed declaration text reads are the printed ones. -/
theorem declLines_printDeclText {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d) :
    declLines (printDeclText ds) = ds := by
  simp only [declLines, declsOf_printDeclText hds]
  exact filterMap_some_map ds

end Gabbro.Core.Ref
