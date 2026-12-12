module

public import Core.Trusted.Decl.PrintText
public import Core.Trusted.Proofs.Decl.RoundTrip
public import Core.Trusted.Decl.Elaborate
public import Core.Trusted.Proofs.Decl.PrintTheorems

@[expose] public section

namespace Gabbro.Core.Ref

/-
  The theorems of `Decl/PrintText`, proved outside tier 1 (theorems are leaves; the
  definitions they use stay in tier 1).
-/

theorem splitChars_eq (sep : Char → Bool) (cs : List Char) :
    splitChars sep cs =
      (cs.foldr (splitStep sep) [[]]).filter (fun w => !w.isEmpty) :=
  rfl

theorem foldr_splitStep_ne_nil {sep : Char → Bool} {cs : List Char} {a : List Char}
    {acc : List (List Char)} :
    (cs.foldr (splitStep sep) (a :: acc)) ≠ [] := by
  induction cs generalizing a acc with
  | nil => exact List.cons_ne_nil _ _
  | cons c cs ih =>
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (ih (a := a) (acc := acc))
    simp only [List.foldr_cons, hx, splitStep]
    split
    · exact List.cons_ne_nil _ _
    · exact List.cons_ne_nil _ _

theorem foldr_splitStep_append_word {sep : Char → Bool} {w cs : List Char}
    (hw : ∀ c ∈ w, ¬ sep c) {a : List Char} {acc : List (List Char)} :
    (w ++ cs).foldr (splitStep sep) (a :: acc) =
      match cs.foldr (splitStep sep) (a :: acc) with
      | [] => [w]
      | x :: xs => (w ++ x) :: xs := by
  induction w generalizing a with
  | nil =>
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil
      (foldr_splitStep_ne_nil (sep := sep) (cs := cs) (a := a) (acc := acc))
    simp only [List.nil_append, hx]
  | cons c w ih =>
    have hc : ¬ sep c := hw c List.mem_cons_self
    have hw' : ∀ x ∈ w, ¬ sep x := fun x hx => hw x (List.mem_cons_of_mem c hx)
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil
      (foldr_splitStep_ne_nil (sep := sep) (cs := cs) (a := a) (acc := acc))
    simp only [List.cons_append, List.foldr_cons, hx, ih hw', hc, Bool.false_eq_true, ite_false,
      splitStep]

theorem splitChars_joinWords_gen {sep : Char → Bool} (hsep : sep ' ' = true)
    {ws : List (List Char)} (h : ∀ w ∈ ws, w ≠ [] ∧ ∀ c ∈ w, ¬ sep c) :
    splitChars sep (joinWords ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw := h w List.mem_cons_self
    have hws : ∀ u ∈ ws, u ≠ [] ∧ ∀ c ∈ u, ¬ sep c :=
      fun u hu => h u (List.mem_cons_of_mem w hu)
    have hne : w.isEmpty = false := by
      cases w with
      | nil => exact absurd rfl hw.1
      | cons c t => rfl
    cases ws with
    | nil =>
      have hj : joinWords [w] = w := by
        simp only [joinWords, List.isEmpty_nil, ite_true, List.append_nil]
      rw [hj, splitChars_eq]
      have hF := foldr_splitStep_append_word (sep := sep) (w := w) (cs := ([] : List Char))
        hw.2 (a := ([] : List Char)) (acc := ([] : List (List Char)))
      simp only [List.append_nil, List.foldr_nil] at hF
      rw [hF]
      simp only [List.filter_cons, hne, Bool.not_false, ite_true, List.filter_nil]
    | cons u us =>
      have hj : joinWords (w :: u :: us) = w ++ ' ' :: joinWords (u :: us) := by
        simp only [joinWords, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      rw [hj, splitChars_eq]
      have hF := foldr_splitStep_append_word (sep := sep) (w := w)
        (cs := ' ' :: joinWords (u :: us)) hw.2 (a := ([] : List Char))
        (acc := ([] : List (List Char)))
      have hFcs : (' ' :: joinWords (u :: us)).foldr (splitStep sep) [[]] =
          [] :: (joinWords (u :: us)).foldr (splitStep sep) [[]] := by
        simp only [List.foldr_cons, splitStep, hsep, ite_true]
      rw [hFcs] at hF
      simp only [List.append_nil] at hF
      rw [hF]
      simp only [List.filter_cons, hne, Bool.not_false, ite_true]
      exact congrArg (List.cons w) (ih hws)

theorem splitChars_joinWords {ws : List (List Char)} (h : ∀ w ∈ ws, WordOk w) :
    splitChars wordSep (joinWords ws) = ws :=
  splitChars_joinWords_gen (show wordSep ' ' = true from rfl) h

theorem isAlphanum_of_isDigit {c : Char} (hd : c.isDigit) : c.isAlphanum = true := by
  show (c.isAlpha || c.isDigit) = true
  rw [Bool.or_eq_true]
  exact Or.inr hd

theorem not_wordSep_of_isAlphanum {c : Char} (ha : c.isAlphanum = true) : ¬ wordSep c := by
  intro hsep
  simp only [wordSep] at hsep
  cases hα : c.isAlphanum with
  | false =>
    rw [hα] at ha
    exact Bool.false_ne_true ha
  | true =>
    rw [hα] at hsep
    exact Bool.false_ne_true hsep

theorem wordOk_numWord (n : Nat) : WordOk (numWord n) := by
  refine ⟨numWord_ne_nil n, ?_⟩
  intro c hc
  have hd : c.isDigit := (numWord_digitsValue n).2 c hc
  exact not_wordSep_of_isAlphanum (isAlphanum_of_isDigit hd)

/-- The printed line of a printable form parses back to the form. -/
theorem parseLine_printStmt {s : Stmt} (hs : StmtTextOk s) :
    parseLine (joinWords (printStmt s)) = some s := by
  show parseLineWords (splitChars wordSep (joinWords (printStmt s))) = some s
  rw [splitChars_joinWords hs.2]
  exact parse_printStmt hs.1


/-- A nonempty word whose characters are all alphanumeric is a word. -/
theorem wordOk_of_all_isAlphanum {w : List Char} (hne : w ≠ [])
    (h : ∀ c ∈ w, c.isAlphanum) : WordOk w :=
  ⟨hne, fun c hc => not_wordSep_of_isAlphanum (h c hc)⟩



theorem char_ne_of_toNat_ne {a b : Char} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun he => h (congrArg Char.toNat he)

/-- `stripText` in code mode is the identity on texts whose characters are no comment or literal
    starters: no `/` opens a comment without a following `/` or `*`, so excluding `/`, `"` and
    `'` outright (all separators of the word split, hence absent from printed words) suffices. -/
theorem stripText_zero_id {cs : List Char}
    (h : ∀ c ∈ cs, c ≠ '/' ∧ c ≠ '"' ∧ c ≠ '\'') :
    stripText 0 cs = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨h1, h2, h3⟩ := h c List.mem_cons_self
    have hcs : ∀ x ∈ cs, x ≠ '/' ∧ x ≠ '"' ∧ x ≠ '\'' :=
      fun x hx => h x (List.mem_cons_of_mem c hx)
    rw [stripText.eq_7 c cs (fun _ hc _ => h1 hc) (fun _ hc _ => h1 hc)
      (fun _ _ hc _ => h3 hc) (fun _ _ hc _ => h3 hc) h2, ih hcs]

theorem mem_joinWords {ws : List (List Char)} {c : Char} (hc : c ∈ joinWords ws) :
    c = ' ' ∨ ∃ w ∈ ws, c ∈ w := by
  induction ws with
  | nil => simp only [joinWords, List.not_mem_nil] at hc
  | cons w ws ih =>
    cases ws with
    | nil =>
      simp only [joinWords, List.isEmpty_nil, ite_true, List.append_nil, List.mem_cons,
        List.mem_singleton] at hc
      exact Or.inr ⟨w, List.mem_cons_self, hc⟩
    | cons u us =>
      have hj : joinWords (w :: u :: us) = w ++ ' ' :: joinWords (u :: us) := by
        simp only [joinWords, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      rw [hj] at hc
      simp only [List.mem_append] at hc
      rcases hc with hc | hc
      · exact Or.inr ⟨w, List.mem_cons_self, hc⟩
      · simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact Or.inl rfl
        · rcases ih hc with rfl | ⟨w', hw', hc'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨w', List.mem_cons_of_mem w hw', hc'⟩

theorem mem_joinLines {ls : List (List Char)} {c : Char} (hc : c ∈ joinLines ls) :
    c = '\n' ∨ ∃ l ∈ ls, c ∈ l := by
  induction ls with
  | nil => simp only [joinLines, List.not_mem_nil] at hc
  | cons l ls ih =>
    cases ls with
    | nil =>
      simp only [joinLines, List.isEmpty_nil, ite_true, List.append_nil, List.mem_cons,
        List.mem_singleton] at hc
      exact Or.inr ⟨l, List.mem_cons_self, hc⟩
    | cons u us =>
      have hj : joinLines (l :: u :: us) = l ++ '\n' :: joinLines (u :: us) := by
        simp only [joinLines, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      rw [hj] at hc
      simp only [List.mem_append] at hc
      rcases hc with hc | hc
      · exact Or.inr ⟨l, List.mem_cons_self, hc⟩
      · simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact Or.inl rfl
        · rcases ih hc with rfl | ⟨l', hl', hc'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨l', List.mem_cons_of_mem l hl', hc'⟩

theorem splitCharsAll_eq (sep : Char → Bool) (cs : List Char) :
    splitCharsAll sep cs = cs.foldr (splitStep sep) [[]] :=
  rfl

theorem splitCharsAll_joinLines {ls : List (List Char)} (h0 : ls ≠ [])
    (h : ∀ l ∈ ls, '\n' ∉ l) :
    splitCharsAll (· == '\n') (joinLines ls) = ls := by
  induction ls with
  | nil => exact absurd rfl h0
  | cons l ls ih =>
    have hl : '\n' ∉ l := h l List.mem_cons_self
    have hls : ∀ u ∈ ls, '\n' ∉ u := fun u hu => h u (List.mem_cons_of_mem l hu)
    have hsep : ∀ c ∈ l, ¬ (c == '\n') :=
      fun c hc hceq => hl ((beq_iff_eq.mp hceq) ▸ hc)
    cases ls with
    | nil =>
      have hj : joinLines [l] = l := by
        simp only [joinLines, List.isEmpty_nil, ite_true, List.append_nil]
      rw [hj, splitCharsAll_eq]
      have hF := foldr_splitStep_append_word (sep := (· == '\n')) (w := l)
        (cs := ([] : List Char)) hsep (a := ([] : List Char)) (acc := ([] : List (List Char)))
      simp only [List.append_nil, List.foldr_nil] at hF
      exact hF
    | cons u us =>
      have hj : joinLines (l :: u :: us) = l ++ '\n' :: joinLines (u :: us) := by
        simp only [joinLines, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      rw [hj, splitCharsAll_eq]
      have hF := foldr_splitStep_append_word (sep := (· == '\n')) (w := l)
        (cs := '\n' :: joinLines (u :: us)) hsep (a := ([] : List Char))
        (acc := ([] : List (List Char)))
      have hnl : ((fun c => c == '\n') '\n') = true := rfl
      have hFcs : ('\n' :: joinLines (u :: us)).foldr (splitStep (· == '\n')) [[]] =
          [] :: (joinLines (u :: us)).foldr (splitStep (· == '\n')) [[]] := by
        simp only [List.foldr_cons, splitStep, hnl, ite_true]
      rw [hFcs] at hF
      simp only [List.append_nil] at hF
      rw [hF, ← splitCharsAll_eq]
      exact congrArg (List.cons l) (ih (List.cons_ne_nil _ _) hls)

/-- The instruction a printed text elaborates to at the line of a printed form is that form's
    elaboration: the printed text strips to itself, splits to its printed lines, and the line
    there parses back to the form. -/
theorem elaborateText_printText_instr {ss : List Stmt} (hss : ∀ s ∈ ss, StmtTextOk s)
    {pc : Nat} {t : Stmt} (ht : StmtTextOk t)
    (hpc : (ss.map fun s => joinWords (printStmt s))[pc]? = some (joinWords (printStmt t))) :
    (elaborateText (printText ss)).instr pc =
      some (elaborateStmt (regNames (printText ss)) t) := by
  have hss0 : ss ≠ [] := by
    cases ss with
    | nil =>
      rw [List.map_nil, List.getElem?_nil] at hpc
      cases hpc
    | cons s ss => exact List.cons_ne_nil _ _
  have hlines_ne : ∀ l ∈ ss.map (fun s => joinWords (printStmt s)), '\n' ∉ l := by
    intro l hl hnl
    simp only [List.mem_map] at hl
    obtain ⟨s, hs, rfl⟩ := hl
    have hok := (hss s hs).2
    rcases mem_joinWords hnl with hsp | ⟨w, hw, hc'⟩
    · exact char_ne_of_toNat_ne (by decide) hsp
    · have hwok := hok w hw
      exact (hwok.2 _ hc') (show wordSep '\n' = true from rfl)
  have hchars : ∀ c ∈ joinLines (ss.map fun s => joinWords (printStmt s)),
      c ≠ '/' ∧ c ≠ '"' ∧ c ≠ '\'' := by
    intro c hc
    rcases mem_joinLines hc with rfl | ⟨l, hl, hc'⟩
    · exact ⟨char_ne_of_toNat_ne (by decide), char_ne_of_toNat_ne (by decide),
        char_ne_of_toNat_ne (by decide)⟩
    · simp only [List.mem_map] at hl
      obtain ⟨s, hs, rfl⟩ := hl
      have hok := (hss s hs).2
      rcases mem_joinWords hc' with rfl | ⟨w, hw, hc''⟩
      · exact ⟨char_ne_of_toNat_ne (by decide), char_ne_of_toNat_ne (by decide),
          char_ne_of_toNat_ne (by decide)⟩
      · have hwok := hok w hw
        refine ⟨?_, ?_, ?_⟩ <;> intro heq
        · exact (hwok.2 _ hc'') (heq ▸ (show wordSep '/' = true from rfl))
        · exact (hwok.2 _ hc'') (heq ▸ (show wordSep '"' = true from rfl))
        · exact (hwok.2 _ hc'') (heq ▸ (show wordSep '\'' = true from rfl))
  show (splitCharsAll (· == '\n') (stripText 0 (printText ss).toList))[pc]?.bind
      (decodeLine (regNames (printText ss))) = _
  rw [show (printText ss).toList =
      joinLines (ss.map fun s => joinWords (printStmt s)) from String.toList_ofList,
    stripText_zero_id hchars,
    splitCharsAll_joinLines (by
      cases ss with
      | nil => exact absurd rfl hss0
      | cons s ss => exact List.cons_ne_nil _ _) hlines_ne, hpc]
  simp only [Option.bind_some, decodeLine, parseLine_printStmt ht, Option.map_some]



/-- Decoding a printed line elaborates its form. -/
theorem decodeLine_printStmt {s : Stmt} (hs : StmtTextOk s) (names : List (List Char)) :
    decodeLine names (joinWords (printStmt s)) = some (elaborateStmt names s) := by
  simp only [decodeLine, parseLine_printStmt hs, Option.map_some]


end Gabbro.Core.Ref
