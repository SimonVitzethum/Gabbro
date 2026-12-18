module

public import Core.Trusted.Proofs.K3.Text
public import Core.Trusted.Proofs.K3.M1.PrintHeads
public import Core.Trusted.Proofs.Decl.PrintDeclText
public import Core.Trusted.Proofs.Decl.PrintTextTheorems
public import Core.Trusted.Decl.Elaborate
public import Core.Trusted.Runs.Forms

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The general printed-text transport for model M1: a text with a declaration header `ds`
  and a body `ss` elaborates with its header shifted by `ds.length`. Every fact is proved
  over the parameters `ds` and `ss`, so each program of M1 obtains its text, code, entry
  and site facts by instantiation, without evaluating the elaborator over its string.
-/

/-- The printed text of a declaration header and a body: the declaration lines first, then
    the body lines, joined by newlines. -/
def printTextOf (ds : List DeclLine) (ss : List Stmt) : String :=
  String.ofList (joinLines ((ds.map fun d => joinWords (printDeclWords d)) ++
    (ss.map fun s => joinWords (printStmt s))))

/-- With no header, the transport is the plain printed body text. -/
theorem printTextOf_nil (ss : List Stmt) : printTextOf [] ss = printText ss := rfl

/-- No character of a printed header/body text is a comment or literal starter. -/
theorem no_bad_chars_joinLines_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) :
    ∀ c ∈ joinLines ((ds.map fun d => joinWords (printDeclWords d)) ++
        (ss.map fun s => joinWords (printStmt s))),
      c ≠ '/' ∧ c ≠ '"' ∧ c ≠ '\'' := by
  intro c hc
  rcases mem_joinLines hc with rfl | ⟨l, hl, hc'⟩
  · exact ⟨char_ne_of_toNat_ne (by decide), char_ne_of_toNat_ne (by decide),
      char_ne_of_toNat_ne (by decide)⟩
  · rw [List.mem_append] at hl
    rcases hl with hl | hl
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

/-- No printed line of the header or body holds a newline. -/
theorem newline_not_mem_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) :
    ∀ l ∈ (ds.map fun d => joinWords (printDeclWords d)) ++
        (ss.map fun s => joinWords (printStmt s)), '\n' ∉ l := by
  intro l hl hnl
  rw [List.mem_append] at hl
  rcases hl with hl | hl
  · simp only [List.mem_map] at hl
    obtain ⟨d, _, rfl⟩ := hl
    rcases mem_joinWords hnl with hsp | ⟨w, hw, hc'⟩
    · exact char_ne_of_toNat_ne (by decide) hsp
    · exact ((wordOk_printDeclWords d hw).2 _ hc') (show wordSep '\n' = true from rfl)
  · simp only [List.mem_map] at hl
    obtain ⟨s, hs, rfl⟩ := hl
    have hok := (hss s hs).2
    rcases mem_joinWords hnl with hsp | ⟨w, hw, hc'⟩
    · exact char_ne_of_toNat_ne (by decide) hsp
    · exact (hok w hw).2 _ hc' (show wordSep '\n' = true from rfl)

/-- The raw lines of a nonempty printed header/body text are its printed lines. -/
theorem rawLines_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) :
    rawLines (printTextOf ds ss) = (ds.map fun d => joinWords (printDeclWords d)) ++
      (ss.map fun s => joinWords (printStmt s)) := by
  have hmapne : ((ds.map fun d => joinWords (printDeclWords d)) ++
      (ss.map fun s => joinWords (printStmt s))) ≠ [] := by
    cases ds with
    | nil =>
      cases ss with
      | nil => exact absurd rfl hne
      | cons s ss => exact List.cons_ne_nil _ _
    | cons d ds => exact List.cons_ne_nil _ _
  show splitCharsAll (· == '\n') (stripText 0 (printTextOf ds ss).toList) = _
  rw [show (printTextOf ds ss).toList =
      joinLines ((ds.map fun d => joinWords (printDeclWords d)) ++
        (ss.map fun s => joinWords (printStmt s))) from String.toList_ofList,
    stripText_zero_id (no_bad_chars_joinLines_printTextOf hss),
    splitCharsAll_joinLines hmapne (newline_not_mem_printTextOf hss)]

/-- A printed declaration line contains no given separator character. -/
theorem contains_printDeclWords_false (d : DeclLine) {c : Char} (hc : wordSep c = true)
    (hsp : c ≠ ' ') : (joinWords (printDeclWords d)).contains c = false := by
  cases hcont : (joinWords (printDeclWords d)).contains c with
  | false => rfl
  | true =>
    rcases mem_joinWords (List.contains_iff_mem.mp hcont) with h | ⟨w, hw, hcw⟩
    · exact absurd h hsp
    · exact absurd hc ((wordOk_printDeclWords d hw).2 c hcw)

/-- Every character of a printed declaration line is a word character or a separator. -/
theorem all_wordChar_printDeclWords (d : DeclLine) :
    (joinWords (printDeclWords d)).all (fun ch => isWordChar ch || isSepChar ch) = true := by
  rw [List.all_eq_true]
  intro c hc
  rcases mem_joinWords hc with rfl | ⟨w, hw, hc'⟩
  · rfl
  · have hword : isWordChar c = true := by
      cases h : isWordChar c with
      | true => rfl
      | false =>
        have hwsep : wordSep c = true := by
          show (!isWordChar c) = true
          simp only [h, Bool.not_false]
        exact absurd hwsep ((wordOk_printDeclWords d hw).2 c hc')
    simp only [hword, Bool.true_or]

/-- A printed declaration line parses to no instruction form: its head word is no keyword. -/
theorem parseLine_printDeclWords (d : DeclLine) :
    parseLine (joinWords (printDeclWords d)) = none := by
  have hall := all_wordChar_printDeclWords d
  have hsplit : splitChars wordSep (joinWords (printDeclWords d)) = printDeclWords d :=
    splitChars_joinWords (fun w hw => wordOk_printDeclWords d hw)
  simp only [parseLine, hall, ↓reduceIte]
  show parseLineWords (splitChars wordSep (joinWords (printDeclWords d))) = none
  rw [hsplit]
  simp only [printDeclWords, parseLineWords, beq_iff_eq, String.reduceToList,
    List.cons.injEq, Char.reduceEq, List.cons_ne_nil, Bool.or_eq_true, and_false, false_and,
    and_true, true_and, or_true, true_or, or_false, false_or, ite_false]

/-- A printed declaration line reads as a bad line, so it takes one address with no
    instruction. -/
theorem classifyLine_printDeclWords (d : DeclLine) :
    classifyLine (joinWords (printDeclWords d)) = .bad := by
  have h1 := contains_printDeclWords_false d (c := '{') rfl
    (char_ne_of_toNat_ne (by decide))
  have h2 := contains_printDeclWords_false d (c := '}') rfl
    (char_ne_of_toNat_ne (by decide))
  have h3 := contains_printDeclWords_false d (c := '=') rfl
    (char_ne_of_toNat_ne (by decide))
  have hall := all_wordChar_printDeclWords d
  have hsplit : splitChars wordSep (joinWords (printDeclWords d)) = printDeclWords d :=
    splitChars_joinWords (fun w hw => wordOk_printDeclWords d hw)
  have hparse := parseLine_printDeclWords d
  simp only [classifyLine, h1, h2, h3, hall, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, hparse]
  show (if (splitChars wordSep (joinWords (printDeclWords d))).isEmpty then LineForm.empty
    else LineForm.bad) = LineForm.bad
  rw [hsplit]
  simp only [printDeclWords, List.isEmpty_cons, Bool.false_eq_true, ite_false]

/-- The lines of a printed header/body text: one bad line a header declaration, one atom
    a body form. -/
theorem lineForms_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) :
    lineForms (printTextOf ds ss) =
      (ds.map fun _ => LineForm.bad) ++ (ss.map LineForm.atom) := by
  show (rawLines (printTextOf ds ss)).map classifyLine = _
  rw [rawLines_printTextOf hss hne, List.map_append, List.map_map, List.map_map]
  congr 1
  · exact List.map_congr_left (fun d _ => classifyLine_printDeclWords d)
  · exact List.map_congr_left (fun s hs => classifyLine_printStmt (hss s hs))

/-- A printed body line is no header line: it has no `=` and its head word is no keyword
    of the header, since every head word of a printed form differs from `declare`. -/
theorem headerLine_printStmt_line {s : Stmt} (hs : StmtTextOk s) :
    headerLine (joinWords (printStmt s)) = false := by
  have hno : (joinWords (printStmt s)).contains '=' = false :=
    contains_printStmt_false hs rfl (char_ne_of_toNat_ne (by decide))
  have hhead : isAssignHead (joinWords (printStmt s)) = false := by
    simp only [isAssignHead, hno, Bool.false_and]
  have hwords : wordsOf (joinWords (printStmt s)) = printStmt s := wordsOf_printStmt hs
  cases s <;> simp only [headerLine, hhead, ↓reduceIte, hwords] <;>
    simp only [printStmt, beq_const_declare, beq_arith_declare, beq_jump_declare, beq_branch_declare,
    beq_alloc_declare, beq_allocS_declare, beq_free_declare, beq_load_declare,
    beq_store_declare, beq_swap_declare, beq_fence_declare, beq_send_declare,
    beq_ask_declare, beq_take_declare, beq_grant_declare, beq_pick_declare,
    beq_quarantine_declare, beq_revoke_declare, beq_erase_declare, beq_persist_declare,
    beq_protect_declare, beq_spawn_declare, beq_join_declare, beq_stop_declare,
    beq_switchDomain_declare, beq_clock_declare, beq_crypto_declare, beq_wrap_declare,
    beq_lock_declare, beq_unlock_declare, beq_ctEq_declare, beq_mark_declare,
    beq_require_declare, beq_assert_declare, beq_msgPayload_declare,
    beq_msgPresent_declare, beq_share_declare, beq_hash_declare, beq_mac_declare,
    beq_flushTiming_declare, beq_preempt_declare, beq_allocP_declare, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-- A printed form has words, so its printed line is nonempty. -/
theorem printStmt_ne_nil (s : Stmt) : printStmt s ≠ [] := by
  cases s <;> simp only [printStmt] <;> exact List.cons_ne_nil _ _

/-- The printed line of a printable form is nonempty. -/
theorem printStmtLine_isEmpty_false {s : Stmt} (hs : StmtTextOk s) :
    (joinWords (printStmt s)).isEmpty = false := by
  obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil (printStmt_ne_nil s)
  have hwok : WordOk w := hs.2 w (by rw [hw]; exact List.mem_cons_self)
  obtain ⟨c, cs, rfl⟩ : ∃ c cs, w = c :: cs := by
    cases w with
    | nil => exact absurd rfl hwok.1
    | cons c cs => exact ⟨c, cs, rfl⟩
  apply isEmpty_false_of_mem_joinWords
  rw [hw]
  cases ws with
  | nil =>
    simp only [joinWords, List.isEmpty_nil, ite_true, List.append_nil]
    exact List.mem_cons_self
  | cons u us =>
    simp only [joinWords, List.isEmpty_cons, Bool.false_eq_true, ite_false]
    exact List.mem_append_left _ List.mem_cons_self

/-- Filtering the empty lines of printed body lines changes nothing. -/
theorem filter_isEmpty_map_printStmt {ss : List Stmt} (hss : ∀ s ∈ ss, StmtTextOk s) :
    (ss.map fun s => joinWords (printStmt s)).filter (fun w => !w.isEmpty) =
      ss.map fun s => joinWords (printStmt s) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have hs : StmtTextOk s := hss s List.mem_cons_self
    have hss' : ∀ x ∈ ss, StmtTextOk x :=
      fun x hx => hss x (List.mem_cons_of_mem s hx)
    simp only [List.map_cons, List.filter_cons, printStmtLine_isEmpty_false hs,
      Bool.not_false, ite_true, ih hss']

end Gabbro.Core.Goal.M1
