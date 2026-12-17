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

/-- The header lines of a printed header/body text are its declaration lines. -/
theorem takeWhile_printTextOf_lines {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) :
    ((ds.map fun d => joinWords (printDeclWords d)) ++
      (ss.map fun s => joinWords (printStmt s))).takeWhile headerLine =
      ds.map fun d => joinWords (printDeclWords d) := by
  induction ds with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    cases ss with
    | nil => rfl
    | cons s ss =>
      simp only [List.map_cons, List.takeWhile_cons,
        headerLine_printStmt_line (hss s List.mem_cons_self), Bool.false_eq_true,
        ↓reduceIte]
  | cons d ds ih =>
    simp only [List.map_cons, List.cons_append, List.takeWhile_cons,
      headerLine_joinWords_printDeclWords, if_true, ih, List.map_cons]

/-- The program lines of a printed header/body text are its body lines. -/
theorem dropWhile_printTextOf_lines {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) :
    ((ds.map fun d => joinWords (printDeclWords d)) ++
      (ss.map fun s => joinWords (printStmt s))).dropWhile headerLine =
      ss.map fun s => joinWords (printStmt s) := by
  induction ds with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    cases ss with
    | nil => rfl
    | cons s ss =>
      simp only [List.map_cons, List.dropWhile_cons,
        headerLine_printStmt_line (hss s List.mem_cons_self), Bool.false_eq_true,
        ↓reduceIte]
  | cons d ds ih =>
    simp only [List.map_cons, List.cons_append, List.dropWhile_cons,
      headerLine_joinWords_printDeclWords, if_true, ih]

/-- The split lines of a printed header/body text are its printed lines. -/
theorem splitLines_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) :
    splitChars (· == '\n') (stripText 0 (printTextOf ds ss).toList) =
      (ds.map fun d => joinWords (printDeclWords d)) ++
        (ss.map fun s => joinWords (printStmt s)) := by
  have hfilter : splitChars (· == '\n') (stripText 0 (printTextOf ds ss).toList) =
      (rawLines (printTextOf ds ss)).filter (fun w => !w.isEmpty) := rfl
  rw [hfilter, rawLines_printTextOf hss hne, List.filter_append,
    filter_isEmpty_map_printDeclWords, filter_isEmpty_map_printStmt hss]

/-- The header lines of a printed header/body text are its declaration lines. -/
theorem headerOf_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) :
    headerOf (printTextOf ds ss) = ds.map fun d => joinWords (printDeclWords d) := by
  simp only [headerOf, splitLines_printTextOf hss hne, takeWhile_printTextOf_lines hss]

/-- The declarations a printed header/body text reads are its header declarations. -/
theorem declsOf_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    declsOf (printTextOf ds ss) = ds.map some := by
  simp only [declsOf, headerOf_printTextOf hss hne]
  exact filterMap_printDeclWords hds

/-- The declaration lines a printed header/body text reads are its header. -/
theorem declLines_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    declLines (printTextOf ds ss) = ds := by
  simp only [declLines, declsOf_printTextOf hds hss hne]
  exact filterMap_some_map ds

/-- The header length of a printed header/body text is its header length. -/
theorem headerLen_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) :
    headerLen (printTextOf ds ss) = ds.length := by
  simp only [headerLen, rawLines_printTextOf hss hne, takeWhile_printTextOf_lines hss,
    List.length_map]

/-- The program lines of a printed header/body text are its body lines. -/
theorem progLinesOf_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) :
    progLinesOf (printTextOf ds ss) = ss.map fun s => joinWords (printStmt s) := by
  have hprog : progLinesOf (printTextOf ds ss) =
      (rawLines (printTextOf ds ss)).dropWhile headerLine := rfl
  rw [hprog, rawLines_printTextOf hss hne, dropWhile_printTextOf_lines hss]

/-- The entries a printed header/body text declares are its header entries. -/
theorem entriesOfText_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) :
    entriesOfText (printTextOf ds ss) =
      ds.filterMap fun d => match d with | .entry c l => some (c, l) | _ => none := by
  simp only [entriesOfText, declLines_printTextOf hds hss hne]
  congr 1

/-- Every line fragment of a printed header/body text takes one address. -/
theorem lineFormSizes_printTextOf_ones {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) :
    ∀ n ∈ (lineForms (printTextOf ds ss)).map
        (LineForm.size (namedRegs (printTextOf ds ss))
          (tempBase (printTextOf ds ss))), n = 1 := by
  intro n hn
  rw [List.mem_map] at hn
  obtain ⟨f, hf, rfl⟩ := hn
  rw [lineForms_printTextOf hss hne, List.mem_append] at hf
  rcases hf with hf | hf
  · simp only [List.mem_map] at hf
    obtain ⟨d, _, rfl⟩ := hf
    rfl
  · simp only [List.mem_map] at hf
    obtain ⟨s, _, rfl⟩ := hf
    rfl

/-- The address of a line of a printed header/body text is the line itself: the placement
    of the body is shifted by the header length, and jump targets, which name absolute
    text lines, stay where they name. -/
theorem addrOfText_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) (l : Nat) :
    addrOfText (printTextOf ds ss) l = l :=
  addrIn_ones (lineFormSizes_printTextOf_ones hss hne) l

/-- The placed program of a printed header/body text: no instruction at a header address,
    the elaborated body form at the address of its line. -/
theorem placed_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) :
    placed (printTextOf ds ss) = (List.range (ds.length + ss.length)).map (fun j =>
      if j < ds.length then ((none, none) : Option Instr × Option Nat)
      else (some (elaborateStmt (namedRegs (printTextOf ds ss))
          (ss[j - ds.length]?.getD .stop)), some j)) := by
  have hfs := lineForms_printTextOf hss hne
  have haddr : ∀ n, addrIn ((lineForms (printTextOf ds ss)).map
      (LineForm.size (namedRegs (printTextOf ds ss))
        (tempBase (printTextOf ds ss)))) n = n :=
    addrIn_ones (lineFormSizes_printTextOf_ones hss hne)
  rw [hfs] at haddr
  simp only [placed]
  rw [hfs, List.length_append, List.length_map, List.length_map]
  apply flatMap_eq_map_of_singleton
  intro j hj
  have hjlt : j < ds.length + ss.length := List.mem_range.mp hj
  by_cases hjltD : j < ds.length
  · have hfsj : ((ds.map fun _ => LineForm.bad) ++ (ss.map LineForm.atom))[j]? =
        some .bad := by
      rw [List.getElem?_append_left (by simp only [List.length_map]; exact hjltD),
        List.getElem?_map, List.getElem?_eq_getElem hjltD]; rfl
    simp only [hfsj, Option.map_some, Option.getD_some, lineFragment, hjltD,
      ↓reduceIte]
  · have hlt2 : j - ds.length < ss.length := by omega
    have hfsj : ((ds.map fun _ => LineForm.bad) ++ (ss.map LineForm.atom))[j]? =
        some (.atom (ss[j - ds.length]?.getD .stop)) := by
      rw [List.getElem?_append_right (by simp only [List.length_map]; omega),
        List.getElem?_map]
      simp only [List.length_map, List.getElem?_eq_getElem hlt2, Option.map_some,
        Option.getD_some]
    simp only [hfsj, Option.map_some, Option.getD_some, lineFragment,
      Stmt.relocate_id haddr, hjltD, ↓reduceIte]

/-- The instruction a printed header/body text elaborates to at the address of a body
    line is that body form's elaboration. -/
theorem elaborateText_printTextOf_instr {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) {i : Nat} {s : Stmt}
    (hs : ss[i]? = some s) :
    (elaborateText (printTextOf ds ss)).instr (ds.length + i) =
      some (elaborateStmt (namedRegs (printTextOf ds ss)) s) := by
  have hi : i < ss.length := (List.getElem?_eq_some_iff.mp hs).1
  have hpc : ds.length + i < ds.length + ss.length := by omega
  have hnot : ¬ (ds.length + i < ds.length) := by omega
  simp only [elaborateText, placed_printTextOf hss hne, List.getElem?_map,
    List.getElem?_range hpc, Option.map_some, Option.bind_some, hnot, ↓reduceIte,
    Nat.add_sub_cancel_left, hs, Option.getD_some]

/-- A header address of a printed header/body text holds no instruction. -/
theorem elaborateText_printTextOf_instr_header {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) {j : Nat}
    (hj : j < ds.length) :
    (elaborateText (printTextOf ds ss)).instr j = none := by
  have hpc : j < ds.length + ss.length := by omega
  simp only [elaborateText, placed_printTextOf hss hne, List.getElem?_map,
    List.getElem?_range hpc, Option.map_some, Option.bind_some, hj, ↓reduceIte]

/-- The entry a printed header/body text elaborates a context to: its declared entry
    line, else the first body line, which is at the header length. -/
theorem entry_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) (c : Ctx) :
    (elaborateText (printTextOf ds ss)).entry c =
      (((ds.filterMap fun d => match d with | .entry c l => some (c, l) | _ => none).find?
        (fun e => e.1 == c)).map Prod.snd).getD ds.length := by
  simp only [elaborateText, entriesOfText_printTextOf hds hss hne,
    headerLen_printTextOf hss hne, addrOfText_printTextOf hss hne]

/-- The default entry of a printed header/body text, for a context with no declared
    entry, is the first body address. -/
theorem entry_printTextOf_default {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) (c : Ctx)
    (hc : (ds.filterMap fun d => match d with | .entry c l => some (c, l) | _ => none).find?
      (fun e => e.1 == c) = none) :
    (elaborateText (printTextOf ds ss)).entry c = ds.length := by
  simp only [entry_printTextOf hds hss hne, hc, Option.map_none, Option.getD_none]

/-- The line of a body address of a printed header/body text is the address itself. -/
theorem lineOfAddr_printTextOf_body {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) {i : Nat}
    (hi : i < ss.length) :
    lineOfAddr (printTextOf ds ss) (ds.length + i) = some (ds.length + i) := by
  have hpc : ds.length + i < ds.length + ss.length := by omega
  have hnot : ¬ (ds.length + i < ds.length) := by omega
  simp only [lineOfAddr, placed_printTextOf hss hne, List.getElem?_map,
    List.getElem?_range hpc, Option.map_some, Option.bind_some, hnot, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-- A header address of a printed header/body text is the line of no instruction. -/
theorem lineOfAddr_printTextOf_header {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) {j : Nat}
    (hj : j < ds.length) :
    lineOfAddr (printTextOf ds ss) j = none := by
  have hpc : j < ds.length + ss.length := by omega
  simp only [lineOfAddr, placed_printTextOf hss hne, List.getElem?_map,
    List.getElem?_range hpc, Option.map_some, Option.bind_some, hj, ↓reduceIte]

/-- The sites of a printed header/body text are the sites of its body lines. -/
theorem sitesOf_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) :
    sitesOf (printTextOf ds ss) =
      (ss.map fun s => joinWords (printStmt s)).flatMap lineSites := by
  simp only [sitesOf, progLinesOf_printTextOf hss hne]

end Gabbro.Core.Goal.M1

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-!
  The program text `p0` of the model `M0` (and of `M1`): a sending loop behind the three
  header lines selecting catalogue rows `7`, `3` and `18`, proved from the transport above.
-/

/-- The header of `p0`: rows `7` (`reliableCompute`), `3` (`reliable`, no fault envelope
    is declared) and `18` (`imageIntact`) are selected in the text. -/
def p0D : List DeclLine := [.row 7, .row 3, .row 18]

/-- The program text of the model `M0`: the printed sending loop with its selecting header. -/
def p0 : String := M1.printTextOf p0D p0Stmts

theorem p0_ne : p0D.length + p0Stmts.length ≠ 0 := by
  simp only [p0D, p0Stmts, p0Send, List.length_cons, List.length_nil]; omega

theorem p0_declPrintable : ∀ d ∈ p0D, DeclPrintable d := by
  intro d hd
  simp only [p0D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> exact True.intro

/-- The raw lines of `p0`. -/
theorem p0_rawLines : rawLines p0 =
    (p0D.map fun d => joinWords (printDeclWords d)) ++ [p0SendLine, p0JumpLine] :=
  M1.rawLines_printTextOf p0Stmts_textOk p0_ne

/-- The line forms of `p0`: three bad header lines, then the two body atoms. -/
theorem p0_lineForms : lineForms p0 =
    [.bad, .bad, .bad, .atom p0Send, .atom (.jump 3)] :=
  M1.lineForms_printTextOf p0Stmts_textOk p0_ne

/-- The header of `p0` has length `3`. -/
theorem p0_headerLen : headerLen p0 = 3 :=
  M1.headerLen_printTextOf p0Stmts_textOk p0_ne

/-- The split lines of `p0` (empty pieces dropped) are its printed lines. -/
theorem p0_splitLines : splitChars (· == '\n') (stripText 0 p0.toList) =
    (p0D.map fun d => joinWords (printDeclWords d)) ++ [p0SendLine, p0JumpLine] :=
  M1.splitLines_printTextOf p0Stmts_textOk p0_ne

/-- The header lines of `p0` are its three declaration lines. -/
theorem p0_headerOf : headerOf p0 = p0D.map fun d => joinWords (printDeclWords d) :=
  M1.headerOf_printTextOf p0Stmts_textOk p0_ne

/-- `p0` declares its three selected rows. -/
theorem p0_declsOf : declsOf p0 = [some (DeclLine.row 7), some (DeclLine.row 3),
    some (DeclLine.row 18)] :=
  M1.declsOf_printTextOf p0_declPrintable p0Stmts_textOk p0_ne

/-- The declaration lines of `p0` are its header. -/
theorem p0_declLines : declLines p0 = p0D :=
  M1.declLines_printTextOf p0_declPrintable p0Stmts_textOk p0_ne

/-- The program lines of `p0` are its two printed body lines. -/
theorem p0_progLinesOf : progLinesOf p0 = [p0SendLine, p0JumpLine] :=
  M1.progLinesOf_printTextOf p0Stmts_textOk p0_ne

/-- The text facts of `p0`: its raw lines, its line forms, its header length, its
    declarations and its program lines. -/
theorem p0_text : rawLines p0 =
      (p0D.map fun d => joinWords (printDeclWords d)) ++ [p0SendLine, p0JumpLine] ∧
    lineForms p0 =
      [.bad, .bad, .bad, .atom p0Send, .atom (.jump 3)] ∧ headerLen p0 = 3 ∧
    declsOf p0 = [some (DeclLine.row 7), some (DeclLine.row 3), some (DeclLine.row 18)] ∧
    declLines p0 = p0D ∧
    progLinesOf p0 = [p0SendLine, p0JumpLine] ∧
    headerLine p0SendLine = false ∧ headerLine p0JumpLine = false :=
  ⟨p0_rawLines, p0_lineForms, p0_headerLen, p0_declsOf, p0_declLines, p0_progLinesOf,
    headerLine_p0SendLine, headerLine_p0JumpLine⟩

/-- The declarations `p0` makes: every field stands at its empty default, since its header
    selects rows only. -/
theorem p0_decl : (∀ c, (Decl.ofText p0).outside c = false) ∧
    (∀ c, (Decl.ofText p0).clearance c = 0) ∧ (∀ d, (Decl.ofText p0).level d = 0) ∧
    (∀ q, (Decl.ofText p0).qlabel q = 0) ∧ (Decl.ofText p0).deterministic = false ∧
    (Decl.ofText p0).faults = none ∧ (∀ q, (Decl.ofText p0).random q = []) ∧
    (Decl.ofText p0).ends = [] ∧ (∀ c, (Decl.ofText p0).terminates c = false) ∧
    (∀ c, (Decl.ofText p0).expected c = none) ∧ (∀ q, (Decl.ofText p0).privacy q = none) ∧
    (∀ q, (Decl.ofText p0).guess q = none) ∧ (∀ ch, (Decl.ofText p0).protocol ch = none) ∧
    (∀ ch, (Decl.ofText p0).session ch = none) ∧ (∀ c, (Decl.ofText p0).reach c = none) ∧
    (∀ d, (Decl.ofText p0).share d = none) ∧
    (∀ d, (Decl.ofText p0).budget d = none) ∧ (∀ d, (Decl.ofText p0).memLimit d = none) ∧
    (∀ l, (Decl.ofText p0).holdLimit l = none) ∧ (Decl.ofText p0).constDuration = none ∧
    (∀ w, (Decl.ofText p0).recover w = true) ∧
    (∀ c ch, (Decl.ofText p0).release c ch = false) ∧
    (∀ d e, (Decl.ofText p0).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p0).device c = false) ∧ durableOfText p0 = none ∧
    (∀ c, domainsOfText p0 c = 0) ∧ (∀ q, labelOfText p0 q = 0) := by
  have hdl : declLines p0 = p0D := p0_declLines
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, p0D, domainsOfText, labelOfText, durableOfText, List.foldl_cons,
      List.foldl_nil, List.any_cons, List.any_nil, List.all_cons, List.all_nil, List.filterMap_cons,
      List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true, ite_false,
      Bool.and_false] <;>
    first
      | exact True.intro
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- The catalogue selections of `p0`: rows `7`, `3` and `18`, the first host contract, no
    durable region, no devices, the default device base and no entries. -/
theorem p0_selections : rowsOfText p0 = [7, 3, 18] ∧ osOfText p0 = 0 ∧
    durableOfText p0 = none ∧
    devicesOfText p0 = [] ∧ deviceBaseOfText p0 = 2 ^ 40 ∧ entriesOfText p0 = [] := by
  have hdl : declLines p0 = p0D := p0_declLines
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rowsOfText, osOfText, durableOfText, devicesOfText, deviceBaseOfText,
      entriesOfText, hdl, p0D, List.foldl_cons, List.foldl_nil, List.filterMap_cons,
      List.filterMap_nil]

end Gabbro.Core.Goal
