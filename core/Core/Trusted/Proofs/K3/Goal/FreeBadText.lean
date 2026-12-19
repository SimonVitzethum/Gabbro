module

public import Core.Trusted.Proofs.K3.TextCode
public import Core.Trusted.Proofs.K3.Model
public import Core.Trusted.Proofs.K3.HardwareChoice

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-!
  The refused witness text of the free-start `NonVacuous` conjunct: `p0bad` is the sending
  loop of `p0` without its writing line — the same selecting header (`p0D`, rows `7`, `3`,
  `18`), the send of register `0` at the entry address `3` and the jump back to it. It reads
  entry register `0` before writing it: from the empty start that register is `0` at label
  `0` and every canonical guarantee holds, from a free start it carries the top label into
  the send. `M0` does not accept it (it accepts `p0` alone); its text, code, selection and
  declaration facts below are those of `p0` with the write line removed, all derived from
  the general printed-text theorems exactly as for `p0`.
-/

/-- The forms of the refused witness: the send first, then the jump back to it. -/
def p0badStmts : List Stmt := [p0Send, .jump 3]

/-- The refused witness text: `p0`'s header over the send-first loop. -/
def p0bad : String := M1.printTextOf p0D p0badStmts

theorem p0badStmts_textOk : ∀ s ∈ p0badStmts, StmtTextOk s := by
  intro s hs
  simp only [p0badStmts, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_jump3

theorem p0bad_ne : p0D.length + p0badStmts.length ≠ 0 := by
  simp only [p0D, p0badStmts, p0Send, List.length_cons, List.length_nil]; omega

/-- The raw lines of the witness. -/
theorem p0bad_rawLines : rawLines p0bad =
    (p0D.map fun d => joinWords (printDeclWords d)) ++ [p0SendLine, p0JumpLine] :=
  M1.rawLines_printTextOf p0badStmts_textOk p0bad_ne

/-- The line forms of the witness: three bad header lines, then send and jump. -/
theorem p0bad_lineForms : lineForms p0bad =
    [.bad, .bad, .bad, .atom p0Send, .atom (.jump 3)] :=
  M1.lineForms_printTextOf p0badStmts_textOk p0bad_ne

/-- The header of the witness has length `3`, as `p0`'s. -/
theorem p0bad_headerLen : headerLen p0bad = 3 :=
  M1.headerLen_printTextOf p0badStmts_textOk p0bad_ne

/-- The split lines of the witness are its printed lines. -/
theorem p0bad_splitLines : splitChars (· == '\n') (stripText 0 p0bad.toList) =
    (p0D.map fun d => joinWords (printDeclWords d)) ++ [p0SendLine, p0JumpLine] :=
  M1.splitLines_printTextOf p0badStmts_textOk p0bad_ne

/-- The header lines of the witness are its three declaration lines. -/
theorem p0bad_headerOf : headerOf p0bad = p0D.map fun d => joinWords (printDeclWords d) :=
  M1.headerOf_printTextOf p0badStmts_textOk p0bad_ne

/-- The witness declares its three selected rows. -/
theorem p0bad_declsOf : declsOf p0bad = [some (DeclLine.row 7), some (DeclLine.row 3),
    some (DeclLine.row 18)] :=
  M1.declsOf_printTextOf p0_declPrintable p0badStmts_textOk p0bad_ne

/-- The declaration lines of the witness are its header. -/
theorem p0bad_declLines : declLines p0bad = p0D :=
  M1.declLines_printTextOf p0_declPrintable p0badStmts_textOk p0bad_ne

/-- The program lines of the witness are its two printed body lines. -/
theorem p0bad_progLinesOf : progLinesOf p0bad = [p0SendLine, p0JumpLine] :=
  M1.progLinesOf_printTextOf p0badStmts_textOk p0bad_ne

/-- The declarations the witness makes: every field at its empty default, as `p0`'s, since
    its header selects rows only. -/
theorem p0bad_decl : (∀ c, (Decl.ofText p0bad).outside c = false) ∧
    (∀ c, (Decl.ofText p0bad).clearance c = 0) ∧ (∀ d, (Decl.ofText p0bad).level d = 0) ∧
    (∀ q, (Decl.ofText p0bad).qlabel q = 0) ∧ (Decl.ofText p0bad).deterministic = false ∧
    (Decl.ofText p0bad).faults = none ∧ (∀ q, (Decl.ofText p0bad).random q = []) ∧
    (Decl.ofText p0bad).ends = [] ∧ (∀ c, (Decl.ofText p0bad).terminates c = false) ∧
    (∀ c, (Decl.ofText p0bad).expected c = none) ∧ (∀ q, (Decl.ofText p0bad).privacy q = none) ∧
    (∀ q, (Decl.ofText p0bad).guess q = none) ∧ (∀ ch, (Decl.ofText p0bad).protocol ch = none) ∧
    (∀ ch, (Decl.ofText p0bad).session ch = none) ∧ (∀ c, (Decl.ofText p0bad).reach c = none) ∧
    (∀ d, (Decl.ofText p0bad).share d = none) ∧
    (∀ d, (Decl.ofText p0bad).budget d = none) ∧ (∀ d, (Decl.ofText p0bad).memLimit d = none) ∧
    (∀ l, (Decl.ofText p0bad).holdLimit l = none) ∧ (Decl.ofText p0bad).constDuration = none ∧
    (∀ w, (Decl.ofText p0bad).recover w = true) ∧
    (∀ c ch, (Decl.ofText p0bad).release c ch = false) ∧
    (∀ d e, (Decl.ofText p0bad).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p0bad).device c = false) ∧ durableOfText p0bad = none ∧
    (∀ c, domainsOfText p0bad c = 0) ∧ (∀ q, labelOfText p0bad q = 0) := by
  have hdl : declLines p0bad = p0D := p0bad_declLines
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

/-- The catalogue selections of the witness: rows `7`, `3` and `18`, the first host contract,
    no durable region, no devices, the default device base and no entries — as `p0`'s. -/
theorem p0bad_selections : rowsOfText p0bad = [7, 3, 18] ∧ osOfText p0bad = 0 ∧
    durableOfText p0bad = none ∧
    devicesOfText p0bad = [] ∧ deviceBaseOfText p0bad = 2 ^ 40 ∧ entriesOfText p0bad = [] := by
  have hdl : declLines p0bad = p0D := p0bad_declLines
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rowsOfText, osOfText, durableOfText, devicesOfText, deviceBaseOfText,
      entriesOfText, hdl, p0D, List.foldl_cons, List.foldl_nil, List.filterMap_cons,
      List.filterMap_nil]

/-- The witness declares no entry; its contexts start at its first body line. -/
theorem p0bad_entries : entriesOfText p0bad = [] := p0bad_selections.2.2.2.2.2

/-- The rows the witness selects are `p0`'s. -/
theorem p0bad_rowsOf : M0.rowsOf p0bad = [7, 3, 18] := by
  simp only [CodeModel.rowsOf, p0bad_selections.1]

/-- A hardware choice satisfying `p0`'s rows satisfies the witness's: same selected rows,
    same host contract. -/
theorem p0bad_rowsHold_of {h : Hw} (hr : M0.rowsHold p0 h) : M0.rowsHold p0bad h := by
  have hr1 : M0.rowsOf p0bad = M0.rowsOf p0 := by rw [p0bad_rowsOf, p0_rowsOf]
  have hr2 : osOfText p0bad = osOfText p0 := by
    rw [p0bad_selections.2.1, p0_selections.2.1]
  obtain ⟨hrows, hplat, hblind⟩ := hr
  refine ⟨fun i hi => hrows i (hr1 ▸ hi), hplat, ?_⟩
  rw [hr2]
  exact hblind

/-- Some hardware choice satisfies the witness's selected rows. -/
theorem p0bad_rowsHold_witness : ∃ h, M0.rowsHold p0bad h := by
  obtain ⟨h, hh⟩ := p0_rowsHold_witness
  exact ⟨h, p0bad_rowsHold_of hh⟩

/-- The size of every line fragment of the witness is one. -/
theorem p0bad_sizes : (lineForms p0bad).map (LineForm.size (namedRegs p0bad) (tempBase p0bad)) =
    [1, 1, 1, 1, 1] := by
  simp only [p0bad_lineForms, List.map_cons, List.map_nil, LineForm.size]

/-- The address of every line of the witness is the line itself. -/
theorem p0bad_addrOfText : ∀ l, addrOfText p0bad l = l := by
  intro l
  have hones : ∀ n ∈ (lineForms p0bad).map (LineForm.size (namedRegs p0bad) (tempBase p0bad)),
      n = 1 := by
    rw [p0bad_sizes]
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  exact addrIn_ones hones l

/-- The placed program of the witness: no fragment at a header address, the send at `3`, the
    jump at `4`. -/
theorem p0bad_placed : placed p0bad =
    [(none, none), (none, none), (none, none), (some (.send 0 0 0 0 false none), some 3),
      (some (.jump 3), some 4)] := by
  have hones : ∀ n ∈ ([1, 1, 1, 1, 1] : List Nat), n = 1 := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  have haddr : ∀ n, addrIn [1, 1, 1, 1, 1] n = n := addrIn_ones hones
  simp only [placed, p0bad_lineForms, p0bad_sizes, List.length_cons, List.length_nil]
  rw [show List.range (5 : Nat) = [0, 1, 2, 3, 4] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem?_cons_zero,
    List.getElem?_cons_succ]
  simp only [Option.map_some, Option.getD_some, lineFragment, Stmt.relocate_id haddr,
    elaborateStmt_p0Send]
  rfl

/-- The code of `M0` at the witness is its elaboration (no devices are declared). -/
theorem m0_code_p0bad_eq_elaborate : M0.code p0bad = elaborateText p0bad := by
  have hdev : devicesOfText p0bad = [] := p0bad_selections.2.2.2.1
  simp only [CodeModel.code, m0_elaborate_pin, hdev, Gabbro.Core.LibAB.withDevices]

/-- The instruction of `M0.code p0bad` at each address: none at a header address, the send
    at `3`, the jump at `4`. -/
theorem p0bad_code_instr : ∀ pc, (M0.code p0bad).instr pc =
    if pc = 3 then some (.send 0 0 0 0 false none)
    else if pc = 4 then some (.jump 3) else none := by
  intro pc
  rw [m0_code_p0bad_eq_elaborate]
  by_cases h3 : pc = 3
  · subst h3
    simp only [elaborateText, p0bad_placed, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.bind_some]
  · by_cases h4 : pc = 4
    · subst h4
      simp only [elaborateText, p0bad_placed, h3, ↓reduceIte, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.bind_some]
    · have hnone : ([(none, none), (none, none), (none, none),
              (some (.send 0 0 0 0 false none), some 3),
              (some (.jump 3), some 4)] : List (Option Instr × Option Nat))[pc]? = none ∨
            ([(none, none), (none, none), (none, none),
              (some (.send 0 0 0 0 false none), some 3),
              (some (.jump 3), some 4)] : List (Option Instr × Option Nat))[pc]? =
              some (none, none) := by
        by_cases hlt : pc < 5
        · by_cases hlt3 : pc < 3
          · rcases (show pc = 0 ∨ pc = 1 ∨ pc = 2 by omega) with rfl | rfl | rfl <;>
              exact Or.inr rfl
          · rcases (show pc = 3 ∨ pc = 4 by omega) with rfl | rfl
            · exact absurd rfl h3
            · exact absurd rfl h4
        · apply Or.inl
          apply List.getElem?_eq_none_iff.mpr
          simp only [List.length_cons, List.length_nil]
          omega
      rcases hnone with hnone | hnone <;>
        simp only [elaborateText, p0bad_placed, h3, h4, ↓reduceIte, hnone, Option.bind_some,
          Option.bind_none]

/-- Every instruction of `M0.code p0bad` is the sending or the jump form. -/
theorem p0bad_code_instr_cases : ∀ pc i, (M0.code p0bad).instr pc = some i →
    (pc = 3 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 4 ∧ i = .jump 3) := by
  intro pc i hi
  rw [p0bad_code_instr] at hi
  by_cases h3 : pc = 3
  · subst h3
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h4 : pc = 4
    · subst h4
      simp only [h3, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr ⟨rfl, hi.symm⟩
    · simp only [h3, h4, ↓reduceIte] at hi
      cases hi

/-- Every context starts the witness at address `3`, its sending line. -/
theorem p0bad_code_entry : ∀ c, (M0.code p0bad).entry c = 3 := by
  intro c
  rw [m0_code_p0bad_eq_elaborate]
  simp only [elaborateText, p0bad_entries, List.find?_nil, Option.map_none, Option.getD_none,
    p0bad_headerLen, p0bad_addrOfText]

/-- The witness text strips. -/
theorem p0bad_stripSome : (stripText? 0 p0bad.toList).isSome = true := by
  apply stripText?_zero_isSome
  have hchars := M1.no_bad_chars_joinLines_printTextOf (ds := p0D) p0badStmts_textOk
  have hlist : p0bad.toList = joinLines ((p0D.map fun d => joinWords (printDeclWords d)) ++
      (p0badStmts.map fun s => joinWords (printStmt s))) :=
    String.toList_ofList
  rw [hlist]
  exact hchars

/-- The declarations of the witness are well formed: every quantified clause meets only its
    three row declarations, and no line after the header looks like a declaration. -/
theorem p0bad_declsWellFormed : DeclsWellFormed p0bad := by
  have hfinal : ∀ line ∈ (splitChars (· == '\n') (stripText 0 p0bad.toList)).dropWhile headerLine,
      declareLine line = false ∨ isAssignHead line = true := by
    intro line hl
    rw [p0bad_splitLines] at hl
    have hdrop : ((p0D.map fun d => joinWords (printDeclWords d)) ++
        [p0SendLine, p0JumpLine]).dropWhile headerLine =
        [p0SendLine, p0JumpLine] := by
      simp only [p0D, List.map_cons, List.map_nil, List.cons_append, List.dropWhile_cons,
        headerLine_joinWords_printDeclWords, if_true, headerLine_p0SendLine,
        headerLine_p0JumpLine, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rw [hdrop] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    have hsend : declareLine p0SendLine = false := by
      simp only [declareLine, wordsOf_printStmt stmtTextOk_p0Send, p0Send, printStmt]; rfl
    have hjump : declareLine p0JumpLine = false := by
      simp only [declareLine, wordsOf_printStmt stmtTextOk_jump3, printStmt]; rfl
    rcases hl with rfl | rfl
    · exact Or.inl hsend
    · exact Or.inl hjump
  unfold DeclsWellFormed
  rw [p0bad_declsOf, p0bad_declLines]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfinal⟩ <;>
    ((repeat intro) <;>
      simp_all only [p0D, List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
        reduceCtorEq, DeclLine.row.injEq, exists_false, false_and, and_false, not_false_eq_true,
        List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some, List.append_nil,
        List.nodup_cons, List.nodup_nil, and_true] <;>
      (try rcases ‹_ ∨ _ ∨ _› with rfl | rfl | rfl) <;>
      (try rcases ‹_ ∨ _› with rfl | rfl) <;>
      (try omega) <;> (try contradiction) <;> (try rfl))

/-- Every line of the witness past its header reads completely. -/
theorem p0bad_lineReads : ∀ i f, (lineForms p0bad)[i]? = some f → i < headerLen p0bad ∨
    lineReads p0bad (lineForms p0bad)
      ((lineForms p0bad).map (LineForm.size (namedRegs p0bad) (tempBase p0bad))) i f = true := by
  intro i f hi
  rw [p0bad_lineForms] at hi
  by_cases hlt : i < 3
  · exact Or.inl (by rw [p0bad_headerLen]; exact hlt)
  · by_cases h3 : i = 3
    · subst h3
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact Or.inr rfl
    · by_cases h4 : i = 4
      · subst h4
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        refine Or.inr (lineReads_jump_of ?_)
        have h3addr : addrIn [1, 1, 1, 1, 1] 3 = 3 := rfl
        simp only [p0bad_sizes, h3addr, p0bad_placed, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.bind_some, Option.isSome_some]
      · have hnone : ([LineForm.bad, LineForm.bad, LineForm.bad, LineForm.atom p0Send,
              LineForm.atom (.jump 3)] : List LineForm)[i]? = none :=
          List.getElem?_eq_none_iff.mpr (by
            simp only [List.length_cons, List.length_nil]; omega)
        rw [hnone] at hi
        cases hi

/-- The witness is a well-formed text and strips. -/
theorem p0bad_wellformed : DeclsWellFormed p0bad ∧ WellFormedText p0bad ∧
    (stripText? 0 p0bad.toList).isSome = true := by
  refine ⟨p0bad_declsWellFormed, ⟨p0bad_stripSome, p0bad_declsWellFormed, p0bad_lineReads, ?_⟩,
    p0bad_stripSome⟩
  intro c l hl
  rw [p0bad_entries] at hl
  cases hl

/-- The witness is not `p0`: its program lines are the two of the send-first loop. -/
theorem p0bad_ne_p0 : p0bad ≠ p0 := by
  intro h
  have hlen := congrArg (List.length ∘ progLinesOf) h
  simp only [Function.comp_apply, p0bad_progLinesOf, p0_progLinesOf, List.length_cons,
    List.length_nil] at hlen
  omega

/-- `M0` does not accept the witness: it accepts `p0` alone. -/
theorem m0_not_accepts_p0bad : ¬ M0.accepts p0bad := by
  simp only [m0_accepts_iff]
  exact p0bad_ne_p0

end Gabbro.Core.Goal
