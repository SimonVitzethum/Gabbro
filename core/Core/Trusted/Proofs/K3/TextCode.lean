module

public import Core.Trusted.Proofs.K3.Text
public import Core.Trusted.Proofs.K3.M1.TextOf

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- `stripText?` in code mode accepts a text with no comment or literal starter. -/
theorem stripText?_zero_isSome {cs : List Char}
    (h : ∀ c ∈ cs, c ≠ '/' ∧ c ≠ '"' ∧ c ≠ '\'') : (stripText? 0 cs).isSome = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨h1, h2, h3⟩ := h c List.mem_cons_self
    have hcs : ∀ x ∈ cs, x ≠ '/' ∧ x ≠ '"' ∧ x ≠ '\'' :=
      fun x hx => h x (List.mem_cons_of_mem c hx)
    have ih' := ih hcs
    obtain ⟨rs, hrs⟩ : ∃ rs, stripText? 0 cs = some rs := by
      cases hcs2 : stripText? 0 cs with
      | none =>
        rw [hcs2] at ih'
        exact absurd ih' Bool.false_ne_true
      | some rs => exact ⟨rs, rfl⟩
    rw [Gabbro.Core.Ref.stripText?.eq_14 c cs (fun _ hc _ => h1 hc) (fun _ hc _ => h1 hc)
      (fun _ _ hc _ => h3 hc) (fun _ _ _ hc _ => h3 hc) (fun _ hc _ => h3 hc)
      (fun _ _ hc _ => h3 hc) (fun _ _ hc _ => h3 hc) h3 h2, hrs]
    rfl

/-- The text of `p0` strips. -/
theorem p0_stripSome : (stripText? 0 p0.toList).isSome = true := by
  apply stripText?_zero_isSome
  have hchars := M1.no_bad_chars_joinLines_printTextOf (ds := p0D) p0Stmts_textOk
  have hlist : p0.toList = joinLines ((p0D.map fun d => joinWords (printDeclWords d)) ++
      (p0Stmts.map fun s => joinWords (printStmt s))) :=
    String.toList_ofList
  rw [hlist]
  exact hchars

/-- The sending line reads back as the sending form, the jump line as the jump form. -/
theorem p0_classify : classifyLine p0SendLine = .atom p0Send ∧
    classifyLine p0JumpLine = .atom (.jump 4) :=
  ⟨classifyLine_printStmt stmtTextOk_p0Send, classifyLine_printStmt stmtTextOk_jump3⟩

/-- The effects the head word `send` names. -/
theorem effectsOfWord_send : effectsOfWord "send".toList = [.send] := rfl

/-- The effects the head word `jump` names: none. -/
theorem effectsOfWord_jump : effectsOfWord "jump".toList = [] := rfl

/-- The sites of the sending line. -/
theorem lineSites_p0SendLine : lineSites p0SendLine = [[Effect.send]] := by
  have hwords : splitChars (fun ch => !isWordChar ch) p0SendLine = printStmt p0Send :=
    splitChars_joinWords stmtTextOk_p0Send.2
  simp only [lineSites, p0_classify.1, hwords, p0Send, printStmt, List.map_cons,
    List.map_nil, effectsOfWord_send]

/-- The sites of the jump line: none. -/
theorem lineSites_p0JumpLine : lineSites p0JumpLine = [] := by
  have hwords : splitChars (fun ch => !isWordChar ch) p0JumpLine = printStmt (.jump 4) :=
    splitChars_joinWords stmtTextOk_jump3.2
  simp only [lineSites, p0_classify.2, hwords, printStmt, List.map_cons, List.map_nil,
    effectsOfWord_jump, List.map_nil]

/-- The program lines of `p0` are its two printed lines (its header is empty). -/
theorem p0_progLines : progLinesOf p0 = [p0SendLine, p0JumpLine] :=
  p0_progLinesOf

/-- The sites of `p0`: the sending line alone, at site `0`. -/
theorem p0_sitesOf : sitesOf p0 = [[Effect.send]] := by
  simp only [sitesOf, p0_progLines, lineSites_p0SendLine, lineSites_p0JumpLine,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The size of every line fragment of `p0` is one. -/
theorem p0_sizes : (lineForms p0).map (LineForm.size (namedRegs p0) (tempBase p0)) =
    [1, 1, 1, 1, 1, 1] := by
  simp only [p0_lineForms, List.map_cons, List.map_nil, LineForm.size]

/-- The address of every line of `p0` is the line itself. -/
theorem p0_addrOfText : ∀ l, addrOfText p0 l = l := by
  intro l
  have hones : ∀ n ∈ (lineForms p0).map (LineForm.size (namedRegs p0) (tempBase p0)), n = 1 := by
    rw [p0_sizes]
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact addrIn_ones hones l

/-- The elaboration of the sending form, with any register allocation. -/
theorem elaborateStmt_p0Send (names : List (List Char)) :
    elaborateStmt names p0Send = .send 0 0 0 0 false none := rfl

/-- The placed program of `p0`: no fragment at a header address, the send at `4`, the jump at `5`. -/
theorem p0_placed : placed p0 =
    [(none, none), (none, none), (none, none), (none, none),
      (some (.send 0 0 0 0 false none), some 4), (some (.jump 4), some 5)] := by
  have hones : ∀ n ∈ ([1, 1, 1, 1, 1, 1] : List Nat), n = 1 := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have haddr : ∀ n, addrIn [1, 1, 1, 1, 1, 1] n = n := addrIn_ones hones
  simp only [placed, p0_lineForms, p0_sizes, List.length_cons, List.length_nil]
  rw [show List.range (6 : Nat) = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem?_cons_zero,
    List.getElem?_cons_succ]
  simp only [Option.map_some, Option.getD_some, lineFragment, Stmt.relocate_id haddr,
    elaborateStmt_p0Send]
  rfl

/-- The line of each address of `p0`. -/
theorem p0_lineOfAddr : ∀ pc, lineOfAddr p0 pc =
    if pc = 4 then some 4 else if pc = 5 then some 5 else none := by
  intro pc
  by_cases h3 : pc = 4
  · subst h3
    simp only [lineOfAddr, p0_placed, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.bind_some]
  · by_cases h4 : pc = 5
    · subst h4
      simp only [lineOfAddr, p0_placed, h3, ↓reduceIte, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.bind_some]
    · have hnone : ([(none, none), (none, none), (none, none), (none, none),
            (some (.send 0 0 0 0 false none), some 4),
            (some (.jump 4), some 5)] : List (Option Instr × Option Nat))[pc]? = none ∨
          ([(none, none), (none, none), (none, none), (none, none),
            (some (.send 0 0 0 0 false none), some 4),
            (some (.jump 4), some 5)] : List (Option Instr × Option Nat))[pc]? =
            some (none, none) := by
        by_cases hlt : pc < 6
        · by_cases hlt3 : pc < 4
          · rcases (show pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 by omega) with rfl | rfl | rfl | rfl <;>
              exact Or.inr rfl
          · rcases (show pc = 4 ∨ pc = 5 by omega) with rfl | rfl
            · exact absurd rfl h3
            · exact absurd rfl h4
        · apply Or.inl
          apply List.getElem?_eq_none_iff.mpr
          simp only [List.length_cons, List.length_nil]
          omega
      rcases hnone with hnone | hnone <;>
        simp only [lineOfAddr, p0_placed, h3, h4, ↓reduceIte, hnone, Option.bind_some,
          Option.bind_none]

/-- The site maps of `p0`: the sending line at `4` alone, at site `0`. -/
theorem p0_siteOfText : siteOfText p0 4 = some 0 ∧ ∀ pc, pc ≠ 4 → siteOfText p0 pc = none := by
  have hrawlen : (splitCharsAll (· == '\n') (stripText 0 p0.toList)).length = 6 := by
    have h := congrArg List.length p0_rawLines
    simp only [rawLines, p0D, List.length_map, List.length_append, List.length_cons,
      List.length_nil] at h
    exact h
  have hdiff : (splitCharsAll (· == '\n') (stripText 0 p0.toList)).length -
      [p0SendLine, p0JumpLine].length = 4 := by
    rw [hrawlen]
    simp only [List.length_cons, List.length_nil]
  constructor
  · simp only [siteOfText, p0_progLines, hdiff, Nat.sub_self, lt_self_iff_false, ite_false,
      Bool.false_eq_true, List.getElem?_cons_zero, lineSites_p0SendLine, List.isEmpty_cons,
      Bool.not_false, ite_true, List.take_zero, List.flatMap_nil, List.length_nil]
  · intro pc hpc
    by_cases hlt : pc < 4
    · simp only [siteOfText, p0_progLines, hdiff, hlt, ↓reduceIte]
    · by_cases h4 : pc = 5
      · subst h4
        have h13 : (5 : Nat) - 4 = 1 := rfl
        simp only [siteOfText, p0_progLines, hdiff,
          if_neg (show ¬ ((5 : Nat) < 4) from by omega), h13, List.getElem?_cons_succ,
          List.getElem?_cons_zero, lineSites_p0JumpLine, List.isEmpty_nil, ite_true]
      · have hnone : ([p0SendLine, p0JumpLine] : List (List Char))[pc - 4]? = none := by
          apply List.getElem?_eq_none_iff.mpr
          simp only [List.length_cons, List.length_nil]
          omega
        simp only [siteOfText, p0_progLines, hdiff,
          if_neg (show ¬ (pc < 4) from by omega), hnone]

/-- The site of each address of `p0`: address `4` alone, at site `0`. -/
theorem p0_siteOfAddr : ∀ pc, siteOfAddr p0 pc = if pc = 4 then some 0 else none := by
  intro pc
  by_cases h3 : pc = 4
  · subst h3
    simp only [siteOfAddr, p0_lineOfAddr, ↓reduceIte, Option.bind_some, p0_siteOfText.1]
  · by_cases h4 : pc = 5
    · subst h4
      have hsite4 : siteOfText p0 5 = none := p0_siteOfText.2 5 (by omega)
      simp only [siteOfAddr, p0_lineOfAddr, h3, ↓reduceIte, Option.bind_some, hsite4]
    · simp only [siteOfAddr, p0_lineOfAddr, h3, h4, ↓reduceIte, Option.bind_none]

/-- The site facts of `p0`, as `p0_sites` states them. -/
theorem p0_sites : sitesOf p0 = [[Effect.send]] ∧
    (∀ pc, siteOfAddr p0 pc = if pc = 4 then some 0 else none) ∧
    (∀ pc, lineOfAddr p0 pc = if pc = 4 then some 4 else if pc = 5 then some 5 else none) :=
  ⟨p0_sitesOf, p0_siteOfAddr, p0_lineOfAddr⟩

/-- `p0` declares no entry. -/
theorem p0_entries : entriesOfText p0 = [] := p0_selections.2.2.2.2.2

/-- A universally quantified `True` (over any binder) is `True`. -/
theorem forall_true_eq {α : Type} : (∀ _ : α, True) = True :=
  propext ⟨fun _ => True.intro, fun _ _ => True.intro⟩

/-- The declarations of `p0` are well formed: every quantified clause meets only its three
    row declarations, and no line after the header looks like a declaration. -/
theorem p0_declsWellFormed : DeclsWellFormed p0 := by
  have hfinal : ∀ line ∈ (splitChars (· == '\n') (stripText 0 p0.toList)).dropWhile headerLine,
      declareLine line = false ∨ isAssignHead line = true := by
    intro line hl
    rw [p0_splitLines] at hl
    have hdrop : ((p0D.map fun d => joinWords (printDeclWords d)) ++
        [p0SendLine, p0JumpLine]).dropWhile headerLine =
        [p0SendLine, p0JumpLine] := by
      simp only [p0D, List.map_cons, List.map_nil, List.cons_append, List.dropWhile_cons,
        headerLine_joinWords_printDeclWords, if_true, headerLine_p0SendLine,
        Bool.false_eq_true, ↓reduceIte, List.nil_append]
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
  rw [p0_declsOf, p0_declLines]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfinal⟩ <;>
    ((repeat intro) <;>
      simp_all only [p0D, List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
        reduceCtorEq, DeclLine.row.injEq, exists_false, false_and, and_false, not_false_eq_true,
        List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some, List.append_nil,
        List.nodup_cons, List.nodup_nil, and_true] <;>
      (try rcases ‹_ ∨ _ ∨ _ ∨ _› with rfl | rfl | rfl | rfl) <;>
      (try rcases ‹_ ∨ _ ∨ _› with rfl | rfl | rfl) <;>
      (try rcases ‹_ ∨ _› with rfl | rfl) <;>
      (try omega) <;> (try contradiction) <;> (try rfl))

/-- A jump line reads when its target reaches an instruction (stated over variables, so the decision
    inside `lineReads` stays open). -/
theorem lineReads_jump_of {text : String} {fs : List LineForm} {sizes : List Nat} {i t : Nat}
    (h : ((placed text)[addrIn sizes t]?.bind Prod.fst).isSome = true) :
    lineReads text fs sizes i (.atom (.jump t)) = true := by
  dsimp only [lineReads, lineFragment, fragSuccsOkFrom, elaborateStmt, Stmt.relocate,
    Instr.succs, Option.elim]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  exact h

/-- Every line of `p0` past its header reads completely. -/
theorem p0_lineReads : ∀ i f, (lineForms p0)[i]? = some f → i < headerLen p0 ∨
    lineReads p0 (lineForms p0)
      ((lineForms p0).map (LineForm.size (namedRegs p0) (tempBase p0))) i f = true := by
  intro i f hi
  rw [p0_lineForms] at hi
  by_cases hlt : i < 4
  · exact Or.inl (by rw [p0_headerLen]; exact hlt)
  · by_cases h3 : i = 4
    · subst h3
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      refine Or.inr ?_
      have h3addr : addrIn [1, 1, 1, 1, 1, 1] 4 = 4 := rfl
      have h4addr : addrIn [1, 1, 1, 1, 1, 1] 5 = 5 := rfl
      dsimp only [lineReads, lineFragment, fragSuccsOkFrom, p0Send, Stmt.relocate,
        elaborateStmt, elaborateOperand, Instr.succs, Option.elim, Option.map]
      simp only [p0_sizes, h3addr, h4addr, List.all_cons, List.all_nil, Bool.and_true,
        p0_placed, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some,
        Option.isSome_some]
    · by_cases h4 : i = 5
      · subst h4
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        refine Or.inr (lineReads_jump_of ?_)
        have h3addr : addrIn [1, 1, 1, 1, 1, 1] 4 = 4 := rfl
        simp only [p0_sizes, h3addr, p0_placed, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.bind_some, Option.isSome_some]
      · have hnone : ([LineForm.bad, LineForm.bad, LineForm.bad, LineForm.bad, LineForm.atom p0Send,
            LineForm.atom (.jump 4)] : List LineForm)[i]? = none :=
          List.getElem?_eq_none_iff.mpr (by
            simp only [List.length_cons, List.length_nil]; omega)
        rw [hnone] at hi
        cases hi

/-- `p0` is a well-formed text and strips. -/
theorem p0_wellformed : DeclsWellFormed p0 ∧ WellFormedText p0 ∧
    (stripText? 0 p0.toList).isSome = true := by
  refine ⟨p0_declsWellFormed, ⟨p0_stripSome, p0_declsWellFormed, p0_lineReads, ?_⟩,
    p0_stripSome⟩
  intro c l hl
  rw [p0_entries] at hl
  cases hl

end Gabbro.Core.Goal
