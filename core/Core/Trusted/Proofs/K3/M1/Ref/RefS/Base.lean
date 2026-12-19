module

public import Core.Trusted.Proofs.K3.SRe.Os
public import Core.Trusted.Proofs.K3.M1.DeclOf
public import Core.Trusted.Proofs.K3.Model
public import Core.Trusted.Proofs.Platform.S.Contract
public import Core.Trusted.Proofs.Platform.Hardware

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Shared framework for the S refuters (`NV:232`, `NV:235`): refuter texts are a printed
  declaration header over the single sending form; the S image of such a text is a gadget
  template supplied per index (assumptions on `M.srules`). A hardware witness and the
  concrete host `os0` are built once here; one-step lemmas for the instructions the
  gadgets use are proved over an arbitrary state/thread.
-/

/-- The refuter text with header `ds`: one sending line and a stop, no jump. -/
def rText (ds : List DeclLine) : String := printTextOf ds [p0Send, .stop]

theorem rText_textOk : ∀ s ∈ [p0Send, .stop], StmtTextOk s := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_stop

theorem rText_ne (ds : List DeclLine) : ds.length + [p0Send, .stop].length ≠ 0 := by
  simp only [List.length_cons, List.length_nil]
  omega

theorem rText_strip (ds : List DeclLine) :
    (stripText? 0 (rText ds).toList).isSome = true := by
  apply stripText?_zero_isSome
  have hlist : (rText ds).toList =
      joinLines ((ds.map fun d => joinWords (printDeclWords d)) ++
        ([p0Send, .stop].map fun s => joinWords (printStmt s))) :=
    String.toList_ofList
  rw [hlist]
  exact no_bad_chars_joinLines_printTextOf rText_textOk

theorem rText_declsOf {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d) :
    declsOf (rText ds) = ds.map some :=
  declsOf_printTextOf hds rText_textOk (rText_ne ds)

theorem rText_declLines {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d) :
    declLines (rText ds) = ds :=
  declLines_printTextOf hds rText_textOk (rText_ne ds)

theorem rText_headerLen (ds : List DeclLine) : headerLen (rText ds) = ds.length :=
  headerLen_printTextOf rText_textOk (rText_ne ds)

theorem rText_lineForms {ds : List DeclLine} :
    lineForms (rText ds) = (ds.map fun _ => LineForm.bad) ++ [LineForm.atom p0Send, LineForm.atom .stop] :=
  lineForms_printTextOf rText_textOk (rText_ne ds)

/-- The last well-formedness conjunct for a refuter text: after the header, only the
    sending and stop lines remain, and neither is a declaration line. -/
theorem rText_finalLine (ds : List DeclLine) :
    ∀ line ∈ (splitChars (· == '\n') (stripText 0 (rText ds).toList)).dropWhile headerLine,
      declareLine line = false ∨ isAssignHead line = true := by
  intro line hl
  change line ∈ (splitChars (· == '\n')
    (stripText 0 (printTextOf ds [p0Send, .stop]).toList)).dropWhile headerLine at hl
  rw [splitLines_printTextOf rText_textOk (rText_ne ds),
    dropWhile_printTextOf_lines rText_textOk] at hl
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · refine Or.inl ?_
    simp only [declareLine, wordsOf_printStmt stmtTextOk_p0Send, p0Send, printStmt]
    rfl
  · refine Or.inl ?_
    simp only [declareLine, wordsOf_printStmt stmtTextOk_stop, printStmt]
    rfl

/-- A refuter text is well formed when its declarations are and it declares no entry. -/
theorem rText_wellFormed {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (hdecl : DeclsWellFormed (rText ds)) (hentry : entriesOfText (rText ds) = []) :
    WellFormedText (rText ds) := by
  refine ⟨rText_strip ds, hdecl, ?_, ?_⟩
  · intro i f hi
    rw [rText_lineForms] at hi
    by_cases hlt : i < ds.length
    · exact Or.inl (by rw [rText_headerLen]; exact hlt)
    · have hlen : i < ds.length + 2 := by
        have h1 := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at h1
        omega
      have hsizes : ∀ n ∈ ((lineForms (rText ds)).map
          (LineForm.size (namedRegs (rText ds)) (tempBase (rText ds)))), n = 1 := by
        intro n hn
        rw [rText_lineForms] at hn
        simp only [List.map_append, List.map_map, LineForm.size] at hn
        rcases List.mem_append.mp hn with h | h
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
          rfl
        · rcases List.mem_cons.mp h with h1 | h1
          · exact h1
          · exact List.mem_singleton.mp h1
      have hplaced1 : ((placed (rText ds))[ds.length + 1]?.bind Prod.fst).isSome = true := by
        have hinstr := elaborateText_printTextOf_instr (ds := ds) (ss := [p0Send, .stop])
          rText_textOk (rText_ne ds) (i := 1) (s := .stop) rfl
        simp only [elaborateText] at hinstr
        show ((placed (printTextOf ds [p0Send, .stop]))[ds.length + 1]?.bind Prod.fst).isSome =
          true
        simp only [hinstr, Option.isSome_some]
      rcases (show i = ds.length ∨ i = ds.length + 1 by omega) with hi' | hi'
      · subst hi'
        have hf : f = LineForm.atom p0Send := by
          have happ : ((ds.map fun _ => LineForm.bad) ++
              [LineForm.atom p0Send, LineForm.atom .stop])[ds.length]? =
              some (LineForm.atom p0Send) := by
            rw [List.getElem?_append_right (by rw [List.length_map]),
              List.length_map]
            simp only [Nat.sub_self, List.getElem?_cons_zero]
          rw [happ] at hi
          simp only [Option.some.injEq] at hi
          exact hi.symm
        subst hf
        refine Or.inr ?_
        show lineReads (rText ds) _ _ ds.length (LineForm.atom p0Send) = true
        dsimp only [lineReads, lineFragment, fragSuccsOkFrom, p0Send, Stmt.relocate,
          elaborateStmt, elaborateOperand, Instr.succs, Option.elim]
        simp only [addrIn_ones hsizes, List.all_cons, List.all_nil, Bool.and_true]
        exact hplaced1
      · subst hi'
        have hf : f = LineForm.atom .stop := by
          have happ : ((ds.map fun _ => LineForm.bad) ++
              [LineForm.atom p0Send, LineForm.atom .stop])[ds.length + 1]? =
              some (LineForm.atom .stop) := by
            rw [List.getElem?_append_right (by rw [List.length_map]; omega),
              List.length_map]
            simp only [Nat.add_sub_cancel_left, List.getElem?_cons_succ,
              List.getElem?_cons_zero]
          rw [happ] at hi
          simp only [Option.some.injEq] at hi
          exact hi.symm
        subst hf
        refine Or.inr ?_
        show lineReads (rText ds) _ _ (ds.length + 1) (LineForm.atom .stop) = true
        dsimp only [lineReads, lineFragment, fragSuccsOkFrom, Stmt.relocate, elaborateStmt,
          Instr.succs, Option.elim, List.all_nil]
        rfl
  · intro c l hl
    rw [hentry] at hl
    cases hl

theorem filterMap_nil_of_forall_none {α β : Type} {f : α → Option β} {ds : List α}
    (h : ∀ x ∈ ds, f x = none) : ds.filterMap f = [] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.filterMap_cons, h d List.mem_cons_self]
    exact ih (fun x hx => h x (List.mem_cons_of_mem d hx))

theorem rText_entries {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (h : ∀ d ∈ ds, ∀ c l, d ≠ DeclLine.entry c l) : entriesOfText (rText ds) = [] := by
  show entriesOfText (printTextOf ds [p0Send, .stop]) = []
  rw [entriesOfText_printTextOf hds rText_textOk (rText_ne ds)]
  exact filterMap_nil_of_forall_none (fun d hd => by
    cases d with
    | entry c l => exact absurd rfl (h _ hd c l)
    | _ => rfl)

/-- The printable condition for headers without recovery, random or device lines. -/
theorem declPrintable_true {ds : List DeclLine}
    (h : ∀ d ∈ ds, ∀ as, d ≠ DeclLine.recover as) (h2 : ∀ d ∈ ds, ∀ q ws, d ≠ DeclLine.random q ws)
    (h3 : ∀ d ∈ ds, ∀ dv c ps, d ≠ DeclLine.device dv c ps) :
    ∀ d ∈ ds, DeclPrintable d := by
  intro d hd
  cases d with
  | recover as => exact absurd rfl (h _ hd as)
  | random q ws => exact absurd rfl (h2 _ hd q ws)
  | device dv c ps => exact absurd rfl (h3 _ hd dv c ps)
  | _ => exact True.intro

/-- A same-domain switch tag line is printable. -/
theorem declPrintable_switch (n : Nat) : DeclPrintable (DeclLine.switch n n) := True.intro

/-- Appending a switch tag preserves printability of a header. -/
theorem printable_append_switch {ds : List DeclLine} (h : ∀ d ∈ ds, DeclPrintable d) (n : Nat) :
    ∀ d ∈ ds ++ [DeclLine.switch n n], DeclPrintable d := by
  intro d hd
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | hd
  · exact h d hd
  · subst hd
    exact declPrintable_switch n

/-- Appending a switch tag preserves the absence of `os` lines. -/
theorem no_os_append_switch {ds : List DeclLine} (h : ∀ d ∈ ds, ∀ m, d ≠ DeclLine.os m)
    (n : Nat) : ∀ d ∈ ds ++ [DeclLine.switch n n], ∀ m, d ≠ DeclLine.os m := by
  intro d hd m hdm
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | hd
  · exact h d hd m hdm
  · subst hd
    cases hdm

/-- Appending a switch tag preserves the absence of device lines. -/
theorem no_device_append_switch {ds : List DeclLine}
    (h : ∀ d ∈ ds, ∀ dv c ps, d ≠ DeclLine.device dv c ps) (n : Nat) :
    ∀ d ∈ ds ++ [DeclLine.switch n n], ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
  intro d hd dv c ps hdm
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | hd
  · exact h d hd dv c ps hdm
  · subst hd
    cases hdm

/-- Appending a switch tag preserves the absence of durable lines. -/
theorem no_durable_append_switch {ds : List DeclLine}
    (h : ∀ d ∈ ds, ∀ b m, d ≠ DeclLine.durable b m) (n : Nat) :
    ∀ d ∈ ds ++ [DeclLine.switch n n], ∀ b m, d ≠ DeclLine.durable b m := by
  intro d hd b m hdm
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | hd
  · exact h d hd b m hdm
  · subst hd
    cases hdm

/-- Appending a switch tag preserves the absence of entry lines. -/
theorem no_entry_append_switch {ds : List DeclLine}
    (h : ∀ d ∈ ds, ∀ c l, d ≠ DeclLine.entry c l) (n : Nat) :
    ∀ d ∈ ds ++ [DeclLine.switch n n], ∀ c l, d ≠ DeclLine.entry c l := by
  intro d hd c l hdm
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | hd
  · exact h d hd c l hdm
  · subst hd
    cases hdm

/-- Appending a switch tag does not change the selected rows of a refuter text. -/
theorem rowsOfText_append_switch {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (n : Nat) : rowsOfText (rText (ds ++ [DeclLine.switch n n])) = rowsOfText (rText ds) := by
  show rowsOfText (printTextOf (ds ++ [DeclLine.switch n n]) [p0Send, .stop]) =
    rowsOfText (printTextOf ds [p0Send, .stop])
  rw [rowsOfText_printTextOf (printable_append_switch hds n) rText_textOk (rText_ne _),
    rowsOfText_printTextOf hds rText_textOk (rText_ne _), List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil, List.append_nil]

/-- Appending a switch tag does not change the fault envelope of a refuter text. -/
theorem decl_faults_append_switch {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (n : Nat) :
    (Decl.ofText (rText (ds ++ [DeclLine.switch n n]))).faults =
      (Decl.ofText (rText ds)).faults := by
  show (Decl.ofText (printTextOf (ds ++ [DeclLine.switch n n]) [p0Send, .stop])).faults =
    (Decl.ofText (printTextOf ds [p0Send, .stop])).faults
  rw [decl_faults_printTextOf (printable_append_switch hds n) rText_textOk (rText_ne _),
    decl_faults_printTextOf hds rText_textOk (rText_ne _), List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

/-- Appending a switch tag does not change the answer labels of a refuter text. -/
theorem labelOfText_append_switch {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (n q : Nat) :
    labelOfText (rText (ds ++ [DeclLine.switch n n])) q = labelOfText (rText ds) q := by
  show labelOfText (printTextOf (ds ++ [DeclLine.switch n n]) [p0Send, .stop]) q =
    labelOfText (printTextOf ds [p0Send, .stop]) q
  rw [labelOfText_printTextOf (printable_append_switch hds n) rText_textOk (rText_ne _) q,
    labelOfText_printTextOf hds rText_textOk (rText_ne _) q, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

/-- The sending instruction of a refuter text elaborates to the plain send. -/
theorem elaborate_p0Send (names : List (List Char)) :
    elaborateStmt names p0Send = .send 0 0 0 0 false none := by
  simp only [p0Send, elaborateStmt, elaborateOperand, Option.map_none]

/-- The instruction of a refuter text at each address: the send at its body line, the stop
    after it, none elsewhere. -/
theorem rText_elaborate_instr {ds : List DeclLine} (a : Nat) :
    (elaborateText (rText ds)).instr a =
      if a = ds.length then some (.send 0 0 0 0 false none)
      else if a = ds.length + 1 then some .stop else none := by
  show (elaborateText (printTextOf ds [p0Send, .stop])).instr a =
    if a = ds.length then some (.send 0 0 0 0 false none)
    else if a = ds.length + 1 then some .stop else none
  by_cases ha : a = ds.length
  · subst ha
    have h := elaborateText_printTextOf_instr (ds := ds) (ss := [p0Send, .stop]) rText_textOk
      (rText_ne ds) (i := 0) (s := p0Send) rfl
    simp only [Nat.add_zero] at h
    rw [h]
    simp only [elaborate_p0Send, ↓reduceIte]
  · by_cases ha2 : a = ds.length + 1
    · subst ha2
      have h := elaborateText_printTextOf_instr (ds := ds) (ss := [p0Send, .stop]) rText_textOk
        (rText_ne ds) (i := 1) (s := .stop) rfl
      rw [if_neg ha, if_pos rfl, h]
      simp only [elaborateStmt]
    · rw [if_neg ha, if_neg ha2]
      by_cases hlt : a < ds.length
      · exact elaborateText_printTextOf_instr_header rText_textOk (rText_ne ds) hlt
      · have ha' : ds.length + 2 ≤ a := by omega
        have hnone : (placed (printTextOf ds [p0Send, .stop]))[a]? = none := by
          rw [placed_printTextOf rText_textOk (rText_ne ds), List.getElem?_eq_none_iff]
          simp only [List.length_map, List.length_range, List.length_cons, List.length_nil]
          omega
        simp only [elaborateText, hnone, Option.bind_none]

theorem rText_devices {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (h : ∀ d ∈ ds, ∀ dv c ps, d ≠ DeclLine.device dv c ps) :
    devicesOfText (rText ds) = [] := by
  show devicesOfText (printTextOf ds [p0Send, .stop]) = []
  rw [devicesOfText_printTextOf hds rText_textOk (rText_ne ds)]
  exact congrArg (fun l : List (Gabbro.Core.LibAB.Device × Ctx ×
      Gabbro.Core.LibAB.DeviceParams) => l.foldl
    (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) [])
    (filterMap_nil_of_forall_none (f := fun d : DeclLine => match d with
      | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none) (fun d hd => by
      cases d with
      | device dv c ps => exact absurd rfl (h _ hd dv c ps)
      | _ => rfl))

/-- The code of a refuter text under any model elaborating by the trusted elaborator:
    the plain elaboration (no devices are declared). -/
theorem rText_code_instr {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (hdev : ∀ d ∈ ds, ∀ dv c ps, d ≠ DeclLine.device dv c ps) (a : Nat) :
    (M.code (rText ds)).instr a =
      if a = ds.length then some (.send 0 0 0 0 false none)
      else if a = ds.length + 1 then some .stop else none := by
  have hdev' : devicesOfText (rText ds) = [] := rText_devices hds hdev
  simp only [CodeModel.code, hE, hdev', Gabbro.Core.LibAB.withDevices]
  exact rText_elaborate_instr a

/-- A refuter text with a printable header and no `os` line selects host contract `0`. -/
theorem rText_osOfText {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (h : ∀ d ∈ ds, ∀ n, d ≠ DeclLine.os n) : osOfText (rText ds) = 0 := by
  have key : ∀ ds : List DeclLine, (∀ d ∈ ds, ∀ n, d ≠ DeclLine.os n) →
      ds.foldl (fun b d => match d with | .os n => n | _ => b) 0 = 0 := by
    intro ds
    induction ds with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro hh
      cases d with
      | os n => exact absurd rfl (hh _ List.mem_cons_self n)
      | _ =>
        simp only [List.foldl_cons]
        exact ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
  show osOfText (printTextOf ds [p0Send, .stop]) = 0
  rw [osOfText_printTextOf hds rText_textOk (rText_ne ds)]
  exact key ds h

/-- The rows a refuter text selects: exactly the rows its header selects. -/
theorem rText_rowsOf {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (hdev : ∀ d ∈ ds, ∀ dv c ps, d ≠ DeclLine.device dv c ps)
    (hos : ∀ d ∈ ds, ∀ n, d ≠ DeclLine.os n) :
    M.rowsOf (rText ds) = rowsOfText (rText ds) := by
  simp only [CodeModel.rowsOf]

/-- The rows on S of a refuter text: exactly the rows its header selects. -/
theorem rText_rowsOfS {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (hdev : ∀ d ∈ ds, ∀ dv c ps, d ≠ DeclLine.device dv c ps)
    (hos : ∀ d ∈ ds, ∀ n, d ≠ DeclLine.os n) :
    M.rowsOfS (rText ds) = rowsOfText (rText ds) := by
  simp only [CodeModel.rowsOfS, CodeModel.rowsOf]

end Gabbro.Core.Goal.M1.RefS
