module

public import Core.Trusted.Proofs.K3.Text
public import Core.Trusted.Proofs.K3.M1.PrintHeads
public import Core.Trusted.Proofs.Decl.PrintDeclText
public import Core.Trusted.Proofs.Decl.PrintTextTheorems
public import Core.Trusted.Decl.Elaborate
public import Core.Trusted.Runs.Forms
public import Core.Trusted.Proofs.K3.M1.Model.TextOf.TextOfBase

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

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
