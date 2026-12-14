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

/-- The refuter text with header `ds`: one sending line, no jump. -/
def rText (ds : List DeclLine) : String := printTextOf ds [p0Send]

theorem rText_textOk : ∀ s ∈ [p0Send], StmtTextOk s := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  exact stmtTextOk_p0Send

theorem rText_ne (ds : List DeclLine) : ds.length + [p0Send].length ≠ 0 := by
  simp only [List.length_cons, List.length_nil]
  omega

theorem rText_strip (ds : List DeclLine) :
    (stripText? 0 (rText ds).toList).isSome = true := by
  apply stripText?_zero_isSome
  have hlist : (rText ds).toList =
      joinLines ((ds.map fun d => joinWords (printDeclWords d)) ++
        ([p0Send].map fun s => joinWords (printStmt s))) :=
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
    lineForms (rText ds) = (ds.map fun _ => LineForm.bad) ++ [LineForm.atom p0Send] :=
  lineForms_printTextOf rText_textOk (rText_ne ds)

/-- The last well-formedness conjunct for a refuter text: after the header, only the
    sending line remains, and it is no declaration line. -/
theorem rText_finalLine (ds : List DeclLine) :
    ∀ line ∈ (splitChars (· == '\n') (stripText 0 (rText ds).toList)).dropWhile headerLine,
      declareLine line = false ∨ isAssignHead line = true := by
  intro line hl
  rw [splitLines_printTextOf rText_textOk (rText_ne ds),
    dropWhile_printTextOf_lines rText_textOk] at hl
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  refine Or.inl ?_
  simp only [declareLine, wordsOf_printStmt stmtTextOk_p0Send, p0Send, printStmt]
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
    · have hlen : i < ds.length + 1 := by
        have h1 := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at h1
        omega
      have hi' : i = ds.length := by omega
      subst hi'
      have hf : f = LineForm.atom p0Send := by
        have h2 := hi
        rw [List.getElem?_append_right (by simp only [List.length_map])] at h2
        simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at h2
        exact h2.symm
      subst hf
      refine Or.inr ?_
      show lineReads (rText ds) _ _ ds.length (LineForm.atom p0Send) = true
      rfl
  · intro c l hl
    rw [hentry] at hl
    cases hl

theorem filterMap_entry_eq_nil {ds : List DeclLine}
    (h : ∀ d ∈ ds, ∀ c l, d ≠ DeclLine.entry c l) :
    (ds.filterMap fun d => match d with | .entry c l => some (c, l) | _ => none) = [] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : (match d with | .entry c l => some (c, l) | _ => none) = none := by
      cases d with
      | entry c l => exact absurd rfl (h _ List.mem_cons_self c l)
      | _ => rfl
    simp only [List.filterMap_cons, hd, Option.toList_none, List.nil_append]
    exact ih (fun x hx => h x (List.mem_cons_of_mem d hx))

theorem rText_entries {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (h : ∀ d ∈ ds, ∀ c l, d ≠ DeclLine.entry c l) : entriesOfText (rText ds) = [] := by
  show entriesOfText (printTextOf ds [p0Send]) = []
  rw [entriesOfText_printTextOf hds rText_textOk (rText_ne ds)]
  exact filterMap_entry_eq_nil h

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

/-- The sending instruction of a refuter text elaborates to the plain send. -/
theorem elaborate_p0Send (names : List (List Char)) :
    elaborateStmt names p0Send = .send 0 0 0 0 false none := by
  simp only [p0Send, elaborateStmt, elaborateOperand, Option.map_none]

/-- The instruction of a refuter text at each address: the send at its body line, none
    elsewhere. -/
theorem rText_elaborate_instr {ds : List DeclLine} (a : Nat) :
    (elaborateText (rText ds)).instr a =
      if a = ds.length then some (.send 0 0 0 0 false none) else none := by
  show (elaborateText (printTextOf ds [p0Send])).instr a =
    if a = ds.length then some (.send 0 0 0 0 false none) else none
  by_cases ha : a = ds.length
  · subst ha
    have h := elaborateText_printTextOf_instr (ds := ds) (ss := [p0Send]) rText_textOk
      (rText_ne ds) (i := 0) (s := p0Send) rfl
    simp only [Nat.add_zero] at h
    rw [h]
    simp only [elaborate_p0Send, ↓reduceIte]
  · rw [if_neg ha]
    by_cases hlt : a < ds.length
    · exact elaborateText_printTextOf_instr_header rText_textOk (rText_ne ds) hlt
    · have ha' : ds.length + 1 ≤ a := by omega
      have hnone : (placed (printTextOf ds [p0Send]))[a]? = none := by
        rw [placed_printTextOf rText_textOk (rText_ne ds)]
        have hlen : ((List.range (ds.length + [p0Send].length)).map
            (fun j => if j < ds.length then ((none, none) : Option Instr × Option Nat)
              else (some (elaborateStmt (namedRegs (printTextOf ds [p0Send]))
                ([p0Send][j - ds.length]?.getD .stop)), some j))).length =
            ds.length + [p0Send].length := by simp only [List.length_map, List.length_range]
        rw [List.getElem?_eq_none_iff]
        omega
      simp only [elaborateText, hnone, Option.bind_none]

theorem filterMap_device_eq_nil {ds : List DeclLine}
    (h : ∀ d ∈ ds, ∀ dv c ps, d ≠ DeclLine.device dv c ps) :
    ((ds.filterMap fun d => match d with
      | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none).foldl
      (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) []) = [] := by
  have h1 : (ds.filterMap fun d => match d with
      | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none) = [] := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      have hd : (match d with
          | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none) = none := by
        cases d with
        | device dv c ps => exact absurd rfl (h _ List.mem_cons_self dv c ps)
        | _ => rfl
      simp only [List.filterMap_cons, hd, Option.toList_none, List.nil_append]
      exact ih (fun x hx => h x (List.mem_cons_of_mem d hx))
  rw [h1]
  rfl

theorem rText_devices {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (h : ∀ d ∈ ds, ∀ dv c ps, d ≠ DeclLine.device dv c ps) :
    devicesOfText (rText ds) = [] := by
  show devicesOfText (printTextOf ds [p0Send]) = []
  rw [devicesOfText_printTextOf hds rText_textOk (rText_ne ds)]
  exact filterMap_device_eq_nil h

/-- The code of a refuter text under any model elaborating by the trusted elaborator:
    the plain elaboration (no devices are declared). -/
theorem rText_code_instr {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (hdev : ∀ d ∈ ds, ∀ dv c ps, d ≠ DeclLine.device dv c ps) (a : Nat) :
    (M.code (rText ds)).instr a =
      if a = ds.length then some (.send 0 0 0 0 false none) else none := by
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
      have hdinit : (match d with | .os n => n | _ => (0 : Nat)) = 0 := by
        cases d with
        | os n => exact absurd rfl (hh _ List.mem_cons_self n)
        | _ => rfl
      simp only [List.foldl_cons, hdinit]
      exact ih (fun x hx => hh x (List.mem_cons_of_mem d hx))
  show osOfText (printTextOf ds [p0Send]) = 0
  rw [osOfText_printTextOf hds rText_textOk (rText_ne ds)]
  exact key ds h

/-- The rows a refuter text selects: its header rows, then `7`, then `3` exactly when it
    declares no fault envelope. -/
theorem rText_rowsOf {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (hdev : ∀ d ∈ ds, ∀ dv c ps, d ≠ DeclLine.device dv c ps)
    (hos : ∀ d ∈ ds, ∀ n, d ≠ DeclLine.os n) :
    M.rowsOf (rText ds) = rowsOfText (rText ds) ++ [7] ++
      (if (M.decl (rText ds)).faults = none then [3] else []) := by
  have hno : ¬ ((∃ pc r k d pu, (M.code (rText ds)).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code (rText ds)).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code (rText ds)).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code (rText ds)).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code (rText ds)).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      · rw [rText_code_instr hE hds hdev] at hpc
        split at hpc
        · cases hpc
        · cases hpc
  have hct : ¬ ∃ pc r a b, (M.code (rText ds)).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    rw [rText_code_instr hE hds hdev] at hpc
    split at hpc
    · cases hpc
    · cases hpc
  have hblind : ((S.osCatalogue (osOfText (rText ds))).map fun c => c.io.blind).getD false = false := by
    rw [rText_osOfText hds hos]
    rfl
  have hblindne : ¬ (((S.osCatalogue (osOfText (rText ds))).map fun c => c.io.blind).getD
      false = true) := by
    rw [hblind]
    exact Bool.false_ne_true
  simp only [CodeModel.rowsOf, if_neg hno, if_neg hct, if_neg hblindne, List.append_nil]

/-- The rows on S of a refuter text whose header rows are `rt` and whose fault envelope
    is `ff`: row `7`, the header rows, row `7` again, and row `3` when `ff` is none. -/
theorem rText_rowsOfS {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (hdev : ∀ d ∈ ds, ∀ dv c ps, d ≠ DeclLine.device dv c ps)
    (hos : ∀ d ∈ ds, ∀ n, d ≠ DeclLine.os n) :
    M.rowsOfS (rText ds) = 7 :: (rowsOfText (rText ds) ++ [7] ++
      (if (M.decl (rText ds)).faults = none then [3] else [])) := by
  simp only [CodeModel.rowsOfS, rText_rowsOf hE hds hdev hos]

end Gabbro.Core.Goal.M1.RefS
