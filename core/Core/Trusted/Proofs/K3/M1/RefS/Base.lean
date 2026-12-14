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
    simp only [List.filterMap_cons, hd, Option.map_none, List.append_nil]
    exact ih (fun x hx => h x (List.mem_cons_of_mem d hx))

theorem rText_entries {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (h : ∀ d ∈ ds, ∀ c l, d ≠ DeclLine.entry c l) : entriesOfText (rText ds) = [] := by
  rw [entriesOfText_printTextOf hds rText_textOk (rText_ne ds)]
  exact filterMap_entry_eq_nil h

/-- The printable condition for headers without recovery, random or device lines. -/
theorem declPrintable_true {ds : List DeclLine}
    (h : ∀ d ∈ ds, ∀ as, d ≠ DeclLine.recover as) (h2 : ∀ d ∈ ds, ∀ q ws, d ≠ DeclLine.random q ws)
    (h3 : ∀ d ∈ ds, ∀ dv c ps, d ≠ DeclLine.device dv c ps) :
    ∀ d ∈ ds, DeclPrintable d := by
  intro d hd
  cases d with
  | recover as => exact absurd rfl (h d hd as)
  | random q ws => exact absurd rfl (h2 d hd q ws)
  | device dv c ps => exact absurd rfl (h3 d hd dv c ps)
  | _ => exact True.intro

end Gabbro.Core.Goal.M1.RefS
