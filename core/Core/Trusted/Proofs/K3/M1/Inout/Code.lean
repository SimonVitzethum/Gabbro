module

public import Core.Trusted.Proofs.K3.M1.ProgramsB
public import Core.Trusted.Proofs.K3.Goal.LegsGoal

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Code and declaration facts for the ask-once family of M1 (`inoutBody` over a header of
  session lines only), parametrized over the header list `ds` so that `p_inout` (empty
  header) and `p_sessA`/`p_sessB` (one session line) share one classification. The body
  elaborates, at absolute addresses `ds.length + 0 .. ds.length + 4`, to
  `ask 0; take 1 0; msgPayload 2 1; send 0 2 0 0; jump (ds.length + 1)`, every context
  enters at `ds.length`, no device is declared, and the declarations read only the
  defaults of an empty header except for `session`, which no field below reads.
-/

/-- The facts about a code model at an ask-once text that the A/B legs read. -/
structure InoutFacts (M : CodeModel) (txt : String) (base : Nat) : Prop where
  codeEq : M.code txt = elaborateText txt
  entryEq : ∀ c, (M.code txt).entry c = base
  instrAsk : (M.code txt).instr base = some (.ask 0)
  instrTake : (M.code txt).instr (base + 1) = some (.take 1 0)
  instrMsg : (M.code txt).instr (base + 2) = some (.msgPayload 2 1)
  instrSend : (M.code txt).instr (base + 3) = some (.send 0 2 0 0 false none)
  instrJump : (M.code txt).instr (base + 4) = some (.jump (base + 1))
  instrCases : ∀ pc i, (M.code txt).instr pc = some i →
    (pc = base ∧ i = .ask 0) ∨ (pc = base + 1 ∧ i = .take 1 0) ∨
    (pc = base + 2 ∧ i = .msgPayload 2 1) ∨
    (pc = base + 3 ∧ i = .send 0 2 0 0 false none) ∨ (pc = base + 4 ∧ i = .jump (base + 1))
  instrNoneAbove : ∀ pc, base + 5 ≤ pc → (M.code txt).instr pc = none
  instrNoneBelow : ∀ pc, pc < base → (M.code txt).instr pc = none
  outsideF : ∀ c, (M.decl txt).outside c = false
  qlabelF : ∀ q, (M.decl txt).qlabel q = 0
  protocolF : ∀ ch, (M.decl txt).protocol ch = none
  reachF : ∀ c, (M.decl txt).reach c = none
  budgetF : ∀ d, (M.decl txt).budget d = none
  memLimitF : ∀ d, (M.decl txt).memLimit d = none
  holdLimitF : ∀ l, (M.decl txt).holdLimit l = none
  recoverF : ∀ w, (M.decl txt).recover w = true
  constDurationF : (M.decl txt).constDuration = none
  deterministicF : (M.decl txt).deterministic = false
  faultsF : (M.decl txt).faults = none
  randomF : ∀ q, (M.decl txt).random q = []
  endsF : (M.decl txt).ends = []
  terminatesF : ∀ c, (M.decl txt).terminates c = false
  expectedF : ∀ c, (M.decl txt).expected c = none
  privacyF : ∀ q, (M.decl txt).privacy q = none
  guessF : ∀ q, (M.decl txt).guess q = none
  shareF : ∀ d, (M.decl txt).share d = none
  domainsF : ∀ c, M.initDom txt c = 0
  durableF : durableOfText txt = none
  devicesF : devicesOfText txt = []
  rowsFF : ∀ h, M.rowsHold txt h → h.faults = false ∧ h.cpuFaults = false

/-- A fold over session lines only is the identity on every accumulator. -/
theorem foldl_session {α : Type} {ds : List DeclLine}
    (h : ∀ d ∈ ds, (∃ ch q side ts, d = .session ch q side ts) ∨ ∃ n, d = .row n)
    (step : α → DeclLine → α)
    (hstep : ∀ a ch q side ts, step a (.session ch q side ts) = a)
    (hrow : ∀ a n, step a (.row n) = a) (a : α) :
    ds.foldl step a = a := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    rcases h d List.mem_cons_self with ⟨ch, q, side, ts, rfl⟩ | ⟨n, rfl⟩
    · simp only [List.foldl_cons, hstep]
      exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) a
    · simp only [List.foldl_cons, hrow]
      exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) a

/-- `any` over session lines only, of a predicate false on session lines, is `false`. -/
theorem any_session {ds : List DeclLine}
    (h : ∀ d ∈ ds, (∃ ch q side ts, d = .session ch q side ts) ∨ ∃ n, d = .row n)
    (f : DeclLine → Bool)
    (hf : ∀ ch q side ts, f (.session ch q side ts) = false)
    (hrow : ∀ n, f (.row n) = false) :
    ds.any f = false := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rcases h d List.mem_cons_self with ⟨ch, q, side, ts, rfl⟩ | ⟨n, rfl⟩
    · simp only [List.any_cons, hf, Bool.false_or]
      exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    · simp only [List.any_cons, hrow, Bool.false_or]
      exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- `all` over session lines only, of a predicate true on session lines, is `true`. -/
theorem all_session {ds : List DeclLine}
    (h : ∀ d ∈ ds, (∃ ch q side ts, d = .session ch q side ts) ∨ ∃ n, d = .row n)
    (f : DeclLine → Bool)
    (hf : ∀ ch q side ts, f (.session ch q side ts) = true)
    (hrow : ∀ n, f (.row n) = true) :
    ds.all f = true := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rcases h d List.mem_cons_self with ⟨ch, q, side, ts, rfl⟩ | ⟨n, rfl⟩
    · simp only [List.all_cons, hf, Bool.true_and]
      exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    · simp only [List.all_cons, hrow, Bool.true_and]
      exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- `filterMap` over session lines only, of a function none on session lines, is `[]`. -/
theorem filterMap_session {α : Type} {ds : List DeclLine}
    (h : ∀ d ∈ ds, (∃ ch q side ts, d = .session ch q side ts) ∨ ∃ n, d = .row n)
    (f : DeclLine → Option α)
    (hf : ∀ ch q side ts, f (.session ch q side ts) = none)
    (hrow : ∀ n, f (.row n) = none) :
    ds.filterMap f = [] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rcases h d List.mem_cons_self with ⟨ch, q, side, ts, rfl⟩ | ⟨n, rfl⟩
    · simp only [List.filterMap_cons, hf, Option.toList_none, List.nil_append]
      exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    · simp only [List.filterMap_cons, hrow, Option.toList_none, List.nil_append]
      exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- Every selected row line of `m1RowDecls` is a row line. -/
theorem mem_m1RowDecls_row {d : DeclLine} (hd : d ∈ m1RowDecls) : ∃ n, d = .row n := by
  simp only [m1RowDecls, List.mem_map] at hd
  obtain ⟨n, -, rfl⟩ := hd
  exact ⟨n, rfl⟩

/-- Appending the selected row lines to a header of session and row lines keeps every line
    a session or a row line. -/
theorem sess_or_row_append_m1 {ds : List DeclLine}
    (hds : ∀ d ∈ ds, (∃ ch q side ts, d = .session ch q side ts) ∨ ∃ n, d = .row n) :
    ∀ d ∈ ds ++ m1RowDecls,
      (∃ ch q side ts, d = .session ch q side ts) ∨ ∃ n, d = .row n := by
  intro d hd
  rw [List.mem_append] at hd
  rcases hd with hd | hd
  · exact hds d hd
  · exact Or.inr (mem_m1RowDecls_row hd)

/-- No instruction of an ask-once text stands at or above `ds.length + 5`, and every
    instruction there is one of the five body forms (the `instrCases` field). -/
theorem inout_elaborate_instr_cases {ds : List DeclLine}
    (hds : ∀ d ∈ ds, DeclPrintable d) {pc : Nat} {i : Instr}
    (hi : (elaborateText (printTextOf ds (inoutBody ds.length))).instr pc = some i) :
    (pc = ds.length ∧ i = .ask 0) ∨ (pc = ds.length + 1 ∧ i = .take 1 0) ∨
    (pc = ds.length + 2 ∧ i = .msgPayload 2 1) ∨
    (pc = ds.length + 3 ∧ i = .send 0 2 0 0 false none) ∨
    (pc = ds.length + 4 ∧ i = .jump (ds.length + 1)) := by
  have hok : ∀ s ∈ inoutBody ds.length, StmtTextOk s := inoutBody_textOk ds.length
  have hne : ds.length + (inoutBody ds.length).length ≠ 0 := by
    simp only [inoutBody, List.length_cons, List.length_nil]; omega
  have hlen : (inoutBody ds.length).length = 5 := rfl
  by_cases hbelow : pc < ds.length
  · rw [elaborateText_printTextOf_instr_header hok hne hbelow] at hi
    cases hi
  by_cases habove : ds.length + 5 ≤ pc
  · have hnone : (elaborateText (printTextOf ds (inoutBody ds.length))).instr pc = none := by
      have hplaced := placed_printTextOf (ds := ds) (ss := inoutBody ds.length) hok hne
      have hplen : (placed (printTextOf ds (inoutBody ds.length))).length =
          ds.length + 5 := by
        rw [hplaced]
        simp only [List.length_map, List.length_range, hlen]
      simp only [elaborateText]
      rw [List.getElem?_eq_none_iff.mpr (by omega)]
      rfl
    rw [hnone] at hi
    cases hi
  · have hpcases : pc = ds.length ∨ pc = ds.length + 1 ∨ pc = ds.length + 2 ∨
        pc = ds.length + 3 ∨ pc = ds.length + 4 := by omega
    rcases hpcases with rfl | rfl | rfl | rfl | rfl
    · have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
        (i := 0) (s := .ask (.num 0)) hok hne rfl
      simp only [elaborateStmt, elaborateOperand, Nat.add_zero] at h
      exact Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩
    · have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
        (i := 1) (s := .take (.num 1) (.num 0)) hok hne rfl
      simp only [elaborateStmt, elaborateOperand] at h
      exact Or.inr (Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩)
    · have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
        (i := 2) (s := .msgPayload (.num 2) (.num 1)) hok hne rfl
      simp only [elaborateStmt, elaborateOperand] at h
      exact Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩))
    · have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
        (i := 3) (s := .send (.num 0) (.num 2) 0 0 false none) hok hne rfl
      simp only [elaborateStmt, elaborateOperand] at h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩)))
    · have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
        (i := 4) (s := .jump (ds.length + 1)) hok hne rfl
      simp only [elaborateStmt, elaborateOperand] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Option.some.inj (hi.symm.trans h)⟩)))

/-- No instruction of an ask-once text stands at or above `ds.length + 5`. -/
theorem inout_elaborate_instr_none_above {ds : List DeclLine}
    (hds : ∀ d ∈ ds, DeclPrintable d) {pc : Nat} (hpc : ds.length + 5 ≤ pc) :
    (elaborateText (printTextOf ds (inoutBody ds.length))).instr pc = none := by
  have hok : ∀ s ∈ inoutBody ds.length, StmtTextOk s := inoutBody_textOk ds.length
  have hne : ds.length + (inoutBody ds.length).length ≠ 0 := by
    simp only [inoutBody, List.length_cons, List.length_nil]; omega
  have hplaced := placed_printTextOf (ds := ds) (ss := inoutBody ds.length) hok hne
  have hplen : (placed (printTextOf ds (inoutBody ds.length))).length =
      ds.length + 5 := by
    rw [hplaced]
    simp only [List.length_map, List.length_range, inoutBody, List.length_cons,
      List.length_nil]
  simp only [elaborateText]
  rw [List.getElem?_eq_none_iff.mpr (by omega)]
  rfl

/-- The device list of an ask-once text over session lines only is empty. -/
theorem devicesOfText_inout {ds : List DeclLine}
    (hds : ∀ d ∈ ds, DeclPrintable d)
    (hsess : ∀ d ∈ ds, (∃ ch q side ts, d = .session ch q side ts) ∨ ∃ n, d = .row n) :
    devicesOfText (printTextOf ds (inoutBody ds.length)) = [] := by
  have hok : ∀ s ∈ inoutBody ds.length, StmtTextOk s := inoutBody_textOk ds.length
  have hne : ds.length + (inoutBody ds.length).length ≠ 0 := by
    simp only [inoutBody, List.length_cons, List.length_nil]; omega
  rw [devicesOfText_printTextOf hds hok hne]
  have hf : ds.filterMap (fun d => match d with
      | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none) = [] :=
    filterMap_session hsess _ (fun ch q side ts => rfl) (fun n => rfl)
  have hgoal : (ds.filterMap (fun d => match d with
      | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none)).foldl
      (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) [] = [] := by
    rw [hf]
    rfl
  exact hgoal

/-- The rows of an ask-once text over session lines only are rows `7` and `3`, under any
    model elaborating by `elaborateText`: no instruction selects another row, the host
    contract at `os 0` is not blind, and no fault envelope is declared. -/
theorem rowsOf_inout {M : CodeModel} (hE : M.elaborate = elaborateText)
    {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (hsess : ∀ d ∈ ds, ∃ ch q side ts, d = .session ch q side ts) :
    M.rowsOf (printTextOf ds (inoutBody ds.length)) = [] := by
  have hok : ∀ s ∈ inoutBody ds.length, StmtTextOk s := inoutBody_textOk ds.length
  have hne : ds.length + (inoutBody ds.length).length ≠ 0 := by
    simp only [inoutBody, List.length_cons, List.length_nil]; omega
  have hdev := devicesOfText_inout hds (fun d hd => Or.inl (hsess d hd)) (ds := ds)
  have hcode : M.code (printTextOf ds (inoutBody ds.length)) =
      elaborateText (printTextOf ds (inoutBody ds.length)) := by
    simp only [CodeModel.code, hE, hdev, Gabbro.Core.LibAB.withDevices]
  have hcases : ∀ pc i,
      (elaborateText (printTextOf ds (inoutBody ds.length))).instr pc = some i →
      (pc = ds.length ∧ i = .ask 0) ∨ (pc = ds.length + 1 ∧ i = .take 1 0) ∨
      (pc = ds.length + 2 ∧ i = .msgPayload 2 1) ∨
      (pc = ds.length + 3 ∧ i = .send 0 2 0 0 false none) ∨
      (pc = ds.length + 4 ∧ i = .jump (ds.length + 1)) :=
    fun pc i hi => inout_elaborate_instr_cases hds hi
  have hno : ¬ ((∃ pc r k d pu, (M.code (printTextOf ds (inoutBody ds.length))).instr pc =
        some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code (printTextOf ds (inoutBody ds.length))).instr pc =
        some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code (printTextOf ds (inoutBody ds.length))).instr pc =
        some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code (printTextOf ds (inoutBody ds.length))).instr pc =
        some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code (printTextOf ds (inoutBody ds.length))).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rw [hcode]
    rintro (⟨pc, r, k, d, pu, hi⟩ | ⟨pc, k, n, pu, al, hi⟩ | ⟨pc, k, d, hi⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hi⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hi⟩) <;>
      rcases hcases pc _ hi with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
  have hnoct : ¬ ∃ pc r a b, (M.code (printTextOf ds (inoutBody ds.length))).instr pc =
      some (.ctEq r a b) := by
    rw [hcode]
    rintro ⟨pc, r, a, b, hi⟩
    rcases hcases pc _ hi with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
  have hrowstext : rowsOfText (printTextOf ds (inoutBody ds.length)) = [] := by
    rw [rowsOfText_printTextOf hds hok hne]
    have key : ∀ ds : List DeclLine, (∀ d ∈ ds, ∃ ch q side ts, d = .session ch q side ts) →
        ds.filterMap (fun d => match d with
          | .row i => some i
          | .constTime n => some (32 * n + 6)
          | _ => none) = [] := by
      intro ds hd
      induction ds with
      | nil => rfl
      | cons d ds ih =>
        obtain ⟨ch, q, side, ts, rfl⟩ := hd d List.mem_cons_self
        simp only [List.filterMap_cons, Option.toList_none, List.nil_append]
        exact ih (fun d hd' => hd d (List.mem_cons_of_mem _ hd'))
    exact key ds hsess
  simp only [CodeModel.rowsOf, hrowstext]

/-- Rows `7` and `3` selected by an ask-once text hold only of fault-free hardware. -/
theorem rowsHold_inout_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText)
    {ds : List DeclLine}
    (h3mem : 3 ∈ rowsOfText (printTextOf ds (inoutBody ds.length)))
    (h7mem : 7 ∈ rowsOfText (printTextOf ds (inoutBody ds.length)))
    {h : Hw} (hr : M.rowsHold (printTextOf ds (inoutBody ds.length)) h) :
    h.faults = false ∧ h.cpuFaults = false :=
  ⟨hr.1 3 h3mem, hr.1 7 h7mem⟩

theorem inoutFacts_print {M : CodeModel} (hE : M.elaborate = elaborateText)
    {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (hsess : ∀ d ∈ ds, (∃ ch q side ts, d = .session ch q side ts) ∨ ∃ n, d = .row n)
    (h3mem : 3 ∈ rowsOfText (printTextOf ds (inoutBody ds.length)))
    (h7mem : 7 ∈ rowsOfText (printTextOf ds (inoutBody ds.length))) :
    InoutFacts M (printTextOf ds (inoutBody ds.length)) ds.length := by
  have hok : ∀ s ∈ inoutBody ds.length, StmtTextOk s := inoutBody_textOk ds.length
  have hne : ds.length + (inoutBody ds.length).length ≠ 0 := by
    simp only [inoutBody, List.length_cons, List.length_nil]; omega
  have hdev := devicesOfText_inout hds hsess (ds := ds)
  have hcode : M.code (printTextOf ds (inoutBody ds.length)) =
      elaborateText (printTextOf ds (inoutBody ds.length)) := by
    simp only [CodeModel.code, hE, hdev, Gabbro.Core.LibAB.withDevices]
  have hentry : ∀ c, (elaborateText (printTextOf ds (inoutBody ds.length))).entry c =
      ds.length := by
    intro c
    apply entry_printTextOf_default hds hok hne c
    have hf : ds.filterMap (fun d => match d with
        | .entry c l => some (c, l) | _ => none) = [] :=
      filterMap_session hsess _ (fun ch q side ts => rfl) (fun n => rfl)
    have h2 : (ds.filterMap (fun d => match d with
        | .entry c l => some (c, l) | _ => none)).find? (fun e => e.1 == c) = none := by
      rw [hf]
      rfl
    exact h2
  refine ⟨hcode, fun c => by rw [hcode]; exact hentry c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hcode]
    have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
      (i := 0) (s := .ask (.num 0)) hok hne rfl
    simpa only [elaborateStmt, elaborateOperand, Nat.add_zero] using h
  · rw [hcode]
    have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
      (i := 1) (s := .take (.num 1) (.num 0)) hok hne rfl
    simpa only [elaborateStmt, elaborateOperand] using h
  · rw [hcode]
    have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
      (i := 2) (s := .msgPayload (.num 2) (.num 1)) hok hne rfl
    simpa only [elaborateStmt, elaborateOperand] using h
  · rw [hcode]
    have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
      (i := 3) (s := .send (.num 0) (.num 2) 0 0 false none) hok hne rfl
    simpa only [elaborateStmt, elaborateOperand, Option.map_none] using h
  · rw [hcode]
    have h := elaborateText_printTextOf_instr (ds := ds) (ss := inoutBody ds.length)
      (i := 4) (s := .jump (ds.length + 1)) hok hne rfl
    simpa only [elaborateStmt, elaborateOperand] using h
  · intro pc i hi
    rw [hcode] at hi
    exact inout_elaborate_instr_cases hds hi
  · intro pc hpc
    rw [hcode]
    exact inout_elaborate_instr_none_above hds hpc
  · intro pc hpc
    rw [hcode]
    exact elaborateText_printTextOf_instr_header hok hne hpc
  · intro c
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).outside c = false
    rw [decl_outside_printTextOf hds hok hne]
    exact any_session hsess _ (fun ch q side ts => rfl) (fun n => rfl)
  · intro q
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).qlabel q = 0
    rw [decl_qlabel_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch q0 side ts => rfl) (fun a n => rfl) 0
  · intro ch
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).protocol ch = none
    rw [decl_protocol_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch0 q side ts => rfl) (fun a n => rfl) none
  · intro c
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).reach c = none
    rw [decl_reach_printTextOf hds hok hne]
    have h2 : (ds.any fun d => match d with
        | .sends c' _ => c' == c | .asks c' _ => c' == c | _ => false) = false :=
      any_session hsess _ (fun ch q side ts => rfl) (fun n => rfl)
    have hgoal : (if (ds.any fun d => match d with
        | .sends c' _ => c' == c | .asks c' _ => c' == c | _ => false) = true
        then some ((ds.foldl (fun o d => match d with
          | .sends c' chs => if c' = c then chs else o | _ => o) [],
          ds.foldl (fun o d => match d with
            | .asks c' qs => if c' = c then qs else o | _ => o) []))
        else none) = none := by
      rw [h2]
      rfl
    exact hgoal
  · intro d
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).budget d = none
    rw [decl_budget_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch q side ts => rfl) (fun a n => rfl) none
  · intro d
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).memLimit d = none
    rw [decl_memLimit_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch q side ts => rfl) (fun a n => rfl) none
  · intro l
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).holdLimit l = none
    rw [decl_holdLimit_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch q side ts => rfl) (fun a n => rfl) none
  · intro w
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).recover w = true
    rw [decl_recover_printTextOf hds hok hne]
    exact all_session hsess _ (fun ch q side ts => rfl) (fun n => rfl)
  · show (Decl.ofText (printTextOf ds (inoutBody ds.length))).constDuration = none
    rw [decl_constDuration_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch q side ts => rfl) (fun a n => rfl) none
  · show (Decl.ofText (printTextOf ds (inoutBody ds.length))).deterministic = false
    rw [decl_deterministic_printTextOf hds hok hne]
    exact any_session hsess _ (fun ch q side ts => rfl) (fun n => rfl)
  · show (Decl.ofText (printTextOf ds (inoutBody ds.length))).faults = none
    rw [decl_faults_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch q side ts => rfl) (fun a n => rfl) none
  · intro q
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).random q = []
    rw [decl_random_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch q0 side ts => rfl) (fun a n => rfl) []
  · show (Decl.ofText (printTextOf ds (inoutBody ds.length))).ends = []
    rw [decl_ends_printTextOf hds hok hne]
    exact filterMap_session hsess _ (fun ch q side ts => rfl) (fun n => rfl)
  · intro c
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).terminates c = false
    rw [decl_terminates_printTextOf hds hok hne]
    exact any_session hsess _ (fun ch q side ts => rfl) (fun n => rfl)
  · intro c
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).expected c = none
    rw [decl_expected_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch q0 side ts => rfl) (fun a n => rfl) none
  · intro q
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).privacy q = none
    rw [decl_privacy_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch q0 side ts => rfl) (fun a n => rfl) none
  · intro q
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).guess q = none
    rw [decl_guess_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch q0 side ts => rfl) (fun a n => rfl) none
  · intro d
    show (Decl.ofText (printTextOf ds (inoutBody ds.length))).share d = none
    rw [decl_share_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch q side ts => rfl) (fun a n => rfl) none
  · intro c
    show domainsOfText (printTextOf ds (inoutBody ds.length)) c = 0
    rw [domainsOfText_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch q side ts => rfl) (fun a n => rfl) 0
  · rw [durableOfText_printTextOf hds hok hne]
    exact foldl_session hsess _ (fun a ch q side ts => rfl) (fun a n => rfl) none
  · exact hdev
  · intro h hr
    exact rowsHold_inout_faultfree hE h3mem h7mem hr

/-- The facts of `p_inout` under a model elaborating by `elaborateText`. -/
theorem inoutFacts_p_inout {M : CodeModel} (hE : M.elaborate = elaborateText) :
    InoutFacts M p_inout pInoutD.length := by
  have hsess : ∀ d ∈ pInoutD, (∃ ch q side ts, d = .session ch q side ts) ∨ ∃ n, d = .row n := by
    apply sess_or_row_append_m1
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Or.inr ⟨7, rfl⟩
    · exact Or.inr ⟨3, rfl⟩
    · exact Or.inr ⟨18, rfl⟩
  have h3mem : 3 ∈ rowsOfText (printTextOf pInoutD (inoutBody pInoutD.length)) := by
    show 3 ∈ rowsOfText p_inout
    rw [pInout_text.2.1]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have h7mem : 7 ∈ rowsOfText (printTextOf pInoutD (inoutBody pInoutD.length)) := by
    show 7 ∈ rowsOfText p_inout
    rw [pInout_text.2.1]
    exact List.mem_cons_self
  exact inoutFacts_print hE pInout_declPrintable hsess h3mem h7mem

/-- The facts of `p_sessA` under a model elaborating by `elaborateText`, for reuse by
    the session pair classification. -/
theorem inoutFacts_p_sessA {M : CodeModel} (hE : M.elaborate = elaborateText) :
    InoutFacts M p_sessA pSessAD.length := by
  have hsess : ∀ d ∈ pSessAD, (∃ ch q side ts, d = .session ch q side ts) ∨ ∃ n, d = .row n := by
    apply sess_or_row_append_m1
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, 0, false, [(0, false, 0, 0), (0, true, 0, 0)], rfl⟩
    · exact Or.inr ⟨7, rfl⟩
    · exact Or.inr ⟨3, rfl⟩
    · exact Or.inr ⟨18, rfl⟩
    · exact Or.inr ⟨20, rfl⟩
  have h3mem : 3 ∈ rowsOfText (printTextOf pSessAD (inoutBody pSessAD.length)) := by
    show 3 ∈ rowsOfText p_sessA
    rw [pSessA_text.2.1]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have h7mem : 7 ∈ rowsOfText (printTextOf pSessAD (inoutBody pSessAD.length)) := by
    show 7 ∈ rowsOfText p_sessA
    rw [pSessA_text.2.1]
    exact List.mem_cons_self
  exact inoutFacts_print hE pSessA_declPrintable hsess h3mem h7mem

/-- The facts of `p_sessB` under a model elaborating by `elaborateText`, for reuse by
    the session pair classification. -/
theorem inoutFacts_p_sessB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    InoutFacts M p_sessB pSessBD.length := by
  have hsess : ∀ d ∈ pSessBD, (∃ ch q side ts, d = .session ch q side ts) ∨ ∃ n, d = .row n := by
    apply sess_or_row_append_m1
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, 0, true, [(0, false, 0, 0), (0, true, 0, 0)], rfl⟩
    · exact Or.inr ⟨7, rfl⟩
    · exact Or.inr ⟨3, rfl⟩
    · exact Or.inr ⟨18, rfl⟩
    · exact Or.inr ⟨20, rfl⟩
  have h3mem : 3 ∈ rowsOfText (printTextOf pSessBD (inoutBody pSessBD.length)) := by
    show 3 ∈ rowsOfText p_sessB
    rw [pSessB_text.2.1]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have h7mem : 7 ∈ rowsOfText (printTextOf pSessBD (inoutBody pSessBD.length)) := by
    show 7 ∈ rowsOfText p_sessB
    rw [pSessB_text.2.1]
    exact List.mem_cons_self
  exact inoutFacts_print hE pSessB_declPrintable hsess h3mem h7mem

end Gabbro.Core.Goal.M1.Inout
