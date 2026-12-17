module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Steps

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Shared facts for the refuter indices: well-formedness of the empty header, the rows of
  the empty-header text, the marked operation and access of a concrete step, the code
  bound of a one-form image, and vacuous `OutsideKeeps` for traces without outside steps.
-/

/-- The declarations of the empty-header refuter text are well formed. -/
theorem declsWellFormed_rText_nil : DeclsWellFormed (rText []) := by
  unfold DeclsWellFormed
  rw [rText_declsOf (ds := []) (fun d hd => by cases hd),
    rText_declLines (ds := []) (fun d hd => by cases hd)]
  simp only [List.map_nil, List.not_mem_nil, List.filterMap_nil, List.nodup_nil, and_true,
    true_and, not_false_eq_true, false_implies, and_false, iff_true, true_iff, forall_true_eq,
    exists_false, or_false]
  exact rText_finalLine []

theorem print_nil : ∀ d ∈ ([] : List DeclLine), DeclPrintable d :=
  fun d hd => by cases hd

theorem no_os_nil : ∀ d ∈ ([] : List DeclLine), ∀ n, d ≠ DeclLine.os n :=
  fun d hd => by cases hd

theorem no_device_nil : ∀ d ∈ ([] : List DeclLine), ∀ dv c ps, d ≠ DeclLine.device dv c ps :=
  fun d hd => by cases hd

theorem no_durable_nil : ∀ d ∈ ([] : List DeclLine), ∀ b n, d ≠ DeclLine.durable b n :=
  fun d hd => by cases hd

theorem no_entry_nil : ∀ d ∈ ([] : List DeclLine), ∀ c l, d ≠ DeclLine.entry c l :=
  fun d hd => by cases hd

/-- The empty-header refuter text is well formed. -/
theorem wellFormed_rText_nil : WellFormedText (rText []) :=
  rText_wellFormed print_nil declsWellFormed_rText_nil
    (rText_entries print_nil no_entry_nil)

/-- The header rows of the empty-header text are none. -/
theorem rowsOfText_rText_nil : rowsOfText (rText []) = [] := by
  show rowsOfText (printTextOf [] [p0Send]) = []
  rw [rowsOfText_printTextOf print_nil rText_textOk (rText_ne [])]
  rfl

/-- The fault envelope of the empty-header text is none. -/
theorem decl_faults_rText_nil : (Decl.ofText (rText [])).faults = none := by
  show (Decl.ofText (printTextOf [] [p0Send])).faults = none
  rw [decl_faults_printTextOf print_nil rText_textOk (rText_ne [])]
  rfl

/-- The rows on S of the empty-header refuter text. -/
theorem rowsOfS_rText_nil {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p) :
    M.rowsOfS (rText []) = [7, 3, 18] := by
  rw [rText_rowsOfS hE print_nil no_device_nil no_os_nil, rowsOfText_rText_nil]
  simp only [CodeModel.decl, decl_faults_rText_nil, List.nil_append, ↓reduceIte]
  rfl

/-- Membership in the declarations of a refuter text is membership in its header. -/
theorem mem_declsOf_rText {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d) {d : DeclLine} :
    some d ∈ declsOf (rText ds) ↔ d ∈ ds := by
  rw [rText_declsOf hds]
  constructor
  · intro h
    simp only [List.mem_map, Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact hx
  · intro h
    exact List.mem_map.2 ⟨d, h, rfl⟩

/-- The marked operation of an execution step. -/
theorem op_exec {tr : S.STrace} {img : S.SImage} {i : Nat} {s : S.SState} {k rip : Nat}
    {t : S.Thread} {o : S.SOp} (hi : tr[i]? = some (s, .exec k rip))
    (ht : s.threads k = some t) (hann : img.ann rip = some o) :
    tr.op img i = some (o.read t) := by
  simp only [S.STrace.op, hi, ht, hann, Option.bind_some, Option.map_some]

/-- The marked operation of a system call step. -/
theorem op_call {tr : S.STrace} {img : S.SImage} {i k n r : Nat} {args : List Nat}
    {ps : List S.Pending} {s : S.SState} {t : S.Thread} {o : S.SOp}
    (hi : tr[i]? = some (s, .call k n args r ps)) (ht : s.threads k = some t)
    (hann : img.ann t.rip = some o) : tr.op img i = some (o.read t) := by
  simp only [S.STrace.op, hi, ht, hann, Option.bind_some, Option.map_some]

/-- No marked operation at a step whose instruction carries no mark. -/
theorem op_eq_none_of_ann_none {tr : S.STrace} {img : S.SImage} {i k rip : Nat}
    {s : S.SState} (hi : tr[i]? = some (s, .exec k rip)) (hann : img.ann rip = none) :
    tr.op img i = none := by
  simp only [S.STrace.op, hi, hann, Option.bind_none]

/-- The address bound of a one-form image: its code lies below the template length. -/
theorem image_code_lt {M : CodeModel} {p : String} {T : List (S.SInstr × Option S.SOp)}
    (hforms : M.srules.forms p = [p]) (hT : M.srules.template p = T) :
    ∀ a, (∃ i, (M.simage p).code a = some i) → a < T.length := by
  intro a ⟨i, hi⟩
  rw [(image_code_of hforms hT a).1] at hi
  cases h : T[a]? with
  | none =>
    rw [h] at hi
    cases hi
  | some q =>
    exact (List.getElem?_eq_some_iff.mp h).1

/-- A trace with no outside step keeps the windows vacuously. -/
theorem outsideKeeps_none {tr : S.STrace} {img : S.SImage} {hw : S.SHw}
    (h : ∀ p ∈ tr, (∀ party a v, p.2 ≠ S.SEv.outside party a v) ∧
      ∀ party a, p.2 ≠ S.SEv.outsideRead party a) :
    S.OutsideKeeps tr img hw hw.confined := by
  constructor
  · intro i s party a v hi
    have hmem : (s, S.SEv.outside party a v) ∈ tr := List.mem_iff_getElem?.mpr ⟨i, hi⟩
    exact absurd rfl ((h _ hmem).1 party a v)
  · intro i s party a hi
    have hmem : (s, S.SEv.outsideRead party a) ∈ tr := List.mem_iff_getElem?.mpr ⟨i, hi⟩
    exact absurd rfl ((h _ hmem).2 party a)

/-- The start thread's registers all read `0`. -/
theorem start_reg (q : S.GReg) :
    (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags).reg q = 0 := by
  show S.word (S.genericOs.startRegs q) = 0
  simp only [S.genericOs]
  exact word_zero

theorem thread_start_facts :
    (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags).rip = 0 ∧
    (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags).done = false ∧
    (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags).blocked = false ∧
    (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags).buf = [] ∧
    (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags).entry = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The generic host keeps the contract of the empty-header refuter text. -/
theorem osOk_nil {M : CodeModel} : S.OsOk (M.scontract (rText [])) S.genericOs :=
  rText_osOk_generic print_nil no_os_nil no_durable_nil

/-- Hardware for the empty-header refuter text under a gadget of bounded length. -/
theorem hw_nil {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    {T : List (S.SInstr × Option S.SOp)} (hforms : M.srules.forms (rText []) = [rText []])
    (hT : M.srules.template (rText []) = T) (hN : T.length ≤ 2 ^ 32) :
    ∃ hw, M.hwOkS (rText []) hw ∧ hw.bufLimit = some 0 ∧ hw.crashes = false ∧
      hw.faults = false ∧ hw.cpuFaults = false ∧ hw.sampling = false := by
  obtain ⟨hw, hhw, hcrash, hfault, hbuf, hcpu, hsamp, -, -, -, -, -, -, -, -⟩ :=
    exists_hwOkS_rText (crashes := false) (faults := false) (rowsOfS_rText_nil hE)
      (fun i hi => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
      (fun c hc => by
        obtain ⟨i, hi, hm, -⟩ := hc
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega)
      (image_code_lt hforms hT) hN (fun _ => rfl)
  exact ⟨hw, hhw, hbuf, hcrash, hfault, hcpu, hsamp⟩

/-- Hardware for a refuter text whose selected rows are among `7`, `3`, `38`. -/
theorem hw_of_rows {M : CodeModel} {ds : List DeclLine} {rows : List Nat}
    (hrows : M.rowsOfS (rText ds) = rows)
    (hsub : ∀ i ∈ rows, i = 7 ∨ i = 3 ∨ i = 38)
    (hconf : ∀ c, ¬ ∃ i ∈ rows, i % 32 = 0 ∧ i / 32 = c)
    {T : List (S.SInstr × Option S.SOp)} (hforms : M.srules.forms (rText ds) = [rText ds])
    (hT : M.srules.template (rText ds) = T) (hN : T.length ≤ 2 ^ 32) :
    ∃ hw, M.hwOkS (rText ds) hw ∧ hw.bufLimit = some 0 ∧ hw.crashes = false ∧
      hw.faults = false ∧ hw.cpuFaults = false ∧ hw.sampling = false ∧
      hw.confined = (fun _ => false) := by
  obtain ⟨hw, hhw, hcrash, hfault, hbuf, hcpu, hsamp, -, -, -, -, -, hconf, -, -⟩ :=
    exists_hwOkS_rText (crashes := false) (faults := false) hrows hsub hconf
      (image_code_lt hforms hT) hN (fun _ => rfl)
  exact ⟨hw, hhw, hbuf, hcrash, hfault, hcpu, hsamp, hconf⟩

end Gabbro.Core.Goal.M1.RefS
