module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBTerm.TakeNilTermB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Prefix facts for the transfer of a thread of `p_term` under appending
  (assignment K3-W8, continuation r3): the instruction cases in usable form,
  the index bound for an event of a well-formed execution, the domain of a
  context of an execution of `p_term`, and the domain and timing-cell state
  of the execution built by appending classified events to its event list.
  Factored out of `thread_transfer_append_term` in `TransferTermB.lean`.
-/

/-- The instruction cases of `p_term`, as a single hypothesis to pass around. -/
theorem term_instr_cases_form {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc i, (M.code p_term).instr pc = some i →
      (pc = pTermD.length ∧ i = .ask 0) ∨ (pc = pTermD.length + 1 ∧ i = .const 3 0) ∨
      (pc = pTermD.length + 2 ∧ i = .const 4 10) ∨ (pc = pTermD.length + 3 ∧ i = .const 5 1) ∨
      (pc = pTermD.length + 4 ∧ i = .take 1 0) ∨ (pc = pTermD.length + 5 ∧ i = .msgPayload 2 1) ∨
      (pc = pTermD.length + 6 ∧ i = .branch 2 (pTermD.length + 10)) ∨ (pc = pTermD.length + 7 ∧ i = .arith .add 3 3 5) ∨
      (pc = pTermD.length + 8 ∧ i = .arith .sub 6 4 3) ∨ (pc = pTermD.length + 9 ∧ i = .branch 6 (pTermD.length + 4)) ∨
      (pc = pTermD.length + 10 ∧ i = .stop) :=
  fun pc i hi => pTerm_instr_cases hE hi

/-- An index carrying an event of a well-formed execution is below its size. -/
theorem term_event_lt_size {y : Execution} (hWF : y.WellFormed) {i : Nat} {e : Ev}
    (hi : y.event i = some e) : i < y.size :=
  (hWF.domain _).mp (by rw [hi]; exact Option.isSome_some)

/-- Context `0` is in domain `0` at every index of an execution of `p_term`. -/
theorem term_domain_eq_zero {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_term h) {y : Execution} (hyE : M.execsB p_term h y)
    {i dm : Nat} (hdm : y.DomainAt 0 i dm) : dm = 0 := by
  have hclsY : ∀ i e, y.event i = some e → termBEventForm e :=
    (pTerm_b_class hE hrows hyE).1
  have h1 := domainAt_zero_of_term (y := y) hclsY hdm
  obtain ⟨_, hdomEq, -⟩ := hyE.1
  rw [h1, hdomEq]
  exact pTerm_initDom_zero 0

/-- Context `0` is in domain `0` at every index of the execution built by appending
    classified tail events to the event list of an execution of `p_term`. -/
theorem term_append_domainAt_zero {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_term h) {y : Execution} (hyE : M.execsB p_term h y)
    (tail : List Ev) (hf : ∀ e ∈ tail, termTailForm e) (i : Nat) :
    (Execution.ofList (evList y ++ tail) (M.initDom p_term) none).DomainAt 0 i 0 := by
  have hclsY : ∀ i e, y.event i = some e → termBEventForm e :=
    (pTerm_b_class hE hrows hyE).1
  have hWF : y.WellFormed := hyE.1.1
  have hL : ∀ e ∈ evList y, termBEventForm e := by
    intro e he
    obtain ⟨i, -, hi⟩ := mem_evList hWF he
    exact hclsY i e hi
  exact domainAt_append_term (M := M) hL hf i

/-- The timing-cell state of the appended execution agrees with the original
    execution at every index up to its size. -/
theorem term_append_uarchAt_eq {M : CodeModel} {y : Execution} (hWF : y.WellFormed)
    (tail : List Ev) (j : Nat) (hj : j ≤ y.size) (cell : Nat) :
    (Execution.ofList (evList y ++ tail) (M.initDom p_term) none).uarchAt j cell =
      y.uarchAt j cell :=
  uarchAt_eq_of_event_eq
    (fun k hk => ofList_append_event_term hWF tail hk) j hj cell
