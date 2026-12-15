module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.PrefixEndsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Prefix facts for the transfer of a thread of `p_ends` under appending
  (assignment K3-W8, continuation r4): the instruction cases in usable form, the
  index bound for an event of a well-formed execution, the domain of context `0`
  of an execution of `p_ends`, and the domain and timing-cell state of the
  execution built by appending classified events to its event list.
-/

/-- The instruction cases of `p_ends`, as a single hypothesis to pass around. -/
theorem ends_instr_cases_form {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc i, (M.code p_ends).instr pc = some i →
      (pc = 2 ∧ i = .ask 0) ∨ (pc = 3 ∧ i = .take 1 0) ∨
      (pc = 4 ∧ i = .msgPayload 2 1) ∨ (pc = 5 ∧ i = .branch 2 7) ∨
      (pc = 6 ∧ i = .stop) ∨ (pc = 7 ∧ i = .take 1 0) ∨
      (pc = 8 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 9 ∧ i = .jump 7) :=
  fun pc i hi => pEnds_instr_cases hE hi

/-- An index carrying an event of a well-formed execution is below its size. -/
theorem ends_event_lt_size {y : Execution} (hWF : y.WellFormed) {i : Nat} {e : Ev}
    (hi : y.event i = some e) : i < y.size :=
  (hWF.domain _).mp (by rw [hi]; exact Option.isSome_some)

/-- Every context of `p_ends` starts in domain `0`. -/
theorem pEnds_initDom_zero {M : CodeModel} : ∀ c, (M.initDom p_ends) c = 0 := by
  intro c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd, _⟩ :=
    pEnds_declB
  exact hd c

/-- Context `0` is in domain `0` at every index of an execution of `p_ends`. -/
theorem ends_domain_eq_zero {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_ends h) {y : Execution} (hyE : M.execsB p_ends h y)
    {i dm : Nat} (hdm : y.DomainAt 0 i dm) : dm = 0 := by
  have hclsY : ∀ i e, y.event i = some e → endsBEventForm e :=
    (pEnds_b_class hE hrows hyE).1
  have h1 := domainAt_zero_of_ends (y := y) hclsY hdm
  obtain ⟨_, hdomEq, -⟩ := hyE.1
  rw [h1, hdomEq]
  exact pEnds_initDom_zero 0

/-- Context `0` is in domain `0` at every index of an execution built by appending
    classified tail events to the event list of an execution of `p_ends`. -/
theorem ends_append_domainAt_zero {M : CodeModel} {L tail : List Ev}
    (hL : ∀ e ∈ L, endsBEventForm e) (htail : ∀ e ∈ tail, endsTailForm e) (i : Nat) :
    (Execution.ofList (L ++ tail) (M.initDom p_ends) none).DomainAt 0 i 0 := by
  have hforms : ∀ e ∈ L ++ tail, endsBEventForm e :=
    fun e he => (List.mem_append.mp he).elim (hL e) (fun he' => endsTailForm_ends (htail e he'))
  have h0 := pEnds_initDom_zero (M := M) 0
  have h := domainAt_ofList_ends (dom0 := M.initDom p_ends) (dur := none)
    (fun i e hi => hforms e (List.mem_of_getElem? hi)) i
  rwa [h0] at h

/-- The timing-cell state of the appended execution agrees with the original
    execution at every index up to its size. -/
theorem ends_append_uarchAt_eq {M : CodeModel} {y : Execution} (hWF : y.WellFormed)
    (tail : List Ev) (j : Nat) (hj : j ≤ y.size) (cell : Nat) :
    (Execution.ofList (evList y ++ tail) (M.initDom p_ends) none).uarchAt j cell =
      y.uarchAt j cell :=
  uarchAt_eq_of_event_eq
    (fun k hk => ofList_append_event_ends hWF tail hk) j hj cell

end Gabbro.Core.Goal.M1.ProbB
