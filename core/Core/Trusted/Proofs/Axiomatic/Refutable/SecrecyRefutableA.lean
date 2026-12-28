module

public import Core.Trusted.Runs.Flow
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The outside answer of the two-context witness below: question `7`, label `8`, payload `42`. -/
def witMsg : Msg := ⟨7, 8, 42⟩

/-- The handle the outside party grants in the witness. -/
def witHandle : Cap := ⟨4096, 0, true⟩

/-- The witness code: `pick` handle register `0` by index register `1`, then `store` through it. -/
def witCode : Code := ⟨fun pc => match pc with
  | 0 => some (.pick 0 1)
  | 1 => some (.store 0 2 3 .rlx 0 0 none)
  | _ => none, fun _ => 0⟩

/-- The reference states of the witness: empty, after the outside answer arrives, after the grant. -/
def witRef0 : State := State.empty (fun _ => 0) none
def witRef1 : State := { witRef0 with received := [(1, witMsg)] }
def witRef2 : State := { witRef1 with held := fun c => if c = 0 then [witHandle] else [] }

/-- The witness controls before the pick: every context at its entry. -/
def witCtl0 : Ctx → Ctl := fun c => Ctl.init witCode c

/-- The witness states `u₀` (start), `u₁` (answer received), `u₂` (grant done). -/
def witU0 : CSys := ⟨witRef0, witCtl0, fun _ => 0, []⟩
def witU1 : CSys := ⟨witRef1, witCtl0, fun _ => 0, []⟩
def witU2 : CSys := ⟨witRef2, witCtl0, fun _ => 0, []⟩

/-- After the pick: context `0` at the store, holding the granted handle in register `0`. -/
def witCtl3 : Ctx → Ctl := fun c => if c = 0 then
  { witCtl0 0 with pc := 1, cap := fun r => if r = 0 then witHandle else noCap } else witCtl0 c

/-- After the store: context `0` past it. -/
def witCtl4 : Ctx → Ctl := fun c => if c = 0 then
  { witCtl0 0 with pc := 2, cap := fun r => if r = 0 then witHandle else noCap } else witCtl0 c

def witU3 : CSys := ⟨witRef2, witCtl3, fun _ => 0, []⟩
def witU4 : CSys := ⟨witRef2, witCtl4, fun _ => 0, []⟩

/-- The witness steps: outside receive, outside grant (shape `8`), pick, store. -/
def witEv1 : CEv := .env (.recv 1 witMsg)
def witEv2 : CEv := .env (.grant 1 0 witHandle none 8)
def witEv3 : CEv := .act 0 none false 0 0 0 false

/-- The witness step relation: the four transitions above, in order, and no others. -/
def witStep : CSys → Option CEv → CSys → Prop := fun u e u' =>
  (u = witU0 ∧ e = some witEv1 ∧ u' = witU1) ∨ (u = witU1 ∧ e = some witEv2 ∧ u' = witU2) ∨
  (u = witU2 ∧ e = some witEv3 ∧ u' = witU3) ∨ (u = witU3 ∧ e = some witEv3 ∧ u' = witU4)

/-- In the witness, context `1` is the outside party. -/
def witOutside : Ctx → Bool := fun c => decide (c = 1)

/-- The witness states are pairwise distinct where the trace characterisation needs it. -/
theorem witU0_ne_U1 : witU0 ≠ witU1 := by
  intro h
  have h2 := congrArg (fun u : CSys => u.ref.received) h
  change ([] : List (Ctx × Msg)) = [(1, witMsg)] at h2
  cases h2

theorem witU0_ne_U2 : witU0 ≠ witU2 := by
  intro h
  have h2 := congrArg (fun u : CSys => u.ref.received) h
  change ([] : List (Ctx × Msg)) = [(1, witMsg)] at h2
  cases h2

theorem witU1_ne_U2 : witU1 ≠ witU2 := by
  intro h
  have h2 := congrArg (fun u : CSys => u.ref.held 0) h
  change ([] : List Cap) = [witHandle] at h2
  cases h2

theorem witU2_ne_U3 : witU2 ≠ witU3 := by
  intro h
  have h2 := congrArg (fun u : CSys => (u.ctl 0).pc) h
  change (0 : Nat) = 1 at h2
  cases h2

theorem witU3_ne_U4 : witU3 ≠ witU4 := by
  intro h
  have h2 := congrArg (fun u : CSys => (u.ctl 0).pc) h
  change (1 : Nat) = 2 at h2
  cases h2

theorem witU0_ne_U3 : witU0 ≠ witU3 := by
  intro h
  have h2 := congrArg (fun u : CSys => u.ref.received) h
  change ([] : List (Ctx × Msg)) = [(1, witMsg)] at h2
  cases h2

theorem witU1_ne_U3 : witU1 ≠ witU3 := by
  intro h
  have h2 := congrArg (fun u : CSys => (u.ctl 0).pc) h
  change (0 : Nat) = 1 at h2
  cases h2

theorem witU2_ne_U4 : witU2 ≠ witU4 := by
  intro h
  have h2 := congrArg (fun u : CSys => (u.ctl 0).pc) h
  change (0 : Nat) = 2 at h2
  cases h2

theorem witU0_ne_U4 : witU0 ≠ witU4 := by
  intro h
  have h2 := congrArg (fun u : CSys => u.ref.received) h
  change ([] : List (Ctx × Msg)) = [(1, witMsg)] at h2
  cases h2

theorem witU1_ne_U4 : witU1 ≠ witU4 := by
  intro h
  have h2 := congrArg (fun u : CSys => (u.ctl 0).pc) h
  change (0 : Nat) = 2 at h2
  cases h2

/-- Traces of the witness from `witU1`: the remaining three transitions, in order, and no others. -/
theorem witTraceFrom1 {tr : List (Option CEv × CSys)} (h : Trace witStep witU1 tr) :
    tr = [] ∨ tr = [(some witEv2, witU2)] ∨
      tr = [(some witEv2, witU2), (some witEv3, witU3)] ∨
      tr = [(some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)] := by
  cases h with
  | nil => exact Or.inl rfl
  | cons hstep htail =>
    rcases hstep with ⟨hu, -, -⟩ | ⟨-, he, hu⟩ | ⟨hu, -, -⟩ | ⟨hu, -, -⟩
    · exact absurd hu.symm witU0_ne_U1
    · subst hu
      subst he
      cases htail with
      | nil => exact Or.inr (Or.inl rfl)
      | cons hstep2 htail2 =>
        rcases hstep2 with ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨-, he, hu⟩ | ⟨hu, -, -⟩
        · exact absurd hu.symm witU0_ne_U2
        · exact absurd hu.symm witU1_ne_U2
        · subst hu
          subst he
          cases htail2 with
          | nil => exact Or.inr (Or.inr (Or.inl rfl))
          | cons hstep3 htail3 =>
            rcases hstep3 with ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨-, he, hu⟩
            · exact absurd hu.symm witU0_ne_U3
            · exact absurd hu.symm witU1_ne_U3
            · exact absurd hu.symm witU2_ne_U3
            · subst hu
              subst he
              cases htail3 with
              | nil => exact Or.inr (Or.inr (Or.inr rfl))
              | cons hstep4 _ =>
                rcases hstep4 with ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨hu, -, -⟩
                · exact absurd hu.symm witU0_ne_U4
                · exact absurd hu.symm witU1_ne_U4
                · exact absurd hu.symm witU2_ne_U4
                · exact absurd hu.symm witU3_ne_U4
        · exact absurd hu.symm (Ne.symm witU2_ne_U3)
    · exact absurd hu.symm (Ne.symm witU1_ne_U2)
    · exact absurd hu.symm (Ne.symm witU1_ne_U3)

/-- Traces of the witness from `witU0`: the four transitions in order, and no others. -/
theorem witTraceFrom0 {tr : List (Option CEv × CSys)} (h : Trace witStep witU0 tr) :
    tr = [] ∨ tr = [(some witEv1, witU1)] ∨ tr = [(some witEv1, witU1), (some witEv2, witU2)] ∨
      tr = [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] ∨
      tr = [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)] := by
  cases h with
  | nil => exact Or.inl rfl
  | cons hstep htail =>
    rcases hstep with ⟨-, he, hu⟩ | ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨hu, -, -⟩
    · subst hu
      subst he
      rcases witTraceFrom1 htail with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact absurd hu witU0_ne_U1
    · exact absurd hu witU0_ne_U2
    · exact absurd hu witU0_ne_U3

/-- The current-answers leg over A, satisfiable by the concrete two-context witness: the outside
    party `1` receives an answer and grants a handle (shape `8`); context `0` picks it and stores
    through it. The store's only answer dependence is that outside answer, tagged with its receiving
    context `1` and receipt index `0`, current at `1` as its newest received answer for its question. -/
theorem answersCurrent_erfuellbar :
    ∃ (step : CSys → Option CEv → CSys → Prop) (code : Code) (u₀ : CSys) (decl : Decl),
      AnswersCurrent step code u₀ decl :=
  ⟨witStep, witCode, witU0, { Decl.ofText "" with outside := witOutside }, by
    intro tr htr k c r v d cell w rd ins hact hins
    rcases witTraceFrom0 htr with rfl | rfl | rfl | rfl | rfl
    · simp only [List.getElem?_nil, Option.map_none] at hact
      cases hact
    · have hk : k < 1 := by
        by_contra hc
        push_neg at hc
        have hnone : ([(some witEv1, witU1)] : List (Option CEv × CSys))[k]? = none :=
          List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
        rw [hnone] at hact
        cases hact
      interval_cases k
      simp only [witEv1, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hact
      cases hact
    · have hk : k < 2 := by
        by_contra hc
        push_neg at hc
        have hnone :
            ([(some witEv1, witU1), (some witEv2, witU2)] : List (Option CEv × CSys))[k]? = none :=
          List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
        rw [hnone] at hact
        cases hact
      interval_cases k
      · simp only [witEv1, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hact
        cases hact
      · simp only [witEv2, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hact
        cases hact
    · have hk : k < 3 := by
        by_contra hc
        push_neg at hc
        have hnone :
            ([(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] :
              List (Option CEv × CSys))[k]? = none :=
          List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
        rw [hnone] at hact
        cases hact
      interval_cases k
      · simp only [witEv1, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hact
        cases hact
      · simp only [witEv2, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hact
        cases hact
      · simp only [witEv3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hact
        cases hact
        have hins2 : ins = .pick 0 1 := by
          have h2 : witCode.instr ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] 2).ctl 0).pc =
              some (.pick 0 1) := rfl
          exact (Option.some.inj (h2.symm.trans hins)).symm
        subst hins2
        intro m hm
        have hdeps : ((shadowOf witCode witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] 2 0).at
            ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] 2).ctl 0).pc).deps
            (.pick 0 1) (fun rr => msgAnsOf ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] 2).ref)
              (crashEpoch [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] 2) 0
              ((preState witU0 [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] 2).ctl 0) rr) =
            ([] : List Ans) := rfl
        rw [hdeps] at hm
        cases hm
    · have hk : k < 4 := by
        by_contra hc
        push_neg at hc
        have hnone :
            ([(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)] :
              List (Option CEv × CSys))[k]? = none :=
          List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
        rw [hnone] at hact
        cases hact
      interval_cases k
      · simp only [witEv1, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hact
        cases hact
      · simp only [witEv2, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hact
        cases hact
      · simp only [witEv3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hact
        cases hact
        have hins2 : ins = .pick 0 1 := by
          have h2 : witCode.instr ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              2).ctl 0).pc = some (.pick 0 1) := rfl
          exact (Option.some.inj (h2.symm.trans hins)).symm
        subst hins2
        intro m hm
        have hdeps : ((shadowOf witCode witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              2 0).at ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              2).ctl 0).pc).deps (.pick 0 1) (fun rr => msgAnsOf ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              2).ref) (crashEpoch
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)] 2) 0
              ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              2).ctl 0) rr) = ([] : List Ans) := rfl
        rw [hdeps] at hm
        cases hm
      · simp only [witEv3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hact
        cases hact
        have hins2 : ins = .store 0 2 3 .rlx 0 0 none := by
          have h2 : witCode.instr ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              3).ctl 0).pc = some (.store 0 2 3 .rlx 0 0 none) := rfl
          exact (Option.some.inj (h2.symm.trans hins)).symm
        subst hins2
        intro m hm
        have hdeps : ((shadowOf witCode witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              3 0).at ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              3).ctl 0).pc).deps (.store 0 2 3 .rlx 0 0 none) (fun rr => msgAnsOf ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              3).ref) (crashEpoch
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)] 3) 0
              ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              3).ctl 0) rr) = [Ans.receipt 1 0 0 witMsg] := rfl
        rw [hdeps] at hm
        have hm2 : m = Ans.receipt 1 0 0 witMsg := List.mem_singleton.mp hm
        subst hm2
        refine Or.inr (Or.inl ?_)
        show takenBy witOutside witCode witU0
          [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
          3 (Ans.receipt 1 0 0 witMsg) = some (Ans.receipt 1 0 0 witMsg)
        rfl⟩


end Gabbro.Core.Axiomatic
