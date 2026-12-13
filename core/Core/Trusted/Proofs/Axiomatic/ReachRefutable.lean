module

public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Code.ProbRefutable

/-
  The legs of reach and of masked faults are not degenerate: a context whose reach has no channel and that
  sends breaks reach in A and in B, and a set whose only execution has a fault does not mask it.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Declarations in which context `0` has an empty reach. -/
def noReachDecl : Decl := { probDecl [] with reach := fun _ => some ([], []) }

/-- A send of a context with an empty reach breaks reach in A. -/
theorem reachKept_refutable :
    ¬ ReachKept noReachDecl (State.empty fun _ => 0) [.send 0 ⟨0, 0, 0⟩ 0 false none] := by
  intro h
  have h0 := h 0 _ List.getElem?_cons_zero ([], []) rfl
  cases h0

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A send of a context with an empty reach breaks reach in B. -/
theorem execution_reachKept_refutable :
    ¬ (Execution.ofList [.send 0 ⟨0, 0, 0⟩ 0 false none] fun _ => 0).ReachKept (fun _ => some ([], []))
      fun _ => false := by
  intro h
  have h0 := h 0 _ List.getElem?_cons_zero ([], []) rfl
  cases h0

/-- The execution whose only event is a fault of the memory. -/
def faultOnly : Execution := Execution.ofList [.fault 0 1] fun _ => 0

/-- Masking can fail: in the set whose only execution has a fault, no fault-free execution exists. -/
theorem faultsMasked_refutable : ¬ FaultsMasked (fun x => x = faultOnly) (fun _ => false) 1 none := by
  intro h
  have hk : faultOnly.FaultsAtMost 1 := by
    refine ⟨[0], Nat.le_refl _, fun i l v hi => ?_⟩
    cases i with
    | zero =>
      change [Ev.fault 0 1][0]? = some _ at hi
      rw [List.getElem?_cons_zero] at hi
      cases hi
      exact List.mem_singleton_self _
    | succ i =>
      change [Ev.fault 0 1][i + 1]? = some _ at hi
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
      cases hi
  obtain ⟨y, hy, hnf, _⟩ := h.2 faultOnly rfl hk
  subst hy
  exact hnf 0 0 1 List.getElem?_cons_zero

/-- The empty execution. -/
def noEventExec : Execution := ⟨0, fun _ => none, fun _ _ => False, fun _ _ => False, fun _ => 0, none⟩

/-- The widened `FaultsMasked` (authority and control effects compared before a detection, and the grants,
    shares and creations of outside parties fixed in `envUpTo`) is satisfiable with a bound of one fault and
    a genuinely faulty candidate: on the two-element set of the execution whose only event is a fault of the
    memory and the empty execution, the faulty execution is masked by the empty one (a memory fault is no
    event of `envUpTo` and carries no effect or course of any context, since it is the hardware's), and the
    empty execution masks itself. -/
theorem FaultsMasked_erfuellbar :
    FaultsMasked (fun x => x = faultOnly ∨ x = noEventExec) (fun _ => false) 1 none := by
  have hclean : ∀ i l v, noEventExec.event i ≠ some (.fault l v) := fun i l v hi => by cases hi
  have hnil : ∀ c es es', noEventExec.BeforeDetection Ev.untimed c none es →
      noEventExec.ThreadIs Ev.untimed c es' → es = [] ∧ es' = [] := by
    intro c es es' hbd hti
    constructor
    · obtain ⟨is, _, his, hmap⟩ := hbd
      cases is with
      | nil =>
        cases es with
        | nil => rfl
        | cons e es => cases hmap
      | cons a tl =>
        have ha := (his a).mp List.mem_cons_self
        obtain ⟨e, he, -⟩ := ha
        cases he
    · obtain ⟨is, _, his, hmap⟩ := hti
      cases is with
      | nil =>
        cases es' with
        | nil => rfl
        | cons e es' => cases hmap
      | cons a tl =>
        have ha := (his a).mp List.mem_cons_self
        obtain ⟨e, he, -⟩ := ha
        cases he
  refine ⟨?_, ?_⟩
  · intro pt hp
    cases hp
  · intro x hx _
    rcases hx with rfl | rfl
    · refine ⟨noEventExec, Or.inr rfl, hclean, ?_, ?_⟩
      · have hd : faultOnly.lastDetection none = none := rfl
        rw [hd]
        show noEventExec.envUpTo (fun _ => false) none = faultOnly.envUpTo (fun _ => false) none
        rfl
      · intro c es es' hbd hti
        have hes : es = [] := by
          obtain ⟨is, _, his, hmap⟩ := hbd
          cases is with
          | nil =>
            cases es with
            | nil => rfl
            | cons e es => cases hmap
          | cons a tl =>
            have ha := (his a).mp List.mem_cons_self
            obtain ⟨e, he, hctx, hof, -⟩ := ha
            cases a with
            | zero =>
              change [Ev.fault 0 1][0]? = some e at he
              rw [List.getElem?_cons_zero] at he
              cases he
              cases hof
            | succ a =>
              change [Ev.fault 0 1][a + 1]? = some _ at he
              rw [List.getElem?_cons_succ, List.getElem?_nil] at he
              cases he
        have hes' : es' = [] := by
          obtain ⟨is, _, his, hmap⟩ := hti
          cases is with
          | nil =>
            cases es' with
            | nil => rfl
            | cons e es' => cases hmap
          | cons a tl =>
            have ha := (his a).mp List.mem_cons_self
            obtain ⟨e, he, -⟩ := ha
            cases he
        subst hes
        subst hes'
        refine ⟨⟨[], rfl⟩, fun _ => rfl⟩
    · refine ⟨noEventExec, Or.inr rfl, hclean, ?_, ?_⟩
      · have hd : noEventExec.lastDetection none = none := rfl
        rw [hd]
        show noEventExec.envUpTo (fun _ => false) none = noEventExec.envUpTo (fun _ => false) none
        rfl
      · intro c es es' hbd hti
        obtain ⟨hes, hes'⟩ := hnil c es es' hbd hti
        subst hes
        subst hes'
        refine ⟨⟨[], rfl⟩, fun _ => rfl⟩

end Gabbro.Core.Axiomatic
