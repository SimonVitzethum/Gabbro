module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB19
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuter (NV:230) on a new lock text: acquire lock `0` at rank
  `1`, release it, acquire it again at rank `2` (`LockRanked`, index
  `31`). Each acquisition is preceded by its wait, and the release
  stands between them in program order.
-/

/-- The body of the lock-ranked refuter: lock `0` at rank `1`, unlock
    `0`, lock `0` at rank `2`. -/
def rB9S : List Stmt := [.lock 0 1, .unlock 0, .lock 0 2, .stop]

/-- The lock-ranked refuter text. -/
def rB9 : String := printTextOf [] rB9S

theorem rB9_ne : ([] : List DeclLine).length + rB9S.length ≠ 0 := by
  simp only [rB9S, List.length_cons, List.length_nil]; omega

theorem rB9_textOk : ∀ s ∈ rB9S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_lock
  · have h3 := List.mem_cons.mp h
    rcases h3 with h | h
    · subst h
      exact stmtTextOk_unlock
    · have h4 := List.mem_cons.mp h
      rcases h4 with rfl | h4
      · exact stmtTextOk_lock
      · have hStop := List.mem_singleton.mp h4
        subst hStop
        exact stmtTextOk_stop

theorem rB9_wellFormed : WellFormedText rB9 :=
  wellFormed_printNil rB9_textOk rB9_ne (by rfl) (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    have h2 := List.mem_cons.mp hs
    rcases h2 with h | h
    · subst h
      rcases hst with h | ⟨r, h⟩ <;> cases h
    · have h3 := List.mem_cons.mp h
      rcases h3 with h | h
      · subst h
        rcases hst with h | ⟨r, h⟩ <;> cases h
      · have h4 := List.mem_cons.mp h
        rcases h4 with rfl | h4
        · rcases hst with h | ⟨r, h⟩ <;> cases h
        · have hStop := List.mem_singleton.mp h4
          subst hStop
          rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- The lock-wait event of the lock-ranked refuter. -/
def lockWaitEvB9 : Ev := .lockWait 0 0

/-- The first lock-acquire event: lock `0` at rank `1`. -/
def lockAcq1EvB9 : Ev := .lockAcquire 0 0 1

/-- The lock-release event of the lock-ranked refuter. -/
def lockRelEvB9 : Ev := .lockRelease 0 0

/-- The second lock-acquire event: lock `0` at rank `2`. -/
def lockAcq2EvB9 : Ev := .lockAcquire 0 0 2

/-- The events of the lock-ranked refuter: wait, acquisition, release
    and a second wait and acquisition, each with tick and touch. -/
def evsLockB9 : List Ev :=
  [lockWaitEvB9, tickEvN, touchEvN, lockAcq1EvB9, tickEvN, touchEvN, lockRelEvB9,
    tickEvN, touchEvN, lockWaitEvB9, tickEvN, touchEvN, lockAcq2EvB9, tickEvN, touchEvN]

/-- The execution of `rB9`. -/
def xLockB9 : Execution := Execution.ofList evsLockB9 (fun _ => 0) none

/-- Every event of the lock-ranked list, with its index. -/
theorem evsLockB9_cases {i : Nat} {e : Ev} (h : evsLockB9[i]? = some e) :
    (i = 0 ∧ e = lockWaitEvB9) ∨ (i = 1 ∧ e = tickEvN) ∨ (i = 2 ∧ e = touchEvN) ∨
      (i = 3 ∧ e = lockAcq1EvB9) ∨ (i = 4 ∧ e = tickEvN) ∨ (i = 5 ∧ e = touchEvN) ∨
      (i = 6 ∧ e = lockRelEvB9) ∨ (i = 7 ∧ e = tickEvN) ∨ (i = 8 ∧ e = touchEvN) ∨
      (i = 9 ∧ e = lockWaitEvB9) ∨ (i = 10 ∧ e = tickEvN) ∨ (i = 11 ∧ e = touchEvN) ∨
      (i = 12 ∧ e = lockAcq2EvB9) ∨ (i = 13 ∧ e = tickEvN) ∨
      (i = 14 ∧ e = touchEvN) := by
  have hi : i < 15 := (List.getElem_of_getElem? h).1
  interval_cases i <;>
    simp only [evsLockB9, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h <;>
    first
      | exact Or.inl ⟨rfl, h.symm⟩
      | exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h.symm⟩)))))))))))))


end Gabbro.Core.Goal.M1.RefAB3
