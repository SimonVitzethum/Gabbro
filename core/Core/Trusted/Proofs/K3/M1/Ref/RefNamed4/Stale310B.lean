module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Stale309Text
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The B execution of the stale-answer text (NV:310): sixteen events of context
  `0` — a constant, an ask, the first answer, a take, the payload read, the
  second answer, a second take, and the store of the register that still
  depends on the first answer.
-/

/-- A tick of duration `1` not reading arrival. -/
def tickEv310 : Ev := .tick 0 1 false

/-- A tick of duration `1` reading arrival (a take). -/
def tickTEv310 : Ev := .tick 0 1 true

/-- A touch of timing cell `0` leaving it in state `0`. -/
def touchEv310 : Ev := .touch 0 0 0

/-- The ask of question `7`. -/
def askEv310 : Ev := .ask 0 7

/-- The first answer to question `7`, as a B message: payload `1`. -/
def recvAEv310 : Ev := .recv 0 ⟨7, 0, 1⟩

/-- The second answer to question `7`, as a B message: payload `2`. -/
def recvBEv310 : Ev := .recv 0 ⟨7, 0, 2⟩

/-- The store through the initial handle: value `1` at word `0`, relaxed. -/
def accessEv310 : Ev :=
  .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1

/-- The sixteen events of the stale run over B. -/
def evs310 : List Ev :=
  [tickEv310, touchEv310, askEv310, tickEv310, touchEv310, recvAEv310, tickTEv310,
    touchEv310, tickEv310, touchEv310, recvBEv310, tickTEv310, touchEv310, accessEv310,
    tickEv310, touchEv310]

/-- The stale execution over B. -/
def x310 : Execution := Execution.ofList evs310 (fun _ => 0) none

/-- Every event of the list is one of its sixteen events. -/
theorem evs310_cases {i : Nat} {e : Ev} (h : evs310[i]? = some e) :
    e = tickEv310 ∨ e = touchEv310 ∨ e = askEv310 ∨ e = tickEv310 ∨ e = touchEv310 ∨
    e = recvAEv310 ∨ e = tickTEv310 ∨ e = touchEv310 ∨ e = tickEv310 ∨ e = touchEv310 ∨
    e = recvBEv310 ∨ e = tickTEv310 ∨ e = touchEv310 ∨ e = accessEv310 ∨
    e = tickEv310 ∨ e = touchEv310 := by
  have hm : e ∈ evs310 := List.mem_of_getElem? h
  simp only [evs310, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl rfl))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl rfl)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))

theorem no310_alloc {i c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evs310[i]? = some (.alloc c b s g o l k p du ly)) : False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_crash {i : Nat} (hi : evs310[i]? = some .crash) : False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_fault {i l v : Nat} (hi : evs310[i]? = some (.fault l v)) : False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_noise {i cell w : Nat} (hi : evs310[i]? = some (.noise cell w)) :
    False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_writeBack {i l : Nat} (hi : evs310[i]? = some (.writeBack l)) :
    False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_lockWait {i c l : Nat} (hi : evs310[i]? = some (.lockWait c l)) :
    False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_lockAcquire {i c l r : Nat} (hi : evs310[i]? = some (.lockAcquire c l r)) :
    False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_join {i c c' : Nat} (hi : evs310[i]? = some (.join c c')) : False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_spawn {i c c' d : Nat} (hi : evs310[i]? = some (.spawn c c' d)) :
    False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evs310[i]? = some (.preempt c c' hs)) : False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_switch {i c d : Nat} (hi : evs310[i]? = some (.switchDomain c d)) :
    False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

/-- The only access of the stale execution is its store at index `13`. -/
theorem access310_cases {j : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hj : x310.event j = some (.access h e a d)) :
    j = 13 ∧ e.rf = none ∧ e.kind = .write ∧ e.order = .rlx ∧ e.ctx = 0 ∧ e.value = 1 := by
  have hj16 : j < 16 := (List.getElem_of_getElem? hj).1
  interval_cases j
  · rw [show x310.event 0 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 1 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 2 = some askEv310 from rfl] at hj; cases hj
  · rw [show x310.event 3 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 4 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 5 = some recvAEv310 from rfl] at hj; cases hj
  · rw [show x310.event 6 = some tickTEv310 from rfl] at hj; cases hj
  · rw [show x310.event 7 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 8 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 9 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 10 = some recvBEv310 from rfl] at hj; cases hj
  · rw [show x310.event 11 = some tickTEv310 from rfl] at hj; cases hj
  · rw [show x310.event 12 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 13 = some accessEv310 from rfl] at hj
    injection hj with hh he ha hd
    subst hh; subst he; subst ha; subst hd
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [show x310.event 14 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 15 = some touchEv310 from rfl] at hj; cases hj

end Gabbro.Core.Goal.M1.RefNamed
