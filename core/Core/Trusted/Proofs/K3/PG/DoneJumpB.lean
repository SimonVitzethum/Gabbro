module

public import Core.Trusted.Proofs.K3.PG.DoneB
public import Core.Trusted.Proofs.K3.PG.CtrlRelB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Appending to a thread of `p0` owing the jump's touch (assignment K3-PG): its touch and the
  next send, or its touch alone.
-/

/-- Appending to a thread owing the jump's touch. -/
theorem thread_done_append_jump_ticked {h : Hw} (hrows : M0.rowsHold p0 h)
    (hcpu : h.cpuFaults = false) {y : Execution} (hyE : M0.execsB p0 h y)
    (sendMode : Bool) {t : TCtl} {p : Pending} (ht : BInvD h t) (h0 : t.owed = some p)
    (hins : p.ins = Instr.jump 0) (htk : p.ticked = true) (hpc : t.pc = 0) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧
      (∀ e ∈ tail, YEvForm e) ∧
      (sendMode = true → ∃ k : Nat, tail[k]? = some sendEvN) ∧
      (sendMode = false → ∃ e, tail = [e] ∧ e.ctx = 0 ∧
        (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)) ∧
      (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (evList y ++ tail) (M0.initDom p0) none) (M0.code p0) h 0 tu
        (idxList (evList y).length tail) := by
  have hLforms : ∀ e ∈ evList y, BEventForm e := bform_evList hrows hyE
  set touchJ2 : Ev := .touch 0 p.cell (h.touch (cellFold p.cell (evList y))
    p.ins p.touch) with hTouchJ2def
  by_cases hm : sendMode = true
  · obtain ⟨touchJ2', hthJ, hTouchJ2'⟩ :=
      thread_append_touch_jump (hw := h) hLforms ht.1 h0 htk hpc
    have hteq : touchJ2' = touchJ2 := by
      rw [hTouchJ2', hTouchJ2def, hins]
    subst hteq
    refine ⟨t, [touchJ2, sendEvN], Or.inl rfl, ?_, ?_, ?_, ?_, hthJ⟩
    · intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [hTouchJ2def]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · exact Or.inl rfl
    · intro _
      exact ⟨1, rfl⟩
    · intro hfalse
      rw [hm] at hfalse
      cases hfalse
    · intro e he hcr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with h1 | h1
      · rw [h1, hTouchJ2def] at hcr
        simp only [reduceCtorEq] at hcr
      · rw [h1] at hcr
        simp only [sendEvN, reduceCtorEq] at hcr
  · have hmfalse : sendMode = false := by
      cases hsm : sendMode with
      | false => rfl
      | true => exact absurd hsm hm
    have huarch0 : (Execution.ofList (evList y ++ [touchJ2]) (M0.initDom p0) none).uarchAt
          (evList y).length p.cell = cellFold p.cell (evList y) := uarchAt_append_take
    have hder : Thread (Execution.ofList (evList y ++ [touchJ2]) (M0.initDom p0) none)
        (M0.code p0) h 0 t
        (((evList y).length, .touch 0 p.cell (h.touch
          ((Execution.ofList (evList y ++ [touchJ2]) (M0.initDom p0) none).uarchAt
            (evList y).length p.cell) p.ins p.touch)) :: []) :=
      Thread.touch h0 htk (Thread.done _)
    have hevEq : (((evList y).length, .touch 0 p.cell (h.touch
          ((Execution.ofList (evList y ++ [touchJ2]) (M0.initDom p0) none).uarchAt
            (evList y).length p.cell) p.ins p.touch)) :: []) =
        idxList (evList y).length [touchJ2] := by
      show (((evList y).length, .touch 0 p.cell (h.touch
          ((Execution.ofList (evList y ++ [touchJ2]) (M0.initDom p0) none).uarchAt
            (evList y).length p.cell) p.ins p.touch)) :: []) =
        (((evList y).length, touchJ2) :: [])
      rw [huarch0, hTouchJ2def]
    rw [hevEq] at hder
    refine ⟨t, [touchJ2], Or.inl rfl, ?_, ?_, ?_, ?_, hder⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      rw [hTouchJ2def]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · intro htrue
      rw [hmfalse] at htrue
      cases htrue
    · intro _
      refine ⟨touchJ2, rfl, ?_, Or.inr ?_⟩
      · rfl
      · exact ⟨p.cell, h.touch (cellFold p.cell (evList y)) p.ins p.touch,
          by rw [hTouchJ2def]⟩
    · intro e he hcr
      simp only [List.mem_singleton] at he
      subst he
      rw [hTouchJ2def] at hcr
      simp only [reduceCtorEq] at hcr

end Gabbro.Core.Goal
