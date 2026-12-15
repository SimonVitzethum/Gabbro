module

public import Core.Trusted.Proofs.K3.M1.F1.FamB5.DoneAppendF1B
public import Core.Trusted.Proofs.K3.PG.CtrlRelB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB4

/-!
  Appending to a thread at a family program owing the jump's touch (assignment K3-W1e):
  its touch and the next send, or its touch alone. The `p0` original is
  `Proofs/K3/PG/DoneJumpB.lean`.
  -/

/-- Appending to a thread owing the jump's touch. -/
theorem f1_thread_done_append_jump_ticked {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hdom0 : (M.initDom p) 0 = 0) {h : Hw} {y : Execution}
    (hLforms : ∀ e ∈ evList y, f1BEventForm head lbl ch qlab e)
    (sendMode : Bool) {t : TCtl} {pd : Pending} (ht : f1BInv head lbl ch t)
    (h0 : t.owed = some pd) (hins : pd.ins = .jump head) (htk : pd.ticked = true)
    (hpc : t.pc = head) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧
      (∀ e ∈ tail, f1YEvForm lbl ch qlab e) ∧
      (sendMode = true → ∃ k : Nat, tail[k]? = some (f1SendEv lbl ch)) ∧
      (sendMode = false → ∃ e, tail = [e] ∧ e.ctx = 0 ∧
        (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)) ∧
      (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (evList y ++ tail) (M.initDom p) none) (M.code p) h 0 tu
        (idxList (evList y).length tail) := by
  set touchJ2 : Ev := .touch 0 pd.cell (h.touch (cellFold pd.cell (evList y))
    pd.ins pd.touch) with hTouchJ2def
  by_cases hm : sendMode = true
  · obtain ⟨touchJ2', hthJ, hTouchJ2'⟩ :=
      f1_thread_append_touch_jump (M := M) (p := p) hInstrF hdom0 hLforms ht h0 htk hpc
    have hteq : touchJ2' = touchJ2 := by
      rw [hTouchJ2', hTouchJ2def, hins]
    subst hteq
    refine ⟨t, [touchJ2, f1SendEv lbl ch], Or.inl rfl, ?_, ?_, ?_, ?_, hthJ⟩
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
        simp only [f1SendEv, reduceCtorEq] at hcr
  · have hmfalse : sendMode = false := by
      cases hsm : sendMode with
      | false => rfl
      | true => exact absurd hsm hm
    have huarch0 : (Execution.ofList (evList y ++ [touchJ2]) (M.initDom p) none).uarchAt
          (evList y).length pd.cell = cellFold pd.cell (evList y) :=
      f1_uarchAt_append_take
    have hder : Thread (Execution.ofList (evList y ++ [touchJ2]) (M.initDom p) none)
        (M.code p) h 0 t
        (((evList y).length, .touch 0 pd.cell (h.touch
          ((Execution.ofList (evList y ++ [touchJ2]) (M.initDom p) none).uarchAt
            (evList y).length pd.cell) pd.ins pd.touch)) :: []) :=
      Thread.touch h0 htk (Thread.done _)
    have hevEq : (((evList y).length, .touch 0 pd.cell (h.touch
          ((Execution.ofList (evList y ++ [touchJ2]) (M.initDom p) none).uarchAt
            (evList y).length pd.cell) pd.ins pd.touch)) :: []) =
        idxList (evList y).length [touchJ2] := by
      show (((evList y).length, .touch 0 pd.cell (h.touch
          ((Execution.ofList (evList y ++ [touchJ2]) (M.initDom p) none).uarchAt
            (evList y).length pd.cell) pd.ins pd.touch)) :: []) =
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
      · exact ⟨pd.cell, h.touch (cellFold pd.cell (evList y)) pd.ins pd.touch,
          by rw [hTouchJ2def]⟩
    · intro e he hcr
      simp only [List.mem_singleton] at he
      subst he
      rw [hTouchJ2def] at hcr
      simp only [reduceCtorEq] at hcr

end Gabbro.Core.Goal.M1.FamB5
