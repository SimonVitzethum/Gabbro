module

public import Core.Trusted.Proofs.K3.M1.Inout4.DoneNoneB
public import Core.Trusted.Proofs.K3.PG.CtrlRelB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB4

/-!
  Appending the next events to a finished thread at the ask-once family over B
  (assignment K3-W2b r4): from the control a thread of context `0` has reached
  (kept in `InoutBInv`), either the events to its next send or its next single event
  extend it in the execution built by appending to the event list of the original
  execution. An unticked owed instruction is charged to the timing-cell state the
  appended list has reached, recorded by `CtrlRel`.
-/

/-- Appending to a finished thread at the ask-once family. -/
theorem inout_thread_done_append {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {hw : Hw} (hrows : M.rowsHold txt hw)
    {y : Execution} (hyE : M.execsB txt hw y) (sendMode : Bool) {t : TCtl}
    (ht : InoutBInv base t) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧
      (∀ e ∈ tail, YEvFormInout e) ∧
      (sendMode = true → ∃ (k : Nat) (v : Nat),
        tail[k]? = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) ∧ v < 2 ^ 64) ∧
      (sendMode = false → ∃ e, tail = [e] ∧ e.ctx = 0 ∧
        (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)) ∧
      (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none)
        (M.code txt) hw 0 tu (idxList (evList y).length tail) := by
  have hL : ∀ e ∈ evList y, BEventFormInout base e := by
    intro e he
    obtain ⟨i, -, hi⟩ := mem_evList hyE.1.1 he
    exact b_class_inout F hrows hyE i e hi
  rcases ht.2.1 with ⟨h0, -⟩ | ⟨p, h0owed, -⟩
  · obtain ⟨tail, hforms, hsend, hhead, hnoc, hth⟩ :=
      thread_done_none_inout F hL sendMode ht h0
    exact ⟨t, tail, Or.inl rfl, hforms, hsend, hhead, hnoc, hth⟩
  · have ht2 : InoutBInv base { t with owed := none } :=
      bInv_touch_inout ht h0owed
    cases hptk : p.ticked with
    | false =>
      by_cases hm : sendMode = true
      · set tickE := tickEvOf hw p (evList y) with htickEdef
        set touchE := touchEvOf hw p (evList y) with htouchEdef
        have htickForm : YEvFormInout tickE := yForm_tickEvOf
        have htouchForm : YEvFormInout touchE := yForm_touchEvOf
        have hL1 : ∀ e ∈ evList y ++ [tickE, touchE], BEventFormInout base e := by
          intro e he
          rcases List.mem_append.mp he with h | h
          · exact hL e h
          · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
              or_false] at h
            rcases h with rfl | rfl
            · exact yFormInout_to_bform htickForm
            · exact yFormInout_to_bform htouchForm
        obtain ⟨tail1, hforms1, hsend1, -, hnoc1, hth1⟩ :=
          thread_done_none_inout F hL1 true ht2 rfl
        have hlist : (evList y ++ [tickE, touchE]) ++ tail1 =
            evList y ++ (tickE :: touchE :: tail1) := List.append_assoc _ _ _
        have hlen : (evList y ++ [tickE, touchE]).length = (evList y).length + 2 := by
          simp only [List.length_append, List.length_cons, List.length_nil]
        rw [hlist, hlen] at hth1
        have hwrap := thread_tick_touch_inout (t := t) (p := p) h0owed hptk hth1
        have hforms : ∀ e ∈ tickE :: touchE :: tail1, YEvFormInout e := by
          intro e he
          rcases List.mem_cons.mp he with rfl | h
          · exact htickForm
          · rcases List.mem_cons.mp h with rfl | h
            · exact htouchForm
            · exact hforms1 e h
        have hmfalse : ¬ sendMode = false := by
          rw [hm]
          intro hf
          cases hf
        have hrel : CtrlRel t
            ({ t with owed := some { p with w := cellFold p.cell (evList y) } } : TCtl) :=
          Or.inr ⟨p, { p with w := cellFold p.cell (evList y) }, h0owed, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, fun ht' => by
              rw [hptk] at ht'
              cases ht'⟩
        refine ⟨{ t with owed := some { p with w := cellFold p.cell (evList y) } },
          tickE :: touchE :: tail1, hrel, hforms, ?_, ?_, ?_, hwrap⟩
        · intro _
          obtain ⟨k, v, hk, hv⟩ := hsend1 rfl
          refine ⟨k + 2, v, ?_, hv⟩
          have hget : (tickE :: touchE :: tail1)[k + 2]? = tail1[k]? := by
            simp only [List.getElem?_cons_succ]
          rw [hget]
          exact hk
        · intro hf
          exact (hmfalse hf).elim
        · intro e he hcr
          rcases List.mem_cons.mp he with rfl | h
          · rcases htickForm with h1 | ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ |
              ⟨cell, w2, h1⟩ <;> rw [hcr] at h1 <;> cases h1
          · rcases List.mem_cons.mp h with rfl | h
            · rcases htouchForm with h1 | ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ |
                ⟨cell, w2, h1⟩ <;> rw [hcr] at h1 <;> cases h1
            · exact hnoc1 e h hcr
      · have hmfalse : sendMode = false := by
          cases hsm : sendMode with
          | false => rfl
          | true => exact absurd hsm hm
        set tickE := tickEvOf hw p (evList y) with htickEdef
        have htickForm : YEvFormInout tickE := yForm_tickEvOf
        have hwrap := thread_tick_inout (code := M.code txt) (hw := hw)
          (dom := M.initDom txt) (L := evList y) (t := t) (p := p) h0owed hptk
        have hrel : CtrlRel t
            ({ t with owed := some { p with w := cellFold p.cell (evList y) } } : TCtl) :=
          Or.inr ⟨p, { p with w := cellFold p.cell (evList y) }, h0owed, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, fun ht' => by
              rw [hptk] at ht'
              cases ht'⟩
        refine ⟨{ t with owed := some { p with w := cellFold p.cell (evList y) } },
          [tickE], hrel, ?_, ?_, ?_, ?_, hwrap⟩
        · intro e he
          simp only [List.mem_singleton] at he
          subst he
          exact htickForm
        · intro htrue
          rw [hmfalse] at htrue
          cases htrue
        · intro _
          refine ⟨tickE, rfl, rfl, Or.inl rfl⟩
        · intro e he hcr
          simp only [List.mem_singleton] at he
          subst he
          rcases htickForm with h1 | ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ |
            ⟨cell, w2, h1⟩ <;> rw [hcr] at h1 <;> cases h1
    | true =>
      by_cases hm : sendMode = true
      · set touchE := touchEvOf hw p (evList y) with htouchEdef
        have htouchForm : YEvFormInout touchE := yForm_touchEvOf
        have hL1 : ∀ e ∈ evList y ++ [touchE], BEventFormInout base e := by
          intro e he
          rcases List.mem_append.mp he with h | h
          · exact hL e h
          · simp only [List.mem_singleton] at h
            subst h
            exact yFormInout_to_bform htouchForm
        obtain ⟨tail1, hforms1, hsend1, -, hnoc1, hth1⟩ :=
          thread_done_none_inout F hL1 true ht2 rfl
        have hlist : (evList y ++ [touchE]) ++ tail1 =
            evList y ++ (touchE :: tail1) := List.append_assoc _ _ _
        have hlen : (evList y ++ [touchE]).length = (evList y).length + 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil]
        rw [hlist, hlen] at hth1
        have hu0 : (Execution.ofList (evList y ++ (touchE :: tail1))
            (M.initDom txt) none).uarchAt (evList y).length p.cell =
            cellFold p.cell (evList y) := f1_uarchAt_append_take
        have hderTouch : Thread (Execution.ofList (evList y ++ (touchE :: tail1))
            (M.initDom txt) none) (M.code txt) hw 0 t
            (((evList y).length, touchE) :: idxList ((evList y).length + 1) tail1) := by
          have h := Thread.touch (x := Execution.ofList
              (evList y ++ (touchE :: tail1)) (M.initDom txt) none)
            (code := M.code txt) (hw := hw) (c := 0) (i := (evList y).length)
            (t := t) (p := p) h0owed hptk hth1
          rwa [hu0] at h
        have hmfalse : ¬ sendMode = false := by
          rw [hm]
          intro hf
          cases hf
        refine ⟨t, touchE :: tail1, Or.inl rfl, ?_, ?_, ?_, ?_, hderTouch⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | h
          · exact htouchForm
          · exact hforms1 e h
        · intro _
          obtain ⟨k, v, hk, hv⟩ := hsend1 rfl
          refine ⟨k + 1, v, ?_, hv⟩
          have hget : (touchE :: tail1)[k + 1]? = tail1[k]? := by
            simp only [List.getElem?_cons_succ]
          rw [hget]
          exact hk
        · intro hf
          exact (hmfalse hf).elim
        · intro e he hcr
          rcases List.mem_cons.mp he with rfl | h
          · rcases htouchForm with h1 | ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ |
              ⟨cell, w2, h1⟩ <;> rw [hcr] at h1 <;> cases h1
          · exact hnoc1 e h hcr
      · have hmfalse : sendMode = false := by
          cases hsm : sendMode with
          | false => rfl
          | true => exact absurd hsm hm
        set touchE := touchEvOf hw p (evList y) with htouchEdef
        have htouchForm : YEvFormInout touchE := yForm_touchEvOf
        have hwrap := thread_touch_inout (code := M.code txt) (hw := hw)
          (dom := M.initDom txt) (L := evList y) (t := t) (p := p) h0owed hptk
        refine ⟨t, [touchE], Or.inl rfl, ?_, ?_, ?_, ?_, hwrap⟩
        · intro e he
          simp only [List.mem_singleton] at he
          subst he
          exact htouchForm
        · intro htrue
          rw [hmfalse] at htrue
          cases htrue
        · intro _
          refine ⟨touchE, rfl, rfl, Or.inr ⟨p.cell,
            hw.touch (cellFold p.cell (evList y)) p.ins p.touch, rfl⟩⟩
        · intro e he hcr
          simp only [List.mem_singleton] at he
          subst he
          rcases htouchForm with h1 | ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ |
            ⟨cell, w2, h1⟩ <;> rw [hcr] at h1 <;> cases h1

end Gabbro.Core.Goal.M1.Inout
