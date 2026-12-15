module

public import Core.Trusted.Proofs.K3.M1.Inout4.DoneMsgB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The take step of the Done continuation at the ask-once family over B (assignment
  K3-W2b r4): from a control at the take owing nothing, the appended events are the
  fresh take's tick and touch and the payload step to the send (or its tick alone),
  read off a prefix list of classified events.
-/

/-- From a control at the take owing nothing, the thread continues by the fresh
    take, its tick and touch, and the payload step to the send. -/
theorem thread_done_take_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {hw : Hw} {L : List Ev}
    (hL : ∀ e ∈ L, BEventFormInout base e) (sendMode : Bool) {t : TCtl}
    (ht : InoutBInv base t) (h0 : t.owed = none) (hpc : t.pc = base + 1) :
    ∃ tail : List Ev,
      (∀ e ∈ tail, YEvFormInout e) ∧
      (sendMode = true → ∃ (k : Nat) (v : Nat),
        tail[k]? = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) ∧ v < 2 ^ 64) ∧
      (sendMode = false → ∃ e, tail = [e] ∧ e.ctx = 0 ∧
        (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)) ∧
      (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (L ++ tail) (M.initDom txt) none) (M.code txt) hw 0 t
        (idxList L.length tail) := by
  have hins : (M.code txt).instr t.pc = some (.take 1 0) := by
    rw [hpc]
    exact F.instrTake
  set tickE : Ev := .tick 0
    (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
    (Instr.take 1 0).readsArrival with htickEdef
  obtain ⟨t'take, htakeAll⟩ := silent_take_fresh_rest_inout F hL ht h0 hpc
    (cellFold (hw.timingCell 0) L) htickEdef
  set ptake : Pending := ⟨.take 1 0, t.view (.take 1 0), t.touchOf t'take (.take 1 0),
    hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ with hptakedef
  set tstake : TCtl := { t'take with owed := some ptake } with htstakedef
  obtain ⟨-, htSucc0⟩ := htakeAll (rest := []) (by intro e he; cases he)
  have htSucc : InoutBInv base tstake := htSucc0
  have htickForm : YEvFormInout tickE := by
    show YEvFormInout (tickEvOf hw ptake L)
    exact yForm_tickEvOf
  have hpcSucc : tstake.pc = base + 2 := by
    rcases htSucc.2.1 with ⟨h0n, -⟩ | ⟨p0, h0s, hcorr⟩
    · have hcontra : tstake.owed = some ptake := rfl
      rw [hcontra] at h0n
      cases h0n
    · have hpp : p0 = ptake := Option.some.inj
        (h0s.symm.trans (show tstake.owed = some ptake from rfl))
      subst hpp
      have hinstake : ptake.ins = .take 1 0 := rfl
      rcases hcorr with ⟨hins1, -⟩ | ⟨-, hpc2⟩ | ⟨hins1, -⟩ | ⟨hins1, -⟩ |
        ⟨hins1, -⟩
      · rw [hinstake] at hins1
        cases hins1
      · exact hpc2
      · rw [hinstake] at hins1
        cases hins1
      · rw [hinstake] at hins1
        cases hins1
      · rw [hinstake] at hins1
        cases hins1
  have ht2 : InoutBInv base { tstake with owed := none } :=
    bInv_touch_inout htSucc rfl
  have hpc2 : ({ tstake with owed := none } : TCtl).pc = base + 2 := hpcSucc
  by_cases hm : sendMode = true
  · set touchE := touchEvOf hw ptake L with htouchEdef
    have htouchForm : YEvFormInout touchE := yForm_touchEvOf
    have hL1 : ∀ e ∈ L ++ [tickE, touchE], BEventFormInout base e := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact hL e h
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact yFormInout_to_bform htickForm
        · exact yFormInout_to_bform htouchForm
    obtain ⟨msgTail, hmsgForms, hmsgSend, -, hmsgNoCrash, hmsgTh⟩ :=
      thread_done_msg_inout F hL1 true ht2 rfl hpc2
    have hrest : ∀ e ∈ touchE :: msgTail, YEvFormInout e := by
      intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact htouchForm
      · exact hmsgForms e h
    obtain ⟨hsTake, -⟩ := htakeAll (rest := touchE :: msgTail) hrest
    have hlist : (L ++ [tickE, touchE]) ++ msgTail =
        L ++ (tickE :: touchE :: msgTail) := List.append_assoc _ _ _
    have hlen : (L ++ [tickE, touchE]).length = L.length + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    rw [hlist, hlen] at hmsgTh
    have hwrap := thread_tick_touch_inout (t := tstake) (p := ptake) rfl rfl hmsgTh
    have hdm : (Execution.ofList (L ++ (tickE :: touchE :: msgTail)) (M.initDom txt)
        none).DomainAt 0
        (nextIndex (Execution.ofList (L ++ (tickE :: touchE :: msgTail))
          (M.initDom txt) none) (idxList L.length (tickE :: touchE :: msgTail))) 0 :=
      domainAt_list_inout F hL (by
        intro e he
        rcases List.mem_cons.mp he with rfl | h
        · exact htickForm
        · exact hrest e h) _
    have hmfalse : ¬ sendMode = false := by
      rw [hm]
      intro hf
      cases hf
    have hforms : ∀ e ∈ tickE :: touchE :: msgTail, YEvFormInout e := by
      intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact htickForm
      · exact hrest e h
    refine ⟨tickE :: touchE :: msgTail, hforms, ?_, ?_, ?_,
      Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 hins hsTake hdm hwrap⟩
    · intro _
      obtain ⟨k, v, hk, hv⟩ := hmsgSend rfl
      refine ⟨k + 2, v, ?_, hv⟩
      have hget : (tickE :: touchE :: msgTail)[k + 2]? = msgTail[k]? := by
        simp only [List.getElem?_cons_succ]
      rw [hget]
      exact hk
    · intro hf
      exact (hmfalse hf).elim
    · intro e he hcr
      rcases List.mem_cons.mp he with rfl | h
      · rcases htickForm with h1 | ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ | ⟨cell, w2, h1⟩ <;>
          rw [hcr] at h1 <;> cases h1
      · exact hmsgNoCrash e (List.mem_cons.mp h |>.elim
          (fun h1 => by
            subst h1
            rcases htouchForm with h2 | ⟨vv, h2, -⟩ | ⟨dd, _rd, h2⟩ |
              ⟨cell, w2, h2⟩ <;> rw [hcr] at h2 <;> cases h2)
          (fun h2 => hmsgNoCrash e h2 hcr)) hcr
  · have hmfalse : sendMode = false := by
      cases hsm : sendMode with
      | false => rfl
      | true => exact absurd hsm hm
    obtain ⟨hsTake, -⟩ := htakeAll (rest := []) (by intro e he; cases he)
    have hwrap := thread_tick_inout (code := M.code txt) (hw := hw)
      (dom := M.initDom txt) (L := L) (t := tstake) (p := ptake) rfl rfl
    have hdm : (Execution.ofList (L ++ [tickE]) (M.initDom txt) none).DomainAt 0
        (nextIndex (Execution.ofList (L ++ [tickE]) (M.initDom txt) none)
          (idxList L.length [tickE])) 0 :=
      domainAt_list_inout F hL (by
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact htickForm) _
    refine ⟨[tickE], ?_, ?_, ?_, ?_,
      Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 hins hsTake hdm hwrap⟩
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
      rcases htickForm with h1 | ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ | ⟨cell, w2, h1⟩ <;>
        rw [hcr] at h1 <;> cases h1

end Gabbro.Core.Goal.M1.Inout
