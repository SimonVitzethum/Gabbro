module

public import Core.Trusted.Proofs.K3.M1.Inout4.DoneTakeB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The message-payload step of the Done continuation at the ask-once family over B
  (assignment K3-W2b r4): from a control at the payload read owing nothing, the
  appended events are its tick and touch and the send (or its tick alone), read off
  a prefix list of classified events.
-/

/-- The tick of an owed instruction is a built event. -/
theorem yForm_tickEvOf {hw : Hw} {p : Pending} {L : List Ev} :
    YEvFormInout (tickEvOf hw p L) :=
  Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))

/-- The touch of an owed instruction is a built event. -/
theorem yForm_touchEvOf {hw : Hw} {p : Pending} {L : List Ev} :
    YEvFormInout (touchEvOf hw p L) :=
  Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))

/-- From a control at the payload read owing nothing, the thread continues by the
    payload tick and touch to the send. -/
theorem thread_done_msg_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {hw : Hw} {L : List Ev}
    (hL : ∀ e ∈ L, BEventFormInout base e) (sendMode : Bool) {t : TCtl}
    (ht : InoutBInv base t) (h0 : t.owed = none) (hpc : t.pc = base + 2) :
    ∃ tail : List Ev,
      (∀ e ∈ tail, YEvFormInout e) ∧
      (sendMode = true → ∃ (k : Nat) (v : Nat),
        tail[k]? = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) ∧ v < 2 ^ 64) ∧
      (sendMode = false → ∃ e, tail = [e] ∧ e.ctx = 0 ∧
        (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)) ∧
      (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (L ++ tail) (M.initDom txt) none) (M.code txt) hw 0 t
        (idxList L.length tail) := by
  have hins : (M.code txt).instr t.pc = some (.msgPayload 2 1) := by
    rw [hpc]
    exact F.instrMsg
  set t'msg := ((t.atJoin (M.code txt).joinAt).put 2
    (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.payload)
    (joinLabel (joinLabel
      (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.label)
      (((t.atJoin (M.code txt).joinAt).msgLab 1)))
      ((t.atJoin (M.code txt).joinAt).ctlLab))).next with ht'msgdef
  set pmsg : Pending := ⟨.msgPayload 2 1, t.view (.msgPayload 2 1),
    t.touchOf t'msg (.msgPayload 2 1), hw.timingCell 0,
    cellFold (hw.timingCell 0) L, false⟩ with hpmsgdef
  set tsmsg : TCtl := { t'msg with owed := some pmsg } with htsmsgdef
  have hsInv : Silent (Execution.ofList (L ++ [tickEvOf hw pmsg L]) (M.initDom txt)
      none) hw.hash 0
      (nextIndex (Execution.ofList (L ++ [tickEvOf hw pmsg L]) (M.initDom txt) none)
        (idxList L.length [tickEvOf hw pmsg L]))
      (t.atJoin (M.code txt).joinAt) (.msgPayload 2 1) t'msg :=
    Silent.msgPayload 2 1
  have hrecvDummy : ∀ i m, (Execution.ofList (L ++ [tickEvOf hw pmsg L])
      (M.initDom txt) none).event i = some (.recv 0 m) →
      m.label = 0 ∧ m.payload < 2 ^ 64 := by
    intro i m hi
    by_cases hiL : i < L.length
    · have hiL' : L[i]? = some (.recv 0 m) := by
        have h2 : (L ++ [tickEvOf hw pmsg L])[i]? = some (.recv 0 m) := hi
        rwa [List.getElem?_append_left hiL] at h2
      have hmem : (.recv 0 m) ∈ L := List.mem_of_getElem? hiL'
      rcases hL _ hmem with h1 | ⟨v, h1, -⟩ | ⟨dd, _rd, h1⟩ | ⟨cell, w2, h1⟩ |
        ⟨m2, h1, hl, hp⟩ | h1 | ⟨pc, n, cell, w2, sc, ds, h1, -⟩ | ⟨cell, w2, h1⟩ |
        ⟨l, h1⟩ | ⟨l', h1⟩
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · cases h1
        exact ⟨hl, hp⟩
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · cases h1
    · have h2 : ([tickEvOf hw pmsg L])[i - L.length]? = some (.recv 0 m) := by
        have h3 : (L ++ [tickEvOf hw pmsg L])[i]? = some (.recv 0 m) := hi
        rwa [List.getElem?_append_right (by omega : L.length ≤ i)] at h3
      cases hsub : i - L.length with
      | zero =>
        rw [hsub] at h2
        simp only [List.getElem?_cons_zero] at h2
        have hte : tickEvOf hw pmsg L =
            .tick 0 (hw.dur pmsg.ins (cellFold pmsg.cell L) pmsg.view)
              pmsg.ins.readsArrival := rfl
        rw [hte] at h2
        cases h2
      | succ k =>
        rw [hsub] at h2
        have hlen1 : ([tickEvOf hw pmsg L]).length = 1 := rfl
        have hk1 : 1 ≤ k + 1 := by omega
        rw [List.getElem?_eq_none_iff.mpr (by omega)] at h2
        cases h2
  have htSucc : InoutBInv base tsmsg :=
    bInv_silent_inout (evs := idxList L.length [tickEvOf hw pmsg L]) F hrecvDummy h0
      hins hsInv ht
  have hpcSucc : tsmsg.pc = base + 3 := by
    rcases htSucc.2.1 with ⟨h0n, -⟩ | ⟨p0, h0s, hcorr⟩
    · have hcontra : tsmsg.owed = some pmsg := rfl
      rw [hcontra] at h0n
      cases h0n
    · have hpp : p0 = pmsg := Option.some.inj
        (h0s.symm.trans (show tsmsg.owed = some pmsg from rfl))
      subst hpp
      have hinsmsg : pmsg.ins = .msgPayload 2 1 := rfl
      rcases hcorr with ⟨hins1, -⟩ | ⟨hins1, -⟩ | ⟨-, hpc3⟩ | ⟨hins1, -⟩ |
        ⟨hins1, -⟩
      · rw [hinsmsg] at hins1
        cases hins1
      · rw [hinsmsg] at hins1
        cases hins1
      · exact hpc3
      · rw [hinsmsg] at hins1
        cases hins1
      · rw [hinsmsg] at hins1
        cases hins1
  have ht2 : InoutBInv base { tsmsg with owed := none } :=
    bInv_touch_inout htSucc rfl
  have hpc2 : ({ tsmsg with owed := none } : TCtl).pc = base + 3 := hpcSucc
  by_cases hm : sendMode = true
  · set tickE := tickEvOf hw pmsg L with htickEdef
    set touchE := touchEvOf hw pmsg L with htouchEdef
    have hL1 : ∀ e ∈ L ++ [tickE, touchE], BEventFormInout base e := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact hL e h
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact yFormInout_to_bform yForm_tickEvOf
        · exact yFormInout_to_bform yForm_touchEvOf
    obtain ⟨v, hv, hthSend⟩ := thread_append_send_inout F hL1 ht2 rfl hpc2
    have hlist : (L ++ [tickE, touchE]) ++ [.send 0 ⟨0, 0, v⟩ 0 false none] =
        L ++ (tickE :: touchE :: [.send 0 ⟨0, 0, v⟩ 0 false none]) :=
      List.append_assoc _ _ _
    have hlen : (L ++ [tickE, touchE]).length = L.length + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    rw [hlist, hlen] at hthSend
    have hwrap := thread_tick_touch_inout (t := tsmsg) (p := pmsg) rfl rfl hthSend
    have hsFinal : Silent (Execution.ofList
        (L ++ (tickE :: touchE :: [.send 0 ⟨0, 0, v⟩ 0 false none])) (M.initDom txt)
        none) hw.hash 0
        (nextIndex (Execution.ofList
          (L ++ (tickE :: touchE :: [.send 0 ⟨0, 0, v⟩ 0 false none])) (M.initDom txt)
          none) (idxList L.length (tickE :: touchE :: [.send 0 ⟨0, 0, v⟩ 0 false none])))
        (t.atJoin (M.code txt).joinAt) (.msgPayload 2 1) t'msg :=
      Silent.msgPayload 2 1
    have hforms : ∀ e ∈ tickE :: touchE :: [.send 0 ⟨0, 0, v⟩ 0 false none],
        YEvFormInout e := by
      intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact yForm_tickEvOf
      · exact yForm_touchEvOf
      · exact Or.inr (Or.inl ⟨v, rfl, hv⟩)
    have hdm : (Execution.ofList (L ++ (tickE :: touchE ::
        [.send 0 ⟨0, 0, v⟩ 0 false none])) (M.initDom txt) none).DomainAt 0
        (nextIndex (Execution.ofList
          (L ++ (tickE :: touchE :: [.send 0 ⟨0, 0, v⟩ 0 false none])) (M.initDom txt)
          none) (idxList L.length (tickE :: touchE :: [.send 0 ⟨0, 0, v⟩ 0 false none])))
        0 :=
      domainAt_list_inout F hL hforms _
    have hmfalse : ¬ sendMode = false := by
      rw [hm]
      intro hf
      cases hf
    refine ⟨tickE :: touchE :: [.send 0 ⟨0, 0, v⟩ 0 false none], hforms, ?_, ?_, ?_,
      Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 hins hsFinal hdm hwrap⟩
    · intro _
      exact ⟨2, v, rfl, hv⟩
    · intro hf
      exact (hmfalse hf).elim
    · intro e he hcr
      have hf2 := hforms e he
      rcases hf2 with h1 | ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ | ⟨cell, w2, h1⟩ <;>
        rw [hcr] at h1 <;> cases h1
  · have hmfalse : sendMode = false := by
      cases hsm : sendMode with
      | false => rfl
      | true => exact absurd hsm hm
    set tickE := tickEvOf hw pmsg L with htickEdef
    have hwrap := thread_tick_inout (code := M.code txt) (hw := hw)
      (dom := M.initDom txt) (L := L) (t := tsmsg) (p := pmsg) rfl rfl
    have hsFinal : Silent (Execution.ofList (L ++ [tickE]) (M.initDom txt) none)
        hw.hash 0
        (nextIndex (Execution.ofList (L ++ [tickE]) (M.initDom txt) none)
          (idxList L.length [tickE]))
        (t.atJoin (M.code txt).joinAt) (.msgPayload 2 1) t'msg :=
      Silent.msgPayload 2 1
    have hforms : ∀ e ∈ [tickE], YEvFormInout e := by
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact yForm_tickEvOf
    have hdm : (Execution.ofList (L ++ [tickE]) (M.initDom txt) none).DomainAt 0
        (nextIndex (Execution.ofList (L ++ [tickE]) (M.initDom txt) none)
          (idxList L.length [tickE])) 0 :=
      domainAt_list_inout F hL hforms _
    refine ⟨[tickE], hforms, ?_, ?_, ?_,
      Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 hins hsFinal hdm hwrap⟩
    · intro htrue
      rw [hmfalse] at htrue
      cases htrue
    · intro _
      refine ⟨tickE, rfl, rfl, Or.inl rfl⟩
    · intro e he hcr
      have hf2 := hforms e he
      rcases hf2 with h1 | ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ | ⟨cell, w2, h1⟩ <;>
        rw [hcr] at h1 <;> cases h1

end Gabbro.Core.Goal.M1.Inout
