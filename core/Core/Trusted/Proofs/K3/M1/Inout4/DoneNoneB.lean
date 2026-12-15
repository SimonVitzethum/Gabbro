module

public import Core.Trusted.Proofs.K3.M1.Inout4.DoneTakeCaseB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The Done continuation from a control owing nothing at the ask-once family over B
  (assignment K3-W2b r4): at the send its send event, at the payload read and at the
  take the steps of `DoneMsgB`/`DoneTakeCaseB`, at the ask its ask event, tick and
  touch before the take step, and at the jump its tick and touch before the take
  step, over a prefix list of classified events.
-/

/-- An answer in an appended execution from classified prefix events and built tail
    events is at label `0` with a word payload. -/
theorem recv_label_list_inout {base : Nat} {L tail : List Ev} {dom : Ctx → Nat}
    (hL : ∀ e ∈ L, BEventFormInout base e) (htail : ∀ e ∈ tail, YEvFormInout e)
    {tickE : Ev} (htickE : ∃ d rd, tickE = .tick 0 d rd) :
    ∀ i m, (Execution.ofList (L ++ tickE :: tail) dom none).event i =
      some (.recv 0 m) → m.label = 0 ∧ m.payload < 2 ^ 64 := by
  intro i m hi
  by_cases hiL : i < L.length
  · have hiL' : L[i]? = some (.recv 0 m) := by
      have h2 : (L ++ tickE :: tail)[i]? = some (.recv 0 m) := hi
      rwa [List.getElem?_append_left hiL] at h2
    have hmem : (.recv 0 m) ∈ L := List.mem_of_getElem? hiL'
    rcases hL _ hmem with h1 | ⟨v, h1, -⟩ | ⟨dd, _rd, h1⟩ | ⟨cell, w2, h1⟩ |
      ⟨m2, h1, hl, hp⟩ | h1 | ⟨pc, n, cell, w2, sc, ds, h1, -⟩ | ⟨cell, w2, h1⟩ |
      ⟨l, h1⟩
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
  · have h2 : (tickE :: tail)[i - L.length]? = some (.recv 0 m) := by
      have h3 : (L ++ tickE :: tail)[i]? = some (.recv 0 m) := hi
      rwa [List.getElem?_append_right (by omega : L.length ≤ i)] at h3
    cases hsub : i - L.length with
    | zero =>
      rw [hsub] at h2
      simp only [List.getElem?_cons_zero] at h2
      obtain ⟨d, rd, ht2⟩ := htickE
      rw [ht2] at h2
      cases h2
    | succ k =>
      rw [hsub] at h2
      simp only [List.getElem?_cons_succ] at h2
      have hmem : (.recv 0 m) ∈ tail := List.mem_of_getElem? h2
      rcases htail _ hmem with h1 | ⟨v, h1, -⟩ | ⟨dd, _rd, h1⟩ | ⟨cell, w2, h1⟩ <;>
        cases h1

/-- From a control owing nothing, the thread continues to its next send (or by its
    next single event), over a prefix list of classified events. -/
theorem thread_done_none_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {hw : Hw} {L : List Ev}
    (hL : ∀ e ∈ L, BEventFormInout base e) (sendMode : Bool) {t : TCtl}
    (ht : InoutBInv base t) (h0 : t.owed = none) :
    ∃ tail : List Ev,
      (∀ e ∈ tail, YEvFormInout e) ∧
      (sendMode = true → ∃ (k : Nat) (v : Nat),
        tail[k]? = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) ∧ v < 2 ^ 64) ∧
      (sendMode = false → ∃ e, tail = [e] ∧ e.ctx = 0 ∧
        (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)) ∧
      (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (L ++ tail) (M.initDom txt) none) (M.code txt) hw 0 t
        (idxList L.length tail) := by
  rcases bInv_pc_inout ht with hpc | hpc | hpc | hpc | hpc
  · -- At the ask.
    have htA := bInv_atJoin_inout ht (M.code txt).joinAt
    obtain ⟨⟨hregA, -, -, -, -, -, -, -, -, -⟩, -, -⟩ := htA
    have hregA0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
      hregA 0 (fun h => Nat.succ_ne_zero 1 h.symm)
    have hins : (M.code txt).instr t.pc = some (.ask 0) := by
      rw [hpc]
      exact F.instrAsk
    set t'ask := (t.atJoin (M.code txt).joinAt).next with ht'askdef
    set pask : Pending := ⟨.ask 0, t.view (.ask 0), t.touchOf t'ask (.ask 0),
      hw.timingCell 0, 0, false⟩ with hpaskdef
    have hemAsk : ∀ (z : Execution) (w : Nat),
        Emits z hw (fun ins' => hw.dur ins' w (t.view ins')) 0 L.length
          (t.atJoin (M.code txt).joinAt) (.ask 0) (.ask 0 0) t'ask := by
      intro z w
      have h := Emits.ask (x := z) (hw := hw)
        (dur := fun ins' => hw.dur ins' w (t.view ins')) (c := 0) (i := L.length)
        (t := t.atJoin (M.code txt).joinAt) 0
      simpa only [hregA0] using h
    have htSucc : InoutBInv base { t'ask with owed := some pask } :=
      bInv_emit_inout (x := Execution.ofList (L ++ [Ev.ask 0 0]) (M.initDom txt) none)
        (dm := 0) (w := 0) F h0 hins (hemAsk _ 0) ht
    have hpcSucc : ({ t'ask with owed := some pask } : TCtl).pc = base + 1 := by
      rcases htSucc.2.1 with ⟨h0n, -⟩ | ⟨p0, h0s, hcorr⟩
      · have hcontra : ({ t'ask with owed := some pask } : TCtl).owed = some pask := rfl
        rw [hcontra] at h0n
        cases h0n
      · have hpp : p0 = pask := Option.some.inj
          (h0s.symm.trans (show ({ t'ask with owed := some pask } : TCtl).owed =
            some pask from rfl))
        subst hpp
        have hinsask : pask.ins = .ask 0 := rfl
        rcases hcorr with ⟨-, hpc1⟩ | ⟨hins1, -⟩ | ⟨hins1, -⟩ | ⟨hins1, -⟩ |
          ⟨hins1, -⟩
        · exact hpc1
        · rw [hinsask] at hins1
          cases hins1
        · rw [hinsask] at hins1
          cases hins1
        · rw [hinsask] at hins1
          cases hins1
        · rw [hinsask] at hins1
          cases hins1
    have ht2 : InoutBInv base { { t'ask with owed := some pask } with owed := none } :=
      bInv_touch_inout htSucc rfl
    have hpc2 : ({ { t'ask with owed := some pask } with owed := none } : TCtl).pc =
        base + 1 := hpcSucc
    by_cases hm : sendMode = true
    · set tickAsk := tickEvOf hw pask (L ++ [.ask 0 0]) with htickAskdef
      set touchAsk := touchEvOf hw pask (L ++ [.ask 0 0]) with htouchAskdef
      have hLask : ∀ e ∈ L ++ [Ev.ask 0 0], BEventFormInout base e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hL e h
        · simp only [List.mem_singleton] at h
          subst h
          exact Or.inl rfl
      have hL1 : ∀ e ∈ (L ++ [Ev.ask 0 0]) ++ [tickAsk, touchAsk],
          BEventFormInout base e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hLask e h
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact yFormInout_to_bform yForm_tickEvOf
          · exact yFormInout_to_bform yForm_touchEvOf
      obtain ⟨takeTail, htakeForms, htakeSend, -, htakeNoCrash, htakeTh⟩ :=
        thread_done_take_inout F hL1 true ht2 rfl hpc2
      have hlist : ((L ++ [Ev.ask 0 0]) ++ [tickAsk, touchAsk]) ++ takeTail =
          (L ++ [Ev.ask 0 0]) ++ (tickAsk :: touchAsk :: takeTail) :=
        List.append_assoc _ _ _
      have hlen : ((L ++ [Ev.ask 0 0]) ++ [tickAsk, touchAsk]).length =
          (L ++ [Ev.ask 0 0]).length + 2 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hlist, hlen] at htakeTh
      have hwrap := thread_tick_touch_inout (t := { t'ask with owed := some pask })
        (p := pask) rfl rfl htakeTh
      have hlist2 : (L ++ [Ev.ask 0 0]) ++ (tickAsk :: touchAsk :: takeTail) =
          L ++ (Ev.ask 0 0 :: tickAsk :: touchAsk :: takeTail) :=
        List.append_assoc _ _ _
      rw [hlist2] at hwrap
      have hlenAsk : (L ++ [Ev.ask 0 0]).length = L.length + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hlenAsk] at hwrap
      have htickAskForm : YEvFormInout tickAsk := yForm_tickEvOf
      have htouchAskForm : YEvFormInout touchAsk := yForm_touchEvOf
      have hwrap' : Thread (Execution.ofList
          (L ++ (Ev.ask 0 0 :: tickAsk :: touchAsk :: takeTail)) (M.initDom txt) none)
          (M.code txt) hw 0
          { t'ask with owed := some ⟨.ask 0, t.view (.ask 0),
            t.touchOf t'ask (.ask 0), hw.timingCell 0,
            cellFold (hw.timingCell 0) (L ++ [Ev.ask 0 0]), false⟩ }
          (idxList (L.length + 1) (tickAsk :: touchAsk :: takeTail)) := hwrap
      have hemFinal := hemAsk (Execution.ofList
        (L ++ (Ev.ask 0 0 :: tickAsk :: touchAsk :: takeTail)) (M.initDom txt) none)
        (cellFold (hw.timingCell 0) (L ++ [Ev.ask 0 0]))
      have hforms : ∀ e ∈ Ev.ask 0 0 :: tickAsk :: touchAsk :: takeTail,
          YEvFormInout e := by
        intro e he
        rcases List.mem_cons.mp he with rfl | h
        · exact Or.inl rfl
        · rcases List.mem_cons.mp h with rfl | h
          · exact yForm_tickEvOf
          · rcases List.mem_cons.mp h with rfl | h
            · exact yForm_touchEvOf
            · exact htakeForms e h
      have hdm : (Execution.ofList
          (L ++ (Ev.ask 0 0 :: tickAsk :: touchAsk :: takeTail)) (M.initDom txt)
          none).DomainAt 0
          L.length 0 :=
        domainAt_list_inout F hL hforms _
      have hmfalse : ¬ sendMode = false := by
        rw [hm]
        intro hf
        cases hf
      refine ⟨Ev.ask 0 0 :: tickAsk :: touchAsk :: takeTail, hforms, ?_, ?_, ?_,
        Thread.emit 0 (cellFold (hw.timingCell 0) (L ++ [Ev.ask 0 0])) h0 hins
          hemFinal hdm hwrap'⟩
      · intro _
        obtain ⟨k, v, hk, hv⟩ := htakeSend rfl
        refine ⟨k + 3, v, ?_, hv⟩
        have hget : (Ev.ask 0 0 :: tickAsk :: touchAsk :: takeTail)[k + 3]? =
            takeTail[k]? := by
          simp only [List.getElem?_cons_succ]
        rw [hget]
        exact hk
      · intro hf
        exact (hmfalse hf).elim
      · intro e he hcr
        rcases List.mem_cons.mp he with rfl | h
        · cases hcr
        · rcases List.mem_cons.mp h with rfl | h
          · rcases htickAskForm with h1 | ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ |
              ⟨cell, w2, h1⟩ <;> rw [hcr] at h1 <;> cases h1
          · rcases List.mem_cons.mp h with rfl | h
            · rcases htouchAskForm with h1 | ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ |
                ⟨cell, w2, h1⟩ <;> rw [hcr] at h1 <;> cases h1
            · exact htakeNoCrash e h hcr
    · have hmfalse : sendMode = false := by
        cases hsm : sendMode with
        | false => rfl
        | true => exact absurd hsm hm
      have hdm : (Execution.ofList (L ++ [Ev.ask 0 0]) (M.initDom txt) none).DomainAt
          0 L.length 0 :=
        domainAt_list_inout F hL (by
          intro e he
          simp only [List.mem_singleton] at he
          subst he
          exact Or.inl rfl) _
      refine ⟨[Ev.ask 0 0], ?_, ?_, ?_, ?_,
        Thread.emit 0 0 h0 hins (hemAsk _ 0) hdm (Thread.done _)⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inl rfl
      · intro htrue
        rw [hmfalse] at htrue
        cases htrue
      · intro _
        refine ⟨Ev.ask 0 0, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        simp only [List.mem_singleton] at he
        subst he
        cases hcr
  · exact thread_done_take_inout F hL sendMode ht h0 hpc
  · exact thread_done_msg_inout F hL sendMode ht h0 hpc
  · -- At the send.
    by_cases hm : sendMode = true
    · obtain ⟨v, hv, hth⟩ := thread_append_send_inout F hL ht h0 hpc
      have hforms : ∀ e ∈ [Ev.send 0 ⟨0, 0, v⟩ 0 false none], YEvFormInout e := by
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inl ⟨v, rfl, hv⟩)
      have hmfalse : ¬ sendMode = false := by
        rw [hm]
        intro hf
        cases hf
      refine ⟨[Ev.send 0 ⟨0, 0, v⟩ 0 false none], hforms, ?_, ?_, ?_, hth⟩
      · intro _
        exact ⟨0, v, rfl, hv⟩
      · intro hf
        exact (hmfalse hf).elim
      · intro e he hcr
        simp only [List.mem_singleton] at he
        subst he
        cases hcr
    · have hmfalse : sendMode = false := by
        cases hsm : sendMode with
        | false => rfl
        | true => exact absurd hsm hm
      obtain ⟨v, hv, hth⟩ := thread_append_send_inout F hL ht h0 hpc
      have hforms : ∀ e ∈ [Ev.send 0 ⟨0, 0, v⟩ 0 false none], YEvFormInout e := by
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inl ⟨v, rfl, hv⟩)
      refine ⟨[Ev.send 0 ⟨0, 0, v⟩ 0 false none], hforms, ?_, ?_, ?_, hth⟩
      · intro htrue
        rw [hmfalse] at htrue
        cases htrue
      · intro _
        refine ⟨Ev.send 0 ⟨0, 0, v⟩ 0 false none, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        simp only [List.mem_singleton] at he
        subst he
        cases hcr
  · -- At the jump.
    have hins : (M.code txt).instr t.pc = some (.jump (base + 1)) := by
      rw [hpc]
      exact F.instrJump
    set t'jump := { t.atJoin (M.code txt).joinAt with pc := base + 1 } with ht'jumpdef
    set pjump : Pending := ⟨.jump (base + 1), t.view (.jump (base + 1)),
      t.touchOf t'jump (.jump (base + 1)), hw.timingCell 0, 0, false⟩ with hpjumpdef
    have htSucc : InoutBInv base { t'jump with owed := some pjump } :=
      bInv_silent_inout (x := Execution.ofList (L ++ [tickEvOf hw pjump L])
        (M.initDom txt) none) (dm := 0) (w := 0)
        (evs := idxList L.length [tickEvOf hw pjump L]) F
        (recv_label_list_inout (tail := []) (tickE := tickEvOf hw pjump L) hL
          (by intro e he; cases he) ⟨_, _, rfl⟩) h0 hins (Silent.jump (base + 1)) ht
    have hpcSucc : ({ t'jump with owed := some pjump } : TCtl).pc = base + 1 := by
      rcases htSucc.2.1 with ⟨h0n, -⟩ | ⟨p0, h0s, hcorr⟩
      · have hcontra : ({ t'jump with owed := some pjump } : TCtl).owed = some pjump :=
          rfl
        rw [hcontra] at h0n
        cases h0n
      · have hpp : p0 = pjump := Option.some.inj
          (h0s.symm.trans (show ({ t'jump with owed := some pjump } : TCtl).owed =
            some pjump from rfl))
        subst hpp
        have hinsjump : pjump.ins = .jump (base + 1) := rfl
        rcases hcorr with ⟨hins1, -⟩ | ⟨hins1, -⟩ | ⟨hins1, -⟩ | ⟨hins1, -⟩ |
          ⟨-, hpc1⟩
        · rw [hinsjump] at hins1
          cases hins1
        · rw [hinsjump] at hins1
          cases hins1
        · rw [hinsjump] at hins1
          cases hins1
        · rw [hinsjump] at hins1
          cases hins1
        · exact hpc1
    have ht2 : InoutBInv base { { t'jump with owed := some pjump } with owed := none } :=
      bInv_touch_inout htSucc rfl
    have hpc2 : ({ { t'jump with owed := some pjump } with owed := none } : TCtl).pc =
        base + 1 := hpcSucc
    by_cases hm : sendMode = true
    · set tickJump := tickEvOf hw pjump L with htickJumpdef
      set touchJump := touchEvOf hw pjump L with htouchJumpdef
      have htickJumpForm : YEvFormInout tickJump := yForm_tickEvOf
      have htouchJumpForm : YEvFormInout touchJump := yForm_touchEvOf
      have hL1 : ∀ e ∈ L ++ [tickJump, touchJump], BEventFormInout base e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hL e h
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact yFormInout_to_bform yForm_tickEvOf
          · exact yFormInout_to_bform yForm_touchEvOf
      obtain ⟨takeTail, htakeForms, htakeSend, -, htakeNoCrash, htakeTh⟩ :=
        thread_done_take_inout F hL1 true ht2 rfl hpc2
      have hlist : (L ++ [tickJump, touchJump]) ++ takeTail =
          L ++ (tickJump :: touchJump :: takeTail) := List.append_assoc _ _ _
      have hlen : (L ++ [tickJump, touchJump]).length = L.length + 2 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hlist, hlen] at htakeTh
      have hwrap := thread_tick_touch_inout
        (t := { t'jump with owed := some pjump }) (p := pjump) rfl rfl htakeTh
      have hforms : ∀ e ∈ tickJump :: touchJump :: takeTail, YEvFormInout e := by
        intro e he
        rcases List.mem_cons.mp he with rfl | h
        · exact yForm_tickEvOf
        · rcases List.mem_cons.mp h with rfl | h
          · exact yForm_touchEvOf
          · exact htakeForms e h
      have hdm : (Execution.ofList (L ++ (tickJump :: touchJump :: takeTail))
          (M.initDom txt) none).DomainAt 0
          (nextIndex (Execution.ofList (L ++ (tickJump :: touchJump :: takeTail))
            (M.initDom txt) none) (idxList L.length (tickJump :: touchJump :: takeTail))) 0 :=
        domainAt_list_inout F hL hforms _
      have hmfalse : ¬ sendMode = false := by
        rw [hm]
        intro hf
        cases hf
      refine ⟨tickJump :: touchJump :: takeTail, hforms, ?_, ?_, ?_,
        Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 hins
          (Silent.jump (base + 1)) hdm hwrap⟩
      · intro _
        obtain ⟨k, v, hk, hv⟩ := htakeSend rfl
        refine ⟨k + 2, v, ?_, hv⟩
        have hget : (tickJump :: touchJump :: takeTail)[k + 2]? = takeTail[k]? := by
          simp only [List.getElem?_cons_succ]
        rw [hget]
        exact hk
      · intro hf
        exact (hmfalse hf).elim
      · intro e he hcr
        rcases List.mem_cons.mp he with rfl | h
        · rcases htickJumpForm with h1 |
            ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ | ⟨cell, w2, h1⟩ <;>
            rw [hcr] at h1 <;> cases h1
        · rcases List.mem_cons.mp h with rfl | h
          · rcases htouchJumpForm with h1 |
              ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ | ⟨cell, w2, h1⟩ <;>
              rw [hcr] at h1 <;> cases h1
          · exact htakeNoCrash e h hcr
    · have hmfalse : sendMode = false := by
        cases hsm : sendMode with
        | false => rfl
        | true => exact absurd hsm hm
      set tickJump := tickEvOf hw pjump L with htickJumpdef
      have htickJumpForm : YEvFormInout tickJump := yForm_tickEvOf
      have hwrap := thread_tick_inout (code := M.code txt) (hw := hw)
        (dom := M.initDom txt) (L := L) (t := { t'jump with owed := some pjump })
        (p := pjump) rfl rfl
      have hdm : (Execution.ofList (L ++ [tickJump]) (M.initDom txt) none).DomainAt 0
          (nextIndex (Execution.ofList (L ++ [tickJump]) (M.initDom txt) none)
            (idxList L.length [tickJump])) 0 :=
        domainAt_list_inout F hL (by
          intro e he
          simp only [List.mem_singleton] at he
          subst he
          exact yForm_tickEvOf) _
      refine ⟨[tickJump], ?_, ?_, ?_, ?_,
        Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 hins
          (Silent.jump (base + 1)) hdm hwrap⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact yForm_tickEvOf
      · intro htrue
        rw [hmfalse] at htrue
        cases htrue
      · intro _
        refine ⟨tickJump, rfl, rfl, Or.inl rfl⟩
      · intro e he hcr
        simp only [List.mem_singleton] at he
        subst he
        rcases htickJumpForm with h1 |
          ⟨vv, h1, -⟩ | ⟨dd, _rd, h1⟩ | ⟨cell, w2, h1⟩ <;>
          rw [hcr] at h1 <;> cases h1

end Gabbro.Core.Goal.M1.Inout
