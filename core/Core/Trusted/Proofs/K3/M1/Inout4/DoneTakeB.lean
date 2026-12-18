module

public import Core.Trusted.Proofs.K3.M1.Inout4.DoneStepsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The fresh take at the ask-once family in any appended rest (assignment K3-W2b r4):
  the take step of `silent_take_fresh_inout`, proved there for a dummy rest, is
  rebuilt in the appended execution whose rest is the continuation that follows the
  tick: its premises read only the prefix list and the tick at its end, which every
  rest shares, so the same successor control serves every rest, and it keeps the
  invariant there.
-/

/-- The fresh take in an appended execution with any built rest. -/
theorem silent_take_fresh_rest_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {hw : Hw} {L : List Ev}
    (hL : ∀ e ∈ L, BEventFormInout base e) {t : TCtl}
    (ht : InoutBInv base t) (h0 : t.owed = none) (hpc : t.pc = base + 1) (w : Nat)
    {tickE : Ev} (htick : tickE = .tick 0
      (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
      (Instr.take 1 0).readsArrival)
    :
    ∃ t', ∀ {rest : List Ev}, (∀ e ∈ rest, YEvFormInout e) →
      Silent (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none) hw.hash 0
          (nextIndex (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none)
            (idxList L.length (tickE :: rest)))
          (t.atJoin (M.code txt).joinAt) (.take 1 0) t' ∧
        InoutBInv base { t' with owed := some ⟨.take 1 0, t.view (.take 1 0),
          t.touchOf t' (.take 1 0), hw.timingCell 0, w, false⟩ } := by
  obtain ⟨t', hs0, -⟩ := silent_take_fresh_inout F hL ht h0 hpc w htick
    (rest := [.touch 0 (hw.timingCell 0) 0]) (by
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Or.inr (Or.inr (Or.inr ⟨hw.timingCell 0, 0, rfl⟩)))
  have hins : (M.code txt).instr t.pc = some (.take 1 0) := by
    rw [hpc]
    exact F.instrTake
  refine ⟨t', ?_⟩
  intro rest hrest
  have hzWF := ofList_wellFormed_any (evs := L ++ tickE :: rest)
    (dom := M.initDom txt) (dur := none)
  have hz0WF := ofList_wellFormed_any (evs := L ++ tickE :: [.touch 0 (hw.timingCell 0) 0])
    (dom := M.initDom txt) (dur := none)
  have hevTick : (L ++ tickE :: rest)[L.length]? = some tickE := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]
  have hevTick0 : (L ++ tickE :: [.touch 0 (hw.timingCell 0) 0])[L.length]? =
      some tickE := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]
  have hevZof : ∀ {j : Nat} {e : Ev}, j < L.length → L[j]? = some e →
      (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none).event j = some e := by
    intro j e hj he
    show (L ++ tickE :: rest)[j]? = some e
    rw [List.getElem?_append_left hj]
    exact he
  have hevZ0of : ∀ {j : Nat} {e : Ev}, j < L.length → L[j]? = some e →
      (Execution.ofList (L ++ tickE :: [.touch 0 (hw.timingCell 0) 0])
        (M.initDom txt) none).event j = some e := by
    intro j e hj he
    show (L ++ tickE :: [.touch 0 (hw.timingCell 0) 0])[j]? = some e
    rw [List.getElem?_append_left hj]
    exact he
  have hLof : ∀ {j : Nat} {e : Ev},
      (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none).event j = some e →
      j < L.length → L[j]? = some e := by
    intro j e hj hjL
    have h2 : (L ++ tickE :: rest)[j]? = some e := hj
    rwa [List.getElem?_append_left hjL] at h2
  have hLof0 : ∀ {j : Nat} {e : Ev},
      (Execution.ofList (L ++ tickE :: [.touch 0 (hw.timingCell 0) 0])
        (M.initDom txt) none).event j = some e → j < L.length → L[j]? = some e := by
    intro j e hj hjL
    have h2 : (L ++ tickE :: [.touch 0 (hw.timingCell 0) 0])[j]? = some e := hj
    rwa [List.getElem?_append_left hjL] at h2
  have hcrashBetweenZ : ∀ {j' : Nat}, j' < L.length →
      (∃ k, j' < k ∧ k < L.length ∧ L[k]? = some .crash) →
      (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none).CrashBetween j'
        L.length := by
    rintro j' hj' ⟨k, hjk, hkL, hkcr⟩
    have hkcrZ : (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none).event k =
        some .crash := hevZof hkL hkcr
    exact ⟨k, hkcrZ, hzWF.crashIn k j' hkcrZ hjk,
      hzWF.crashOut k L.length hkcrZ ⟨tickE, hevTick⟩ hkL⟩
  have hcrashBetweenZ0 : ∀ {j' : Nat}, j' < L.length →
      (∃ k, j' < k ∧ k < L.length ∧ L[k]? = some .crash) →
      (Execution.ofList (L ++ tickE :: [.touch 0 (hw.timingCell 0) 0])
        (M.initDom txt) none).CrashBetween j' L.length := by
    rintro j' hj' ⟨k, hjk, hkL, hkcr⟩
    have hkcrZ : (Execution.ofList (L ++ tickE :: [.touch 0 (hw.timingCell 0) 0])
        (M.initDom txt) none).event k = some .crash := hevZ0of hkL hkcr
    exact ⟨k, hkcrZ, hz0WF.crashIn k j' hkcrZ hjk,
      hz0WF.crashOut k L.length hkcrZ ⟨tickE, hevTick0⟩ hkL⟩
  have hrecvZ : ∀ i m, (Execution.ofList (L ++ tickE :: rest) (M.initDom txt)
      none).event i = some (.recv 0 m) → m.label = 0 ∧ m.payload < 2 ^ 64 := by
    intro i m hi
    by_cases hiL : i < L.length
    · have hiL' : L[i]? = some (.recv 0 m) := hLof hi hiL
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
    · have h2 : (tickE :: rest)[i - L.length]? = some (.recv 0 m) := by
        have h3 : (L ++ tickE :: rest)[i]? = some (.recv 0 m) := hi
        rwa [List.getElem?_append_right (by omega : L.length ≤ i)] at h3
      cases hsub : i - L.length with
      | zero =>
        rw [hsub] at h2
        simp only [List.getElem?_cons_zero] at h2
        rw [htick] at h2
        cases h2
      | succ k =>
        rw [hsub] at h2
        simp only [List.getElem?_cons_succ] at h2
        have hmem : (.recv 0 m) ∈ rest := List.mem_of_getElem? h2
        rcases hrest _ hmem with h1 | ⟨v, h1, -⟩ | ⟨dd, _rd, h1⟩ | ⟨cell, w2, h1⟩ <;>
          cases h1
  cases hs0 with
  | @take _ _ j0 msg0 hEv0 hqid0 hHb0 hnc0 hmax0 =>
    have hj0lt : j0 < L.length := by
      have h1 : Hb (Execution.ofList (L ++ tickE :: [.touch 0 (hw.timingCell 0) 0])
          (M.initDom txt) none) j0 L.length := hHb0
      exact hz0WF.hbForward _ _ h1
    have hEvL : L[j0]? = some (.recv 0 msg0) := hLof0 hEv0 hj0lt
    have hs : Silent (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none)
        hw.hash 0 (nextIndex (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none)
          (idxList L.length (tickE :: rest)))
        (t.atJoin (M.code txt).joinAt) (.take 1 0)
        { t.atJoin (M.code txt).joinAt with
          msg := fun r => if r = 1 then some (j0, msg0) else
            (t.atJoin (M.code txt).joinAt).msg r,
          msgLab := fun r => if r = 1 then
            joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) msg0.label)
              ((t.atJoin (M.code txt).joinAt).ctlLab)
            else (t.atJoin (M.code txt).joinAt).msgLab r,
          pc := (t.atJoin (M.code txt).joinAt).pc + 1 } := by
      refine Silent.take 1 0 j0 msg0 (hevZof hj0lt hEvL) hqid0 ?_ ?_ ?_
      · show Hb (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none) j0
          L.length
        refine Hb.po ⟨hj0lt, .recv 0 msg0, tickE, hevZof hj0lt hEvL, hevTick, by
          rw [htick]; rfl, rfl, by rw [htick]; rfl⟩
      · rintro ⟨k, hkcr, hk1, hk2⟩
        have hkj : j0 < k := hzWF.hbForward _ _ hk1
        have hkL : k < L.length := hzWF.hbForward _ _ hk2
        have hkcrL : L[k]? = some .crash := hLof hkcr hkL
        exact hnc0 (hcrashBetweenZ0 hj0lt ⟨k, hkj, hkL, hkcrL⟩)
      · intro j' msg' hj'Ev hj'qid hj'Hb hnc'
        have hj'lt : j' < L.length := hzWF.hbForward _ _ hj'Hb
        have hj'Z : L[j']? = some (.recv 0 msg') := hLof hj'Ev hj'lt
        have hHb0' : Hb (Execution.ofList (L ++ tickE :: [.touch 0 (hw.timingCell 0) 0])
            (M.initDom txt) none) j' L.length :=
          Hb.po ⟨hj'lt, .recv 0 msg', tickE, hevZ0of hj'lt hj'Z, hevTick0, by
            rw [htick]; rfl, rfl, by rw [htick]; rfl⟩
        have hnc0' : ¬ (Execution.ofList (L ++ tickE :: [.touch 0 (hw.timingCell 0) 0])
            (M.initDom txt) none).CrashBetween j' L.length := by
          rintro ⟨k, hkcr, hk1, hk2⟩
          have hkj : j' < k := hz0WF.hbForward _ _ hk1
          have hkL : k < L.length := hz0WF.hbForward _ _ hk2
          have hkcrL : L[k]? = some .crash := hLof0 hkcr hkL
          exact hnc' (hcrashBetweenZ hj'lt ⟨k, hkj, hkL, hkcrL⟩)
        rcases hmax0 j' msg' (hevZ0of hj'lt hj'Z) hj'qid hHb0' hnc0' with rfl | hHbZ0
        · exact Or.inl rfl
        · refine Or.inr (Hb.po ⟨?_, .recv 0 msg', .recv 0 msg0, hevZof hj'lt hj'Z,
            hevZof hj0lt hEvL, rfl, rfl, rfl⟩)
          have hlt : j' < j0 := hz0WF.hbForward _ _ hHbZ0
          omega
    exact ⟨hs, bInv_silent_inout (evs := idxList L.length (tickE :: rest)) F hrecvZ
      h0 hins hs ht⟩
  | @takeNone _ _ hnone0 =>
    have hs : Silent (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none)
        hw.hash 0 (nextIndex (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none)
          (idxList L.length (tickE :: rest)))
        (t.atJoin (M.code txt).joinAt) (.take 1 0)
        { t.atJoin (M.code txt).joinAt with
          msg := fun r => if r = 1 then none else (t.atJoin (M.code txt).joinAt).msg r,
          msgLab := fun r => if r = 1 then
            joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) 0)
              ((t.atJoin (M.code txt).joinAt).ctlLab)
            else (t.atJoin (M.code txt).joinAt).msgLab r,
          pc := (t.atJoin (M.code txt).joinAt).pc + 1 } := by
      refine Silent.takeNone 1 0 ?_
      intro j' msg' hj'Ev hj'qid hj'Hb
      have hj'lt : j' < L.length := hzWF.hbForward _ _ hj'Hb
      have hj'Z : L[j']? = some (.recv 0 msg') := hLof hj'Ev hj'lt
      have hHb0' : Hb (Execution.ofList (L ++ tickE :: [.touch 0 (hw.timingCell 0) 0])
          (M.initDom txt) none) j' L.length :=
        Hb.po ⟨hj'lt, .recv 0 msg', tickE, hevZ0of hj'lt hj'Z, hevTick0, by
          rw [htick]; rfl, rfl, by rw [htick]; rfl⟩
      have hcr0 := hnone0 j' msg' (hevZ0of hj'lt hj'Z) hj'qid hHb0'
      obtain ⟨k, hkcr, hk1, hk2⟩ := hcr0
      have hkj : j' < k := hz0WF.hbForward _ _ hk1
      have hkL : k < L.length := hz0WF.hbForward _ _ hk2
      have hkcrL : L[k]? = some .crash := hLof0 hkcr hkL
      exact hcrashBetweenZ hj'lt ⟨k, hkj, hkL, hkcrL⟩
    exact ⟨hs, bInv_silent_inout (evs := idxList L.length (tickE :: rest)) F hrecvZ
      h0 hins hs ht⟩

end Gabbro.Core.Goal.M1.Inout
