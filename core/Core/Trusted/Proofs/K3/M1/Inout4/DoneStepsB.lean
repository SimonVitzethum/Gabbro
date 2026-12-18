module

public import Core.Trusted.Proofs.K3.M1.Inout4.FormsB
public import Core.Trusted.Proofs.K3.M1.F1.FamB5.DoneAppendF1B

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB4
open Gabbro.Core.Goal.M1.FamB5

/-!
  The append steps of the Done continuation at the ask-once family over B (assignment
  K3-W2b r4): the tick and touch of an owed instruction charged to the timing-cell
  state the prefix list has reached, the send and the ask of an invariant control,
  and the fresh take in an appended execution, which reads the newest answer of the
  prefix with no crash after it (or none, when the prefix has none for the take).
-/

/-- The tick event of an owed instruction at the end of a prefix list. -/
def tickEvOf (hw : Hw) (p : Pending) (L : List Ev) : Ev :=
  .tick 0 (hw.dur p.ins (cellFold p.cell L) p.view) p.ins.readsArrival

/-- The touch event of an owed instruction at the end of a prefix list. -/
def touchEvOf (hw : Hw) (p : Pending) (L : List Ev) : Ev :=
  .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)

/-- A nonempty set of indices below a bound has a greatest element. -/
theorem exists_max_lt_inout {S : Nat → Prop} : ∀ {n : Nat},
    (∃ j, j < n ∧ S j) → ∃ j0, j0 < n ∧ S j0 ∧ ∀ j', j' < n → S j' → j' ≤ j0 := by
  intro n
  induction n with
  | zero =>
    rintro ⟨j, hj, -⟩
    omega
  | succ n ih =>
    intro h
    by_cases hn : S n
    · exact ⟨n, Nat.lt_succ_self n, hn, fun j' hj' _ => by omega⟩
    · have hlt : ∃ j, j < n ∧ S j := by
        obtain ⟨j, hj, hS⟩ := h
        refine ⟨j, ?_, hS⟩
        by_cases hjn : j = n
        · subst hjn
          exact absurd hS hn
        · omega
      obtain ⟨j0, hj0, hS0, hmax⟩ := ih hlt
      exact ⟨j0, lt_trans hj0 (Nat.lt_succ_self n), hS0,
        fun j' hj' hS' => by
          by_cases hjn : j' = n
          · subst hjn
            exact absurd hS' hn
          · exact hmax j' (by omega) hS'⟩

/-- Wrapping a thread by the tick and touch of the instruction its control owes. -/
theorem thread_tick_touch_inout {code : Code} {hw : Hw} {dom : Ctx → Nat}
    {L rest : List Ev} {t : TCtl} {p : Pending}
    (hown : t.owed = some p) (htk : p.ticked = false)
    (hsub : Thread (Execution.ofList (L ++ tickEvOf hw p L :: touchEvOf hw p L :: rest)
        dom none) code hw 0 { t with owed := none } (idxList (L.length + 2) rest)) :
    Thread (Execution.ofList (L ++ tickEvOf hw p L :: touchEvOf hw p L :: rest) dom none)
      code hw 0 { t with owed := some { p with w := cellFold p.cell L } }
      (idxList L.length (tickEvOf hw p L :: touchEvOf hw p L :: rest)) := by
  have hu0 : (Execution.ofList (L ++ tickEvOf hw p L :: touchEvOf hw p L :: rest)
      dom none).uarchAt L.length p.cell = cellFold p.cell L :=
    f1_uarchAt_append_take
  have hu1 : (Execution.ofList (L ++ tickEvOf hw p L :: touchEvOf hw p L :: rest)
      dom none).uarchAt (L.length + 1) p.cell = cellFold p.cell L := by
    have h := f1_uarchAt_append_add (dom := dom) (L := L)
      (tail := tickEvOf hw p L :: touchEvOf hw p L :: rest) 1 p.cell
    rw [h]
    show cellFold p.cell (L ++ [tickEvOf hw p L]) = cellFold p.cell L
    exact cellFold_append_single_none rfl
  have hderTouch : Thread (Execution.ofList
        (L ++ tickEvOf hw p L :: touchEvOf hw p L :: rest) dom none) code hw 0
      { t with owed := some {{ p with w := cellFold p.cell L } with ticked := true} }
      ((L.length + 1, touchEvOf hw p L) :: idxList (L.length + 2) rest) := by
    have h := Thread.touch (x := Execution.ofList
        (L ++ tickEvOf hw p L :: touchEvOf hw p L :: rest) dom none)
      (code := code) (hw := hw) (c := 0) (i := L.length + 1)
      (t := { t with owed := some {{ p with w := cellFold p.cell L } with ticked := true} })
      (p := {{ p with w := cellFold p.cell L } with ticked := true}) rfl rfl hsub
    rwa [hu1] at h
  exact Thread.tick (p := { p with w := cellFold p.cell L })
    (t := { t with owed := some { p with w := cellFold p.cell L } }) rfl htk hu0 hderTouch

/-- Wrapping a finished thread by the tick of the instruction its control owes. -/
theorem thread_tick_inout {code : Code} {hw : Hw} {dom : Ctx → Nat}
    {L : List Ev} {t : TCtl} {p : Pending}
    (hown : t.owed = some p) (htk : p.ticked = false) :
    Thread (Execution.ofList (L ++ [tickEvOf hw p L]) dom none) code hw 0
      { t with owed := some { p with w := cellFold p.cell L } }
      (idxList L.length [tickEvOf hw p L]) := by
  have hu0 : (Execution.ofList (L ++ [tickEvOf hw p L]) dom none).uarchAt L.length
      p.cell = cellFold p.cell L := f1_uarchAt_append_take
  exact Thread.tick (p := { p with w := cellFold p.cell L })
    (t := { t with owed := some { p with w := cellFold p.cell L } }) rfl htk hu0
    (Thread.done _)

/-- Wrapping a finished thread by the touch of the ticked instruction its control
    owes. -/
theorem thread_touch_inout {code : Code} {hw : Hw} {dom : Ctx → Nat}
    {L : List Ev} {t : TCtl} {p : Pending}
    (hown : t.owed = some p) (htk : p.ticked = true) :
    Thread (Execution.ofList (L ++ [touchEvOf hw p L]) dom none) code hw 0 t
      (idxList L.length [touchEvOf hw p L]) := by
  have hu0 : (Execution.ofList (L ++ [touchEvOf hw p L]) dom none).uarchAt L.length
      p.cell = cellFold p.cell L := f1_uarchAt_append_take
  have h : Thread (Execution.ofList (L ++ [touchEvOf hw p L]) dom none) code hw 0 t
      ((L.length, .touch 0 p.cell
        (hw.touch ((Execution.ofList (L ++ [touchEvOf hw p L]) dom none).uarchAt
          L.length p.cell) p.ins p.touch)) :: []) :=
    Thread.touch hown htk (Thread.done _)
  rwa [hu0] at h

/-- The domains of an appended execution from classified and built events. -/
theorem domainAt_list_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {L tail : List Ev}
    (hL : ∀ e ∈ L, BEventFormInout base e) (htail : ∀ e ∈ tail, YEvFormInout e)
    (i : Nat) :
    (Execution.ofList (L ++ tail) (M.initDom txt) none).DomainAt 0 i 0 := by
  apply f1_domainAt_ofList (F.domainsF 0) _ i
  intro j e hj
  have hform : BEventFormInout base e :=
    (List.mem_append.mp (List.mem_of_getElem? hj)).elim (hL e)
      (fun hh => yFormInout_to_bform (htail e hh))
  exact bformInout_ne hform

/-- From a control standing at the send owing nothing, the send extends the thread by
    its send event. -/
theorem thread_append_send_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {hw : Hw} {L : List Ev}
    (hL : ∀ e ∈ L, BEventFormInout base e) {t : TCtl}
    (ht : InoutBInv base t) (h0 : t.owed = none) (hpc : t.pc = base + 3) :
    ∃ v, v < 2 ^ 64 ∧
      Thread (Execution.ofList (L ++ [.send 0 ⟨0, 0, v⟩ 0 false none])
          (M.initDom txt) none) (M.code txt) hw 0 t
        (idxList L.length [.send 0 ⟨0, 0, v⟩ 0 false none]) := by
  have htA := bInv_atJoin_inout ht (M.code txt).joinAt
  obtain ⟨⟨hregA, hreg2A, hlabA, hrelA, -, -, -, hctlA, -, -⟩, -, -⟩ := htA
  have hctlLabA : (t.atJoin (M.code txt).joinAt).ctlLab = 0 := by
    simp only [TCtl.ctlLab, hctlA, List.foldl_nil]
  have hem : Emits (Execution.ofList (L ++ [.send 0 ⟨0, 0,
        (t.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none]) (M.initDom txt) none) hw
      (fun ins' => hw.dur ins' 0 (t.view ins')) 0 L.length (t.atJoin (M.code txt).joinAt)
      (.send 0 2 0 0 false none)
      (.send 0 ⟨0, 0, (t.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none)
      ((t.atJoin (M.code txt).joinAt).next) := by
    have h := Emits.send (x := Execution.ofList (L ++ [.send 0 ⟨0, 0,
        (t.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none]) (M.initDom txt) none)
      (hw := hw) (dur := fun ins' => hw.dur ins' 0 (t.view ins')) (c := 0) (i := L.length)
      (t := t.atJoin (M.code txt).joinAt) 0 2 0 0 false none none rfl
    simpa only [hregA 0 (fun h => Nat.succ_ne_zero 1 h.symm), hlabA 0, hlabA 2, hrelA 2,
      hctlLabA, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, joinLabel, Nat.or_zero, Nat.zero_or] using h
  refine ⟨(t.atJoin (M.code txt).joinAt).reg 2, hreg2A, ?_⟩
  have hins : (M.code txt).instr t.pc = some (.send 0 2 0 0 false none) := by
    rw [hpc]
    exact F.instrSend
  have hdm : (Execution.ofList (L ++ [.send 0 ⟨0, 0,
      (t.atJoin (M.code txt).joinAt).reg 2⟩ 0 false none]) (M.initDom txt) none).DomainAt
      0 L.length 0 := by
    apply domainAt_list_inout F hL _ _
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact Or.inr (Or.inl ⟨(t.atJoin (M.code txt).joinAt).reg 2, rfl, hreg2A⟩)
  exact Thread.emit 0 0 h0 hins hem hdm (Thread.done _)

/-- The fresh take at the end of a prefix list: it reads the newest answer in the
    prefix with no crash after it, or none when the prefix has no such answer, and
    the successor control keeps the invariant. -/
theorem silent_take_fresh_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {hw : Hw} {L : List Ev}
    (hL : ∀ e ∈ L, BEventFormInout base e) {t : TCtl}
    (ht : InoutBInv base t) (h0 : t.owed = none) (hpc : t.pc = base + 1) (w : Nat)
    {tickE : Ev} (htick : tickE = .tick 0
      (hw.dur (.take 1 0) (cellFold (hw.timingCell 0) L) (t.view (.take 1 0)))
      (Instr.take 1 0).readsArrival)
    {rest : List Ev} (hrest : ∀ e ∈ rest, YEvFormInout e) :
    ∃ t', Silent (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none) hw.hash 0
        (nextIndex (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none)
          (idxList L.length (tickE :: rest)))
        (t.atJoin (M.code txt).joinAt) (.take 1 0) t' ∧
      InoutBInv base { t' with owed := some ⟨.take 1 0, t.view (.take 1 0),
        t.touchOf t' (.take 1 0), hw.timingCell 0, w, false⟩ } := by
  have htA := bInv_atJoin_inout ht (M.code txt).joinAt
  obtain ⟨⟨hregA, -, -, -, -, -, -, -, -, -⟩, -, -⟩ := htA
  have hregA0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
    hregA 0 (fun h => Nat.succ_ne_zero 1 h.symm)
  have hins : (M.code txt).instr t.pc = some (.take 1 0) := by
    rw [hpc]
    exact F.instrTake
  have hzWF := ofList_wellFormed_any (evs := L ++ tickE :: rest)
    (dom := M.initDom txt) (dur := none)
  have hevTick : (L ++ tickE :: rest)[L.length]? = some tickE := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]
  have hevZof : ∀ {j : Nat} {e : Ev}, j < L.length → L[j]? = some e →
      (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none).event j = some e := by
    intro j e hj he
    show (L ++ tickE :: rest)[j]? = some e
    rw [List.getElem?_append_left hj]
    exact he
  have hcrashBetweenZ : ∀ {j' : Nat}, j' < L.length →
      (∃ k, j' < k ∧ k < L.length ∧ L[k]? = some .crash) →
      (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none).CrashBetween j'
        L.length := by
    rintro j' hj' ⟨k, hjk, hkL, hkcr⟩
    have hkcrZ : (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none).event k =
        some .crash := hevZof hkL hkcr
    exact ⟨k, hkcrZ, hzWF.crashIn k j' hkcrZ hjk,
      hzWF.crashOut k L.length hkcrZ ⟨tickE, hevTick⟩ hkL⟩
  have hrecvZ : ∀ i m, (Execution.ofList (L ++ tickE :: rest) (M.initDom txt)
      none).event i = some (.recv 0 m) → m.label = 0 ∧ m.payload < 2 ^ 64 := by
    intro i m hi
    by_cases hiL : i < L.length
    · have hiL' : L[i]? = some (.recv 0 m) := by
        have h2 : (L ++ tickE :: rest)[i]? = some (.recv 0 m) := hi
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
    · have h2 : (tickE :: rest)[i - L.length]? = some (.recv 0 m) := by
        have h3 : (L ++ tickE :: rest)[i]? = some (.recv 0 m) := hi
        rwa [List.getElem?_append_right (by omega : L.length ≤ i)] at h3
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : L.length ≤ i)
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
  by_cases hex : ∃ j, ∃ m, L[j]? = some (.recv 0 m) ∧ m.qid = 0 ∧
      ∀ k, j < k → k < L.length → L[k]? ≠ some .crash
  · obtain ⟨jw, msgw, hEvw, hqidw, hdfw⟩ := hex
    have hjw : jw < L.length := (List.getElem_of_getElem? hEvw).1
    obtain ⟨j0, hj0lt, hS0, hmax0⟩ := exists_max_lt_inout (n := L.length)
      (S := fun j => ∃ m, L[j]? = some (.recv 0 m) ∧ m.qid = 0 ∧
        ∀ k, j < k → k < L.length → L[k]? ≠ some .crash)
      ⟨jw, hjw, ⟨msgw, hEvw, hqidw, hdfw⟩⟩
    obtain ⟨msg0, hEv0, hqid0, hdf0⟩ := hS0
    refine ⟨{ t.atJoin (M.code txt).joinAt with
        msg := fun r => if r = 1 then some (j0, msg0) else
          (t.atJoin (M.code txt).joinAt).msg r,
        msgLab := fun r => if r = 1 then
          joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) msg0.label)
            ((t.atJoin (M.code txt).joinAt).ctlLab)
          else (t.atJoin (M.code txt).joinAt).msgLab r,
        pc := (t.atJoin (M.code txt).joinAt).pc + 1 }, ?_, ?_⟩
    · refine Silent.take 1 0 j0 msg0 (hevZof hj0lt hEv0) ?_ ?_ ?_ ?_
      · show msg0.qid = (t.atJoin (M.code txt).joinAt).reg 0
        rw [hqid0, hregA0]
      · show Hb (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none) j0
          L.length
        refine Hb.po ⟨hj0lt, .recv 0 msg0, tickE, hevZof hj0lt hEv0, hevTick,
            by rw [htick]; rfl, rfl, ?_⟩
        rw [htick]
        rfl
      · rintro ⟨k, hkcr, hk1, hk2⟩
        have hkj : j0 < k := hzWF.hbForward _ _ hk1
        have hkL : k < L.length := hzWF.hbForward _ _ hk2
        have hkcrL : L[k]? = some .crash := by
          have h2 : (L ++ tickE :: rest)[k]? = some .crash := hkcr
          rwa [List.getElem?_append_left hkL] at h2
        exact hdf0 k hkj hkL hkcrL
      · intro j' msg' hj'Ev hj'qid hj'Hb hnc'
        have hj'lt : j' < L.length := hzWF.hbForward _ _ hj'Hb
        have hj'Z : L[j']? = some (.recv 0 msg') := by
          have h2 : (L ++ tickE :: rest)[j']? = some (.recv 0 msg') := hj'Ev
          rwa [List.getElem?_append_left hj'lt] at h2
        have hdf' : ∀ k, j' < k → k < L.length → L[k]? ≠ some .crash := by
          intro k hjk hkL hkcr
          exact hnc' (hcrashBetweenZ hj'lt ⟨k, hjk, hkL, hkcr⟩)
        have hle : j' ≤ j0 := hmax0 j' hj'lt ⟨msg', hj'Z, by
          have h3 : msg'.qid = (t.atJoin (M.code txt).joinAt).reg 0 := hj'qid
          rw [hregA0] at h3
          exact h3, hdf'⟩
        by_cases heq : j' = j0
        · exact Or.inl heq
        · refine Or.inr (Hb.po ⟨?_, .recv 0 msg', .recv 0 msg0, hevZof hj'lt hj'Z,
            hevZof hj0lt hEv0, rfl, rfl, rfl⟩)
          omega
    · exact bInv_silent_inout (evs := idxList L.length (tickE :: rest)) F hrecvZ h0 hins (by
        refine Silent.take 1 0 j0 msg0 (hevZof hj0lt hEv0) ?_ ?_ ?_ ?_
        · show msg0.qid = (t.atJoin (M.code txt).joinAt).reg 0
          rw [hqid0, hregA0]
        · show Hb (Execution.ofList (L ++ tickE :: rest) (M.initDom txt) none) j0
            L.length
          refine Hb.po ⟨hj0lt, .recv 0 msg0, tickE, hevZof hj0lt hEv0, hevTick,
          by rw [htick]; rfl, rfl, ?_⟩
          rw [htick]
          rfl
        · rintro ⟨k, hkcr, hk1, hk2⟩
          have hkj : j0 < k := hzWF.hbForward _ _ hk1
          have hkL : k < L.length := hzWF.hbForward _ _ hk2
          have hkcrL : L[k]? = some .crash := by
            have h2 : (L ++ tickE :: rest)[k]? = some .crash := hkcr
            rwa [List.getElem?_append_left hkL] at h2
          exact hdf0 k hkj hkL hkcrL
        · intro j' msg' hj'Ev hj'qid hj'Hb hnc'
          have hj'lt : j' < L.length := hzWF.hbForward _ _ hj'Hb
          have hj'Z : L[j']? = some (.recv 0 msg') := by
            have h2 : (L ++ tickE :: rest)[j']? = some (.recv 0 msg') := hj'Ev
            rwa [List.getElem?_append_left hj'lt] at h2
          have hdf' : ∀ k, j' < k → k < L.length → L[k]? ≠ some .crash := by
            intro k hjk hkL hkcr
            exact hnc' (hcrashBetweenZ hj'lt ⟨k, hjk, hkL, hkcr⟩)
          have hle : j' ≤ j0 := hmax0 j' hj'lt ⟨msg', hj'Z, by
            have h3 : msg'.qid = (t.atJoin (M.code txt).joinAt).reg 0 := hj'qid
            rw [hregA0] at h3
            exact h3, hdf'⟩
          by_cases heq : j' = j0
          · exact Or.inl heq
          · refine Or.inr (Hb.po ⟨?_, .recv 0 msg', .recv 0 msg0, hevZof hj'lt hj'Z,
              hevZof hj0lt hEv0, rfl, rfl, rfl⟩)
            omega) ht
  · refine ⟨{ t.atJoin (M.code txt).joinAt with
        msg := fun r => if r = 1 then none else (t.atJoin (M.code txt).joinAt).msg r,
        msgLab := fun r => if r = 1 then
          joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) 0)
            ((t.atJoin (M.code txt).joinAt).ctlLab)
          else (t.atJoin (M.code txt).joinAt).msgLab r,
        pc := (t.atJoin (M.code txt).joinAt).pc + 1 }, ?_, ?_⟩
    · refine Silent.takeNone 1 0 ?_
      intro j' msg' hj'Ev hj'qid hj'Hb
      have hj'lt : j' < L.length := hzWF.hbForward _ _ hj'Hb
      have hj'Z : L[j']? = some (.recv 0 msg') := by
        have h2 : (L ++ tickE :: rest)[j']? = some (.recv 0 msg') := hj'Ev
        rwa [List.getElem?_append_left hj'lt] at h2
      have hqid0 : msg'.qid = 0 := by
        rw [hregA0] at hj'qid
        exact hj'qid
      by_cases hcrash : ∃ k, j' < k ∧ k < L.length ∧ L[k]? = some .crash
      · exact hcrashBetweenZ hj'lt hcrash
      · exfalso
        refine hex ⟨j', msg', hj'Z, hqid0, ?_⟩
        intro k hjk hkL hkcr
        exact hcrash ⟨k, hjk, hkL, hkcr⟩
    · exact bInv_silent_inout (evs := idxList L.length (tickE :: rest)) F hrecvZ h0 hins (by
        refine Silent.takeNone 1 0 ?_
        intro j' msg' hj'Ev hj'qid hj'Hb
        have hj'lt : j' < L.length := hzWF.hbForward _ _ hj'Hb
        have hj'Z : L[j']? = some (.recv 0 msg') := by
          have h2 : (L ++ tickE :: rest)[j']? = some (.recv 0 msg') := hj'Ev
          rwa [List.getElem?_append_left hj'lt] at h2
        have hqid0 : msg'.qid = 0 := by
          rw [hregA0] at hj'qid
          exact hj'qid
        by_cases hcrash : ∃ k, j' < k ∧ k < L.length ∧ L[k]? = some .crash
        · exact hcrashBetweenZ hj'lt hcrash
        · exfalso
          refine hex ⟨j', msg', hj'Z, hqid0, ?_⟩
          intro k hjk hkL hkcr
          exact hcrash ⟨k, hjk, hkL, hkcr⟩) ht

end Gabbro.Core.Goal.M1.Inout
