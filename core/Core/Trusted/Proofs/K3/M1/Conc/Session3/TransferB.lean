module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.DoneMainB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.AssemblyB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.TransientB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.TransferCornerB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.TransferEmitB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Transfer of a thread of the session body from an execution to the execution
  built by appending events to its event list (assignment K3-W5b r2, task 2;
  the `TransferF1B` pattern of W1e): by induction on the thread derivation,
  every constructor is rebuilt in the appended execution, whose events,
  program order, hand-overs, happens-before and timing-cell states agree with
  the original on the prefix. The only freedom is the state named by a
  still-unticked owed instruction at the end (`CtrlRel`). At a take with no
  events after it, the appended execution may instead take a latest
  crash-free answer of the prefix, with the continuation rebuilt from that
  successor by the done provider.
-/

/-- A bounded predicate with a witness has a maximal witness. -/
theorem exists_maximal_le {P : Nat → Prop} :
    ∀ {B : Nat}, (∃ j, P j ∧ j ≤ B) → (∀ j, P j → j ≤ B) →
      ∃ m, P m ∧ ∀ j, P j → j ≤ m := by
  intro B
  induction B with
  | zero =>
    intro h0 hB
    obtain ⟨j, hj, hjB⟩ := h0
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨0, hj, fun j' hj' => by have hle := hB j' hj'; omega⟩
  | succ B ih =>
    intro h0 hB
    by_cases hPB : P (B + 1)
    · exact ⟨B + 1, hPB, fun j' hj' => hB j' hj'⟩
    · have hB' : ∀ j, P j → j ≤ B := by
        intro j hj
        have hle := hB j hj
        by_cases hjB : j = B + 1
        · subst hjB
          exact absurd hj hPB
        · omega
      obtain ⟨j, hj, hjB⟩ := h0
      exact ih ⟨j, hj, by
        by_cases hjB2 : j = B + 1
        · subst hjB2
          exact absurd hj hPB
        · omega⟩ hB'

/-- The transfer of a thread of the session body under appending. -/
theorem sess_thread_transfer_append {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {h : Hw} (hc : h.cpuFaults = false) {y : Execution} (hyE : M.execsB txt h y)
    {P : List Ev → Prop}
    (hdone : ∀ {t : TCtl}, SessBInv t → ∃ tu tail, CtrlRel t tu ∧
      Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none) (M.code txt) h 0 tu
        (idxList (evList y).length tail) ∧
      (∀ e ∈ tail, SessYEvForm e) ∧ tail ≠ [] ∧ P tail) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread y (M.code txt) h 0 t evs →
      SessBInv t → (∀ p ∈ evs, y.event p.1 = some p.2) →
      ∃ tu tail, CtrlRel t tu ∧
        Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none) (M.code txt) h 0 tu
          (evs ++ idxList (evList y).length tail) ∧
        (∀ e ∈ tail, SessYEvForm e) ∧ tail ≠ [] ∧ P tail := by
  have hWF : y.WellFormed := hyE.1.1
  have hHoffY : y.handoff = canonicalHandoff y.event := hyE.1.2.2.2.2.2.2.2.2.2
  have hcls : ∀ i e, y.event i = some e → SessBEventForm e := sess_b_class F hc hyE
  have hLforms : ∀ e ∈ evList y, SessBEventForm e := sessBform_evList F hc hyE
  have hdomZ : ∀ (tail : List Ev), (∀ e ∈ tail, SessYEvForm e) → ∀ i,
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).DomainAt 0 i 0 :=
    fun tail ht i => sess_domainAt_append (F.domainsF 0) hLforms ht i
  have huarchEq : ∀ (tail : List Ev) (j : Nat), j ≤ y.size → ∀ cell,
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).uarchAt j cell =
        y.uarchAt j cell :=
    fun tail j hj cell => uarchAt_eq_of_event_eq
      (fun k hk => sess_ofList_append_event hWF tail hk) j hj cell
  have hlt_of_event : ∀ {i : Nat} {e : Ev}, y.event i = some e → i < y.size :=
    fun {i} {e} hi => (hWF.domain i).mp (by rw [hi]; exact Option.isSome_some)
  have hlen : (evList y).length = y.size := length_evList hWF
  have hnowY : ∀ (c : Ctx) (j : Nat) (m : Message), y.event j = some (.recv c m) →
      m.label = 0 ∧ m.payload < 2 ^ 64 := by
    intro c j m hj
    obtain ⟨h1, h2⟩ := hyE.2.2.1 j c m hj
    rw [labelOfText_eq_qlabel, F.qlabelF] at h1
    exact ⟨h1, h2⟩
  have hn : ∀ (tail : List Ev) (evs : List (Nat × Ev)),
      nextIndex (Execution.ofList (evList y ++ tail) (M.initDom txt) none)
          (evs ++ idxList (evList y).length tail) = nextIndex y evs := by
    intro tail evs
    cases evs with
    | nil =>
      cases tail with
      | nil =>
        simp only [nextIndex, idxList, ofList_size, List.append_nil, length_evList hWF]
      | cons e0 tail0 =>
        simp only [nextIndex, idxList, List.nil_append, length_evList hWF]
    | cons p rest => rfl
  intro t evs hth
  induction hth with
  | @done t =>
    intro ht _
    obtain ⟨tu, tail, h1, h2, h3, h4, h5⟩ := hdone ht
    exact ⟨tu, tail, h1, h2, h3, h4, h5⟩
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro ht hev
    have ht' : SessBInv t := ht
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    have hdm0 : dm = 0 := sess_domainAt_zero F hc hyE _ dm hdm
    subst hdm0
    have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
      hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
      F.instrCases t.pc ins hins
    · rw [rins] at hs
      cases hs
    · -- Take.
      subst rins
      by_cases hEvEmpty : evs = []
      · exact sess_thread_transfer_take_corner F hc hyE hdone (w := w) ht' hpc1 hown hEvEmpty
      · -- Normal: the take step has events after it.
        obtain ⟨p0, evs1, rfl⟩ : ∃ p0 evs1, evs = p0 :: evs1 :=
          List.exists_cons_of_ne_nil hEvEmpty
        have hnp0 : nextIndex y (p0 :: evs1) < y.size := by
          have hmem : p0 ∈ p0 :: evs1 := List.mem_cons_self
          exact hlt_of_event (hev p0 hmem)
        cases hs with
        | take m q j msg hevJ hqidJ hHbJ hncJ hmaxJ =>
          set t'take : TCtl := { t.atJoin (M.code txt).joinAt with
            msg := (fun r => if r = 1 then some (j, msg) else
              (t.atJoin (M.code txt).joinAt).msg r),
            msgLab := (fun r => if r = 1 then
              joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).msgLab r),
            pc := (t.atJoin (M.code txt).joinAt).pc + 1 } with ht'takedef
          have hsucc : SessBInv { t'take with owed := some ⟨Instr.take 1 0,
              t.view (Instr.take 1 0), t.touchOf t'take (Instr.take 1 0), h.timingCell 0,
              w, false⟩ } :=
            sessBInv_silent_take ht' hpc1 (fun j msg hj => hnowY 0 j msg hj)
              (Silent.take 1 0 j msg hevJ hqidJ hHbJ hncJ hmaxJ) (dm := 0) (w := w)
              (j := j) (msg := msg)
          obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc hev
          have hj : j < y.size := hlt_of_event hevJ
          have hevZ : (evList y ++ tail')[j]? = some (.recv 0 msg) := by
            rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hj)]
            obtain ⟨e, he, hi'⟩ := getElem_evList hWF hj
            have hee : e = Ev.recv 0 msg := Option.some.inj (he.symm.trans hevJ)
            rw [hee] at hi'
            exact hi'
          have hevN : (evList y ++ tail')[(evList y).length]? =
              some (tail'.getD 0 .crash) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self]
            cases tail' with
            | nil => exact absurd rfl htailne
            | cons e0 tail0 =>
              simp only [List.getElem?_cons_zero, List.getD_cons_zero]
          have hsZ : Silent (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
              h.hash 0 (nextIndex y (p0 :: evs1)) (t.atJoin (M.code txt).joinAt)
              (Instr.take 1 0) t'take :=
            Silent.take 1 0 j msg hevZ hqidJ
              (by
                rw [← hn tail' (p0 :: evs1)]
                exact sess_hb_append hWF hcls hHoffY hj hnp0 hHbJ)
              (by
                rintro ⟨k, hkEv, hk1, hk2⟩
                have hklt : k < y.size := Nat.lt_trans
                  ((ofList_wellFormed_any (evs := evList y ++ tail')
                    (dom := M.initDom txt) (dur := none)).hbForward _ _ hk2) hnp0
                have hkj : j < k := (ofList_wellFormed_any (evs := evList y ++ tail')
                  (dom := M.initDom txt) (dur := none)).hbForward _ _ hk1
                have hkEvL : y.event k = some .crash := by
                  have h2 : (evList y ++ tail')[k]? = some .crash := hkEv
                  rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hklt)] at h2
                  obtain ⟨e, he, hi'⟩ := getElem_evList hWF hklt
                  rw [he, Option.some.inj (hi'.symm.trans h2)]
                exact hncJ ⟨k, hkEvL,
                  sess_hb_append_rev hWF hcls hHoffY hj hklt hk1,
                  sess_hb_append_rev hWF hcls hHoffY hklt hnp0 hk2⟩)
              (fun j'' msg'' hev'' hqid'' hHb'' hnc'' => by
                have hj''lt : j'' < y.size := Nat.lt_trans
                  ((ofList_wellFormed_any (evs := evList y ++ tail')
                    (dom := M.initDom txt) (dur := none)).hbForward _ _ hHb'') hnp0
                have hevL : y.event j'' = some (.recv 0 msg'') := by
                  have h2 : (evList y ++ tail')[j'']? = some (.recv 0 msg'') := hev''
                  rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hj''lt)] at h2
                  obtain ⟨e, he, hi'⟩ := getElem_evList hWF hj''lt
                  rw [he, Option.some.inj (hi'.symm.trans h2)]
                have hHbY : Hb y j'' (nextIndex y (p0 :: evs1)) :=
                  sess_hb_append_rev hWF hcls hHoffY hj''lt hnp0 hHb''
                have hncY : ¬ y.CrashBetween j'' (nextIndex y (p0 :: evs1)) := by
                  rintro ⟨k, hkEv, hk1, hk2⟩
                  have hklt : k < y.size := Nat.lt_trans (hWF.hbForward _ _ hk2) hnp0
                  have hevK : (evList y ++ tail')[k]? = some .crash := by
                    rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hklt)]
                    obtain ⟨e, he, hi'⟩ := getElem_evList hWF hklt
                    rw [Option.some.inj (he.symm.trans hkEv)] at hi'
                    exact hi'
                  exact hnc'' ⟨k, hevK,
                    sess_hb_append hWF hcls hHoffY hj''lt hklt hk1,
                    sess_hb_append hWF hcls hHoffY hklt hnp0 hk2⟩
                rcases hmaxJ j'' msg'' hevL hqid'' hHbY hncY with rfl | hHbJJ
                · exact Or.inl rfl
                · exact Or.inr (sess_hb_append hWF hcls hHoffY hj''lt hj hHbJJ))
          have hinstr : (M.code txt).instr t.pc = some (Instr.take 1 0) := by
            rw [hpc1]
            exact F.instrTake
          rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
            hcellEq, htuEq, -⟩
          · exact ⟨t, tail', Or.inl rfl,
              Thread.silent 0 w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
          · have hp1 : p1 = ⟨Instr.take 1 0, t.view (Instr.take 1 0),
                t.touchOf t'take (Instr.take 1 0), h.timingCell 0, w, false⟩ :=
              (Option.some.inj hs1).symm
            subst hp1
            have hp2 : p2 = ⟨Instr.take 1 0, t.view (Instr.take 1 0),
                t.touchOf t'take (Instr.take 1 0), h.timingCell 0, p2.w, false⟩ := by
              cases p2 with
              | mk pi pv pt pcell pw ptk =>
                simp only [Pending.mk.injEq]
                refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
                exact htkEq.symm
            rw [htuEq, hp2] at hth'
            exact ⟨t, tail', Or.inl rfl,
              Thread.silent 0 p2.w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
        | takeNone m q hcond =>
          set t'none2 : TCtl := { t.atJoin (M.code txt).joinAt with
            msg := (fun r => if r = 1 then none else
              (t.atJoin (M.code txt).joinAt).msg r),
            msgLab := (fun r => if r = 1 then
              joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).msgLab r),
            pc := (t.atJoin (M.code txt).joinAt).pc + 1 } with ht'none2def
          have hsucc : SessBInv { t'none2 with owed := some ⟨Instr.take 1 0,
              t.view (Instr.take 1 0), t.touchOf t'none2 (Instr.take 1 0), h.timingCell 0,
              w, false⟩ } :=
            sessBInv_silent_take ht' hpc1 (fun j msg hj => hnowY 0 j msg hj)
              (Silent.takeNone 1 0 hcond) (dm := 0) (w := w) (j := 0) (msg := ⟨0, 0, 0⟩)
          obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc hev
          have hsZ : Silent (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
              h.hash 0 (nextIndex y (p0 :: evs1)) (t.atJoin (M.code txt).joinAt)
              (Instr.take 1 0) t'none2 :=
            Silent.takeNone 1 0 (fun j'' msg'' hev'' hqid'' hHb'' => by
              have hj''lt : j'' < y.size := Nat.lt_trans
                ((ofList_wellFormed_any (evs := evList y ++ tail')
                  (dom := M.initDom txt) (dur := none)).hbForward _ _ hHb'') hnp0
              have hevL : y.event j'' = some (.recv 0 msg'') := by
                have h2 : (evList y ++ tail')[j'']? = some (.recv 0 msg'') := hev''
                rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hj''lt)] at h2
                obtain ⟨e, he, hi'⟩ := getElem_evList hWF hj''lt
                rw [he, Option.some.inj (hi'.symm.trans h2)]
              have hHbY : Hb y j'' (nextIndex y (p0 :: evs1)) :=
                sess_hb_append_rev hWF hcls hHoffY hj''lt hnp0 hHb''
              obtain ⟨k, hkEv, hk1, hk2⟩ := hcond j'' msg'' hevL hqid'' hHbY
              have hklt : k < y.size := Nat.lt_trans (hWF.hbForward _ _ hk2) hnp0
              have hevK : (evList y ++ tail')[k]? = some .crash := by
                rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hklt)]
                obtain ⟨e, he, hi'⟩ := getElem_evList hWF hklt
                rw [Option.some.inj (he.symm.trans hkEv)] at hi'
                exact hi'
              exact ⟨k, hevK,
                sess_hb_append hWF hcls hHoffY hj''lt hklt hk1,
                sess_hb_append hWF hcls hHoffY hklt hnp0 hk2⟩)
          have hinstr : (M.code txt).instr t.pc = some (Instr.take 1 0) := by
            rw [hpc1]
            exact F.instrTake
          rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
            hcellEq, htuEq, -⟩
          · exact ⟨t, tail', Or.inl rfl,
              Thread.silent 0 w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
          · have hp1 : p1 = ⟨Instr.take 1 0, t.view (Instr.take 1 0),
                t.touchOf t'none2 (Instr.take 1 0), h.timingCell 0, w, false⟩ :=
              (Option.some.inj hs1).symm
            subst hp1
            have hp2 : p2 = ⟨Instr.take 1 0, t.view (Instr.take 1 0),
                t.touchOf t'none2 (Instr.take 1 0), h.timingCell 0, p2.w, false⟩ := by
              cases p2 with
              | mk pi pv pt pcell pw ptk =>
                simp only [Pending.mk.injEq]
                refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
                exact htkEq.symm
            rw [htuEq, hp2] at hth'
            exact ⟨t, tail', Or.inl rfl,
              Thread.silent 0 p2.w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
    · -- Payload read.
      subst rins
      have hsucc := sessBInv_silent_msgPayload ht' hpc1 hs (dm := 0) (w := w)
      cases hs with
      | msgPayload r m =>
        set t'msg : TCtl := ((t.atJoin (M.code txt).joinAt).put 2
          (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.payload)
          (joinLabel (joinLabel (((t.atJoin (M.code txt).joinAt).msg 1).elim 0
            fun p => p.2.label) ((t.atJoin (M.code txt).joinAt).msgLab 1))
            ((t.atJoin (M.code txt).joinAt).ctlLab))).next with ht'msgdef
        obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc hev
        have hsZ : Silent (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
            h.hash 0 (nextIndex (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
              (evs ++ idxList (evList y).length tail')) (t.atJoin (M.code txt).joinAt)
            (Instr.msgPayload 2 1) t'msg :=
          Silent.msgPayload 2 1
        have hinstr : (M.code txt).instr t.pc = some (Instr.msgPayload 2 1) := by
          rw [hpc1]
          exact F.instrMsg
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
          hcellEq, htuEq, -⟩
        · exact ⟨t, tail', Or.inl rfl,
            Thread.silent 0 w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
        · have hp1 : p1 = ⟨Instr.msgPayload 2 1, t.view (Instr.msgPayload 2 1),
              t.touchOf t'msg (Instr.msgPayload 2 1), h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨Instr.msgPayload 2 1, t.view (Instr.msgPayload 2 1),
              t.touchOf t'msg (Instr.msgPayload 2 1), h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
              exact htkEq.symm
          rw [htuEq, hp2] at hth'
          exact ⟨t, tail', Or.inl rfl,
            Thread.silent 0 p2.w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
    · rw [rins] at hs
      cases hs
    · -- Jump.
      subst rins
      have hsucc := sessBInv_silent_jump ht' hs (dm := 0) (w := w)
      cases hs with
      | jump k =>
        set t'jump : TCtl := { t.atJoin (M.code txt).joinAt with pc := 2 } with ht'jumpdef
        obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc hev
        have hsZ : Silent (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
            h.hash 0 (nextIndex (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
              (evs ++ idxList (evList y).length tail')) (t.atJoin (M.code txt).joinAt)
            (Instr.jump 2) t'jump :=
          Silent.jump 2
        have hinstr : (M.code txt).instr t.pc = some (Instr.jump 2) := by
          rw [hpc1]
          exact F.instrJump
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
          hcellEq, htuEq, -⟩
        · exact ⟨t, tail', Or.inl rfl,
            Thread.silent 0 w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
        · have hp1 : p1 = ⟨Instr.jump 2, t.view (Instr.jump 2),
              t.touchOf t'jump (Instr.jump 2), h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨Instr.jump 2, t.view (Instr.jump 2),
              t.touchOf t'jump (Instr.jump 2), h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
              exact htkEq.symm
          rw [htuEq, hp2] at hth'
          exact ⟨t, tail', Or.inl rfl,
            Thread.silent 0 p2.w hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht hev
    exact sess_thread_transfer_emit F hc hyE hown hins hem hdm ht hev ih
  | @tick t pd i evs hown htk hu hsub ih =>
    intro ht hev
    have ht' : SessBInv t := ht
    have hsucc : SessBInv { t with owed := some { pd with ticked := true } } :=
      sessBInv_tick ht' hown htk
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc (fun pp hp =>
      hev pp (List.mem_cons_of_mem _ hp))
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.tick 0 (h.dur pd.ins pd.w pd.view) pd.ins.readsArrival)
        List.mem_cons_self)
    have huZ : (Execution.ofList (evList y ++ tail') (M.initDom txt) none).uarchAt i pd.cell =
        pd.w := by
      rw [huarchEq tail' i hi.le pd.cell]
      exact hu
    rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
      htuEq, hwEq⟩
    · exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hY', htailne, hP'⟩
    · have hp1 : p1 = { pd with ticked := true } := (Option.some.inj hs1).symm
      subst hp1
      have hp2 : p2 = { pd with ticked := true } := by
        cases p2 with
        | mk pi pv pt pcell pw ptk =>
          simp only [Pending.mk.injEq]
          exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, hwEq rfl, htkEq.symm⟩
      rw [htuEq, hp2] at hth'
      exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hY', htailne, hP'⟩
  | @touch t pd i evs hown htk hsub ih =>
    intro ht hev
    have ht' : SessBInv t := ht
    have hsucc : SessBInv { t with owed := none } := sessBInv_touch ht' hown htk
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc (fun pp hp =>
      hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = { t with owed := none } := ctrlRel_of_owed_none rfl hrel'
    rw [htu] at hth'
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.touch 0 pd.cell (h.touch (y.uarchAt i pd.cell) pd.ins pd.touch))
        List.mem_cons_self)
    refine ⟨t, tail', Or.inl rfl, ?_, hY', htailne, hP'⟩
    rw [← huarchEq tail' i hi.le pd.cell]
    exact Thread.touch hown htk hth'
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htrans hsub ih =>
    intro ht hev
    have ht' : SessBInv t := ht
    have hdm0 : dm = 0 := sess_domainAt_zero F hc hyE _ dm hdom
    subst hdm0
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih ht' (fun pp hp =>
      hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = t := ctrlRel_of_owed_none hown hrel'
    rw [htu] at hth'
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.spec 0 pc n (h.timingCell 0) w sc ds) List.mem_cons_self)
    have htr := sess_transientB_transfer_append F hc hyE hY' hi htrans
      (t2 := { t with pc := pc }) rfl
      (fun r => rfl) (fun r => rfl) (fun r => rfl) (fun r => rfl) rfl rfl
      (fun r => rfl) (fun r => rfl)
    rw [← huarchEq tail' i hi.le (h.timingCell 0)] at htr
    exact ⟨t, tail', Or.inl rfl,
      Thread.spec 0 hown (hdomZ _ hY' _) hpcEq hn htr hth', hY', htailne, hP'⟩
  | @answer t i m evs hsub ih =>
    intro ht hev
    have ht' : SessBInv t := ht
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih ht' (fun pp hp =>
      hev pp (List.mem_cons_of_mem _ hp))
    exact ⟨tu', tail', hrel', Thread.answer hth', hY', htailne, hP'⟩
  | @crash t i evs hsub ih =>
    intro ht hev
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih (sessBInv_init F 0)
      (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = TCtl.init (M.code txt) 0 := ctrlRel_init hrel'
    rw [htu] at hth'
    exact ⟨t, tail', Or.inl rfl, Thread.crash hth', hY', htailne, hP'⟩
  | @glitch t i r v hh evs hg hown hsub ih =>
    intro _ _
    rw [hc] at hg
    cases hg
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases t.pc .stop hins <;> cases heq

end Gabbro.Core.Goal.M1.Session
