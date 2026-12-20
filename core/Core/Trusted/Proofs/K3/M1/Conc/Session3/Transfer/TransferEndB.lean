module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.Transfer.TransferEmitEndB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The end-state transfer of a thread of the session body over machine B
  (assignment K3-W5b r2, task 1): a thread that follows its events from the
  initial control to a control at the take owing nothing (as a waiting
  context stands) transfers to the appended execution with the continuation
  supplied at that end control alone, for any tail predicate. The appended
  thread is rebuilt constructor by constructor over the appended execution;
  the corner at a take with no events after it cannot arise, since the
  end control stands at the take owing nothing, after the take step of such
  a corner the control would owe the take and stand past it.
  -/

/-- A control owing no branches at any join address is unchanged by joining. -/
theorem sess_atJoin_eq_of_ctl_nil {t : TCtl} (hctl : t.ctl = []) (j : Nat → Option Nat) :
    t.atJoin j = t := by
  cases t with
  | mk pc reg cap msg lab capLab msgLab ctl rel owed =>
    have hctl' : ctl = [] := hctl
    simp only [TCtl.atJoin, hctl', List.filter_nil]

/-- A silent step over the plain control, as `Visits` reads it, rebuilds the
    thread step over the joined control of `Thread.silent` when the control
    owes no join branches. -/
theorem sess_thread_silent_of_plain {x : Execution} {code : Code} {hw : Hw} {c : Ctx}
    {t t' : TCtl} {ins : Instr} {evs : List (Nat × Ev)} {dm w : Nat}
    (hctl : t.ctl = []) (hown : t.owed = none) (hins : code.instr t.pc = some ins)
    (hs : Silent x hw.hash c (nextIndex x evs) t ins t')
    (hdm : x.DomainAt c (nextIndex x evs) dm)
    (hsub : Thread x code hw c { t' with owed := some ⟨ins, t.view ins,
      t.touchOf t' ins, hw.timingCell dm, w, false⟩ } evs) :
    Thread x code hw c t evs := by
  rw [← sess_atJoin_eq_of_ctl_nil hctl code.joinAt] at hs hsub
  exact Thread.silent dm w hown hins hs hdm hsub

/-- The end-state transfer of a thread of the session body under appending. -/
theorem sess_thread_transfer_append_end {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {h : Hw} (hc : h.cpuFaults = false) {y : Execution} (hyE : M.execsB txt h y)
    {P : List Ev → Prop}
    (hdone_end : ∀ {t : TCtl}, SessBInv base t → t.owed = none → t.pc = 2 →
      ∃ tu tail, CtrlRel t tu ∧
        Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none) (M.code txt) h 0 tu
          (idxList (evList y).length tail) ∧
        (∀ e ∈ tail, SessYEvForm e) ∧ tail ≠ [] ∧ P tail) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)} {u : TCtl} {rest : List (Nat × Ev)},
      Visits y (M.code txt) h 0 t evs u rest → rest = [] →
      SessBInv base t → (∀ p ∈ evs, y.event p.1 = some p.2) →
      u.owed = none → u.pc = 2 →
      ∃ tu tail, CtrlRel t tu ∧
        Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none) (M.code txt) h 0 tu
          (evs ++ idxList (evList y).length tail) ∧
        (∀ e ∈ tail, SessYEvForm e) ∧ tail ≠ [] ∧ P tail := by
  have hWF : y.WellFormed := hyE.1.1
  have hHoffY : y.handoff = canonicalHandoff y.event := hyE.1.2.2.2.2.2.2.2.2.2.2.2
  have hcls : ∀ i e, y.event i = some e → SessBEventForm base e := sess_b_class F hc hyE
  have hLforms : ∀ e ∈ evList y, SessBEventForm base e := sessBform_evList F hc hyE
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
  intro t evs u rest hvs
  induction hvs with
  | @here t evs hth =>
    intro hrest ht _ huo hupc
    subst hrest
    obtain ⟨tu, tail, hrel, hth, hY, htailne, hP⟩ := hdone_end ht huo hupc
    exact ⟨tu, tail, hrel, hth, hY, htailne, hP⟩
  | @silent t t' u ins evs rest dm w hown hins hs hdm hsub ih =>
    intro hrest ht hev huo hupc
    have ht' : SessBInv base t := ht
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
      cases evs with
      | nil =>
        exfalso
        cases hsub with
        | here => cases huo
        | silent dm2 w2 hown2 hins2 hs2 hdm2 hsub2 => cases hown2
      | cons p0 evs1 =>
        have hnp0 : nextIndex y (p0 :: evs1) < y.size := by
          have hmem : p0 ∈ p0 :: evs1 := List.mem_cons_self
          exact hlt_of_event (hev p0 hmem)
        cases hs with
        | take m q j msg hevJ hqidJ hHbJ hncJ hmaxJ =>
          set t'take : TCtl := { t with
            msg := (fun r => if r = 1 then some (j, msg) else t.msg r),
            msgLab := (fun r => if r = 1 then
              joinLabel (joinLabel (t.lab 0) msg.label) t.ctlLab
              else t.msgLab r),
            pc := t.pc + 1 } with ht'takedef
          have hs' : Silent y h.hash 0 (nextIndex y (p0 :: evs1))
              (t.atJoin (M.code txt).joinAt) (Instr.take 1 0) t'take := by
            rw [sess_atJoin_eq_of_ctl_nil hctl]
            exact Silent.take 1 0 j msg hevJ hqidJ hHbJ hncJ hmaxJ
          have hsucc : SessBInv { t'take with owed := some ⟨Instr.take 1 0,
              t.view (Instr.take 1 0), t.touchOf t'take (Instr.take 1 0), h.timingCell 0,
              w, false⟩ } :=
            sessBInv_silent_take ht' hpc1 (fun j msg hj => hnowY 0 j msg hj)
              hs' (dm := 0) (w := w) (j := j) (msg := msg)
          obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hrest hsucc hev huo hupc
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
              h.hash 0 (nextIndex y (p0 :: evs1)) t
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
              sess_thread_silent_of_plain hctl hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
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
              sess_thread_silent_of_plain hctl hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
        | takeNone m q hcond =>
          set t'none2 : TCtl := { t with
            msg := (fun r => if r = 1 then none else t.msg r),
            msgLab := (fun r => if r = 1 then
              joinLabel (joinLabel (t.lab 0) 0) t.ctlLab
              else t.msgLab r),
            pc := t.pc + 1 } with ht'none2def
          have hs' : Silent y h.hash 0 (nextIndex y (p0 :: evs1))
              (t.atJoin (M.code txt).joinAt) (Instr.take 1 0) t'none2 := by
            rw [sess_atJoin_eq_of_ctl_nil hctl]
            exact Silent.takeNone 1 0 hcond
          have hsucc : SessBInv { t'none2 with owed := some ⟨Instr.take 1 0,
              t.view (Instr.take 1 0), t.touchOf t'none2 (Instr.take 1 0), h.timingCell 0,
              w, false⟩ } :=
            sessBInv_silent_take ht' hpc1 (fun j msg hj => hnowY 0 j msg hj)
              hs' (dm := 0) (w := w) (j := 0) (msg := ⟨0, 0, 0⟩)
          obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hrest hsucc hev huo hupc
          have hsZ : Silent (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
              h.hash 0 (nextIndex y (p0 :: evs1)) t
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
              sess_thread_silent_of_plain hctl hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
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
              sess_thread_silent_of_plain hctl hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
    · -- Payload read.
      subst rins
      cases evs with
      | nil =>
        exfalso
        cases hsub with
        | here => cases huo
        | silent dm2 w2 hown2 hins2 hs2 hdm2 hsub2 => cases hown2
      | cons p0 evs1 =>
        set t'msg : TCtl := (t.put 2
          ((t.msg 1).elim 0 fun p => p.2.payload)
          (joinLabel (joinLabel ((t.msg 1).elim 0
            fun p => p.2.label) (t.msgLab 1))
            t.ctlLab)).next with ht'msgdef
        have hs' : Silent y h.hash 0 (nextIndex y evs)
            (t.atJoin (M.code txt).joinAt) (Instr.msgPayload 2 1) t'msg := by
          rw [sess_atJoin_eq_of_ctl_nil hctl]
          exact Silent.msgPayload 2 1
        have hsucc := sessBInv_silent_msgPayload ht' hpc1 hs' (dm := 0) (w := w)
        cases hs with
        | msgPayload r m =>
          obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hrest hsucc hev huo hupc
          have hsZ : Silent (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
              h.hash 0 (nextIndex (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
                ((p0 :: evs1) ++ idxList (evList y).length tail')) t
              (Instr.msgPayload 2 1) t'msg :=
            Silent.msgPayload 2 1
          have hinstr : (M.code txt).instr t.pc = some (Instr.msgPayload 2 1) := by
            rw [hpc1]
            exact F.instrMsg
          rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
            hcellEq, htuEq, -⟩
          · exact ⟨t, tail', Or.inl rfl,
              sess_thread_silent_of_plain hctl hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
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
              sess_thread_silent_of_plain hctl hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
    · rw [rins] at hs
      cases hs
    · -- Jump.
      subst rins
      cases evs with
      | nil =>
        exfalso
        cases hsub with
        | here => cases huo
        | silent dm2 w2 hown2 hins2 hs2 hdm2 hsub2 => cases hown2
      | cons p0 evs1 =>
        set t'jump : TCtl := { t with pc := base + 1 } with ht'jumpdef
        have hs' : Silent y h.hash 0 (nextIndex y evs)
            (t.atJoin (M.code txt).joinAt) (Instr.jump (base + 1)) t'jump := by
          rw [sess_atJoin_eq_of_ctl_nil hctl]
          exact Silent.jump (base + 1)
        have hsucc := sessBInv_silent_jump ht' hs' (dm := 0) (w := w)
        cases hs with
        | jump k =>
          obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hrest hsucc hev huo hupc
          have hsZ : Silent (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
              h.hash 0 (nextIndex (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
                ((p0 :: evs1) ++ idxList (evList y).length tail')) t
              (Instr.jump (base + 1)) t'jump :=
            Silent.jump (base + 1)
          have hinstr : (M.code txt).instr t.pc = some (Instr.jump (base + 1)) := by
            rw [hpc1]
            exact F.instrJump
          rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
            hcellEq, htuEq, -⟩
          · exact ⟨t, tail', Or.inl rfl,
              sess_thread_silent_of_plain hctl hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
          · have hp1 : p1 = ⟨Instr.jump (base + 1), t.view (Instr.jump (base + 1)),
                t.touchOf t'jump (Instr.jump (base + 1)), h.timingCell 0, w, false⟩ :=
              (Option.some.inj hs1).symm
            subst hp1
            have hp2 : p2 = ⟨Instr.jump (base + 1), t.view (Instr.jump (base + 1)),
                t.touchOf t'jump (Instr.jump (base + 1)), h.timingCell 0, p2.w, false⟩ := by
              cases p2 with
              | mk pi pv pt pcell pw ptk =>
                simp only [Pending.mk.injEq]
                refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
                exact htkEq.symm
            rw [htuEq, hp2] at hth'
            exact ⟨t, tail', Or.inl rfl,
              sess_thread_silent_of_plain hctl hown hinstr hsZ (hdomZ _ hY' _) hth', hY', htailne, hP'⟩
  | @emit t t' u ins i e evs rest dm w hown hins hem hdm hsub ih =>
    intro hrest ht hev huo hupc
    have hctl : t.ctl = [] := ht.2.2.2.2.1
    have hem' : Emits y h (fun ins' => h.dur ins' w (t.view ins')) 0 i
        (t.atJoin (M.code txt).joinAt) ins e t' := by
      rw [sess_atJoin_eq_of_ctl_nil hctl]
      exact hem
    exact sess_thread_transfer_emit_end F hc hyE hown hins hem' hdm ht hev
      (fun hs hev' => ih hrest hs hev' huo hupc)
  | @tick t u pd i evs rest hown htk hu hsub ih =>
    intro hrest ht hev huo hupc
    have ht' : SessBInv base t := ht
    have hsucc : SessBInv { t with owed := some { pd with ticked := true } } :=
      sessBInv_tick ht' hown htk
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hrest hsucc (fun pp hp =>
      hev pp (List.mem_cons_of_mem _ hp)) huo hupc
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
  | @touch t u pd i evs rest hown htk hsub ih =>
    intro hrest ht hev huo hupc
    have ht' : SessBInv base t := ht
    have hsucc : SessBInv { t with owed := none } := sessBInv_touch ht' hown htk
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hrest hsucc (fun pp hp =>
      hev pp (List.mem_cons_of_mem _ hp)) huo hupc
    have htu : tu' = { t with owed := none } := ctrlRel_of_owed_none rfl hrel'
    rw [htu] at hth'
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.touch 0 pd.cell (h.touch (y.uarchAt i pd.cell) pd.ins pd.touch))
        List.mem_cons_self)
    refine ⟨t, tail', Or.inl rfl, ?_, hY', htailne, hP'⟩
    rw [← huarchEq tail' i hi.le pd.cell]
    exact Thread.touch hown htk hth'
  | @spec t u i pc n w ds sc evs rest dm hown hdom hpcEq hn htrans hsub ih =>
    intro hrest ht hev huo hupc
    have ht' : SessBInv base t := ht
    have hdm0 : dm = 0 := sess_domainAt_zero F hc hyE _ dm hdom
    subst hdm0
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hrest ht' (fun pp hp =>
      hev pp (List.mem_cons_of_mem _ hp)) huo hupc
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
  | @answer t u i m evs rest hsub ih =>
    intro hrest ht hev huo hupc
    have ht' : SessBInv base t := ht
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hrest ht' (fun pp hp =>
      hev pp (List.mem_cons_of_mem _ hp)) huo hupc
    exact ⟨tu', tail', hrel', Thread.answer hth', hY', htailne, hP'⟩
  | @crash t u i evs rest hsub ih =>
    intro hrest ht hev huo hupc
    obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hrest (sessBInv_init F 0)
      (fun pp hp => hev pp (List.mem_cons_of_mem _ hp)) huo hupc
    have htu : tu' = TCtl.init (M.code txt) 0 := ctrlRel_init hrel'
    rw [htu] at hth'
    exact ⟨t, tail', Or.inl rfl, Thread.crash hth', hY', htailne, hP'⟩
  | @glitch t u i r v hh evs rest hg hown hsub ih =>
    intro _ _ _ _ _
    rw [hc] at hg
    cases hg
  | @stopCrash t u i k evs rest rest' dm hown hins hdom htail hsub ih =>
    intro _ _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases t.pc .stop hins <;> cases heq

end Gabbro.Core.Goal.M1.Session
