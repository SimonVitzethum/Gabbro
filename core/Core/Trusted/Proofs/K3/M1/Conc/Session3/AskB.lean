module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.RunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Asks in a thread of the session body over machine B (assignment K3-W5b, task
  3, for the `AskOnce` conjunct of `BGuarantees`): an ask stands only at the
  start of a segment (address `1`, nothing owed) or after a crash in the same
  thread list, and at an ask the thread splits into the ask and a continuation
  that already owes its tick. Hence at most one ask stands in each segment.
-/

/-- The ask properties of a thread of the session body. -/
theorem thread_ask_props {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    (hrecv : ∀ (c : Ctx) (j : Nat) (m : Message), x.event j = some (.recv c m) →
      m.label = 0 ∧ m.payload < 2 ^ 64) {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw c t evs →
      SessBInv t →
      (∀ p ∈ evs, p.2 = .ask c 0 → (t.pc = 1 ∧ t.owed = none) ∨
        ∃ pre suf qq, evs = pre ++ qq :: suf ∧ qq.2 = .crash ∧ p ∈ suf) ∧
      (∀ p ∈ evs, p.2 = .ask c 0 → ∃ pre t2 evs2, evs = pre ++ p :: evs2 ∧
        Thread x (M.code txt) hw c t2 evs2 ∧ SessBInv t2 ∧ t2.owed ≠ none) := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _
    refine ⟨fun _ hq _ => ?_, fun _ hq _ => ?_⟩ <;> cases hq
  | @silent t t' ins evs dm w hown hins hs hdm hcont ih =>
    intro ht
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
      simp only [TCtl.atJoin, hctl, List.filter_nil]
    have hctlLab := sessBInv_ctlLab (C := M.code txt) hctl
    have hlab0' : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
    have hmsgLab1' : (t.atJoin (M.code txt).joinAt).msgLab 1 = 0 := hmsgLab 1
    have hcontra : ∀ hinv' : SessBInv (({t' with owed :=
        (some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩)} : TCtl)),
        (∀ p ∈ evs, p.2 = .ask c 0 →
          (({t' with owed := (some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm,
            w, false⟩)} : TCtl).pc = 1 ∧
            ({t' with owed := (some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm,
              w, false⟩)} : TCtl).owed = none) ∨
          ∃ pre suf qq, evs = pre ++ qq :: suf ∧ qq.2 = .crash ∧ p ∈ suf) ∧
        (∀ p ∈ evs, p.2 = .ask c 0 → ∃ pre t2 evs2, evs = pre ++ p :: evs2 ∧
          Thread x (M.code txt) hw c t2 evs2 ∧ SessBInv t2 ∧ t2.owed ≠ none) := by
      intro hinv'
      obtain ⟨ihA, ihD⟩ := ih hinv'
      refine ⟨fun p hp hpask => ?_, fun p hp hpask => ihD p hp hpask⟩
      rcases ihA p hp hpask with hleft | hright
      · cases hleft.2
      · exact Or.inr hright
    have htr : ∀ {u : TCtl}, u.owed ≠ none →
        ((∀ p ∈ evs, p.2 = .ask c 0 → (u.pc = 1 ∧ u.owed = none) ∨
          ∃ pre suf qq, evs = pre ++ qq :: suf ∧ qq.2 = .crash ∧ p ∈ suf) ∧
        (∀ p ∈ evs, p.2 = .ask c 0 → ∃ pre t2 evs2, evs = pre ++ p :: evs2 ∧
          Thread x (M.code txt) hw c t2 evs2 ∧ SessBInv t2 ∧ t2.owed ≠ none)) →
        (∀ p ∈ evs, p.2 = .ask c 0 → (t.pc = 1 ∧ t.owed = none) ∨
          ∃ pre suf qq, evs = pre ++ qq :: suf ∧ qq.2 = .crash ∧ p ∈ suf) ∧
        (∀ p ∈ evs, p.2 = .ask c 0 → ∃ pre t2 evs2, evs = pre ++ p :: evs2 ∧
          Thread x (M.code txt) hw c t2 evs2 ∧ SessBInv t2 ∧ t2.owed ≠ none) := by
      intro u hu h
      obtain ⟨hA, hD⟩ := h
      refine ⟨fun p hp hpask => ?_, fun p hp hpask => hD p hp hpask⟩
      rcases hA p hp hpask with hleft | hright
      · exact (hu hleft.2).elim
      · exact Or.inr hright
    rcases howed with ⟨-, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) :=
        F.instrCases _ _ hins
      · rw [rins] at hs
        cases hs
      · rw [rins] at hs
        cases hs with
        | take m q j msg hev hqid _ _ =>
          have hreg0 : t.reg 0 = 0 := hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
          have hqid0 : msg.qid = 0 := hqid.trans hreg0
          obtain ⟨hlabm, hpaym⟩ := hrecv c j msg hev
          refine htr ?_ (hcontra ⟨hreg, hreg2, hlab, ?_, hctl', ?_, ?_,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, ?_⟩)))⟩)
          · intro h
            cases h
          · intro r
            by_cases hr1 : r = 1
            · subst hr1
              show joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab) = 0
              rw [hlab0', hctlLab]
              exact joinLabel_zero_zero
            · simp only [hr1, ↓reduceIte]
              exact hmsgLab r
          · intro r hr
            simp only [hr, ↓reduceIte]
            exact hmsg r hr
          · intro pp mm h
            have h2 : some (j, msg) = some (pp, mm) := h
            simp only [Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            exact ⟨hqid0, hlabm, hpaym⟩
          · show t.pc + 1 = 3
            rw [hpc]
        | takeNone m q _ =>
          refine htr ?_ (hcontra ⟨hreg, hreg2, hlab, ?_, hctl', ?_, ?_,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, ?_⟩)))⟩)
          · intro h
            cases h
          · intro r
            by_cases hr1 : r = 1
            · subst hr1
              show joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab) = 0
              rw [hlab0', hctlLab]
              exact joinLabel_zero_zero
            · simp only [hr1, ↓reduceIte]
              exact hmsgLab r
          · intro r hr
            simp only [hr, ↓reduceIte]
            exact hmsg r hr
          · intro pp mm h
            cases h
          · show t.pc + 1 = 3
            rw [hpc]
      · rw [rins] at hs
        cases hs with
        | msgPayload r m =>
          refine htr ?_ (hcontra ⟨fun r hr => by
              simp only [TCtl.put, TCtl.next, hr, ↓reduceIte]
              exact hreg r hr, by
              simp only [TCtl.put, TCtl.next, ↓reduceIte]
              exact Nat.mod_lt _ (pow_pos (show (0 : Nat) < 2 by omega) 64), ?_,
            fun r => hmsgLab r, hctl', fun r hr => hmsg r hr, hmsg1,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, ?_⟩)))))⟩)
          · intro h
            cases h
          · intro r
            by_cases hr2 : r = 2
            · subst hr2
              simp only [TCtl.put, TCtl.next, ↓reduceIte]
              cases hm1 : (t.atJoin (M.code txt).joinAt).msg 1 with
              | none =>
                simp only [hm1, Option.elim_none, hmsgLab1', hctlLab,
                  joinLabel_zero_zero]
              | some p =>
                obtain ⟨idx, mm⟩ := p
                simp only [hm1, Option.elim_some, (hmsg1 idx mm hm1).2.1, hmsgLab1',
                  hctlLab, joinLabel_zero_zero]
            · simp only [TCtl.put, TCtl.next, hr2, ↓reduceIte]
              exact hlab r
          · show t.pc + 1 = 4
            rw [hpc]
      · rw [rins] at hs
        cases hs
      · rw [rins] at hs
        cases hs with
        | jump k =>
          exact htr (by intro h; cases h) (hcontra ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨_, rfl, rins, rfl, rfl⟩)))))))))⟩)
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @emit t t' ins i e evs dm w hown hins hem hdm hcont ih =>
    intro ht
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
      simp only [TCtl.atJoin, hctl, List.filter_nil]
    rcases howed with ⟨-, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) :=
        F.instrCases _ _ hins
      · rw [rins] at hem
        cases hem with
        | ask qq =>
          obtain ⟨ihA, ihD⟩ := ih ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1,
            Or.inr (Or.inl ⟨_, rfl, rins, rfl, by
              show t.pc + 1 = 2
              rw [hpc]⟩)⟩
          refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
          · simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact Or.inl ⟨hpc, hown⟩
            · rcases ihA p hp hpask with hleft | hright
              · cases hleft.2
              · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
                exact Or.inr ⟨(i, .ask c ((t.atJoin (M.code txt).joinAt).reg 0)) :: pre,
                  suf, qq, by rw [hdecomp, List.cons_append], hqq, hpmem⟩
          · simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · refine ⟨[], {(t.atJoin (M.code txt).joinAt).next with owed :=
                (some ⟨ins, t.view ins,
                  t.touchOf (t.atJoin (M.code txt).joinAt).next ins,
                  hw.timingCell dm, w, false⟩)}, evs, rfl, hcont, ?_, ?_⟩
              · refine ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1, ?_⟩
                refine Or.inr (Or.inl ⟨_, rfl, rins, rfl, ?_⟩)
                show t.pc + 1 = 2
                rw [hpc]
              · simp only [ne_eq, Option.some_ne_none, not_false_eq_true]
            · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
              exact ⟨(i, .ask c ((t.atJoin (M.code txt).joinAt).reg 0)) :: pre, t2, evs2,
                by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        cases hem with
        | send qq pp lbl ch rel auth ai hA =>
          obtain ⟨ihA, ihD⟩ := ih ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨_, rfl, rins, rfl, by
                show t.pc + 1 = 5
                rw [hpc]⟩)))))))⟩
          refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
          · simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · cases hpask
            · rcases ihA p hp hpask with hleft | hright
              · cases hleft.2
              · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
                exact Or.inr ⟨_ :: pre, suf, qq, by rw [hdecomp, List.cons_append], hqq, hpmem⟩
          · simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · cases hpask
            · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
              exact ⟨_ :: pre, t2, evs2, by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
      · rw [rins] at hem
        cases hem
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @tick t pd i evs hown htk hu hcont ih =>
    intro ht
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      obtain ⟨ihA, ihD⟩ := ih ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
        Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))⟩
      refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · rcases ihA p hp hpask with hleft | hright
          · cases hleft.2
          · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
            exact Or.inr ⟨(i, .tick c (hw.dur qd.ins qd.w qd.view)
              qd.ins.readsArrival) :: pre, suf, qq, by rw [hdecomp, List.cons_append], hqq, hpmem⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
          exact ⟨(i, .tick c (hw.dur qd.ins qd.w qd.view) qd.ins.readsArrival) :: pre,
            t2, evs2, by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      obtain ⟨ihA, ihD⟩ := ih ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))))⟩
      refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · rcases ihA p hp hpask with hleft | hright
          · cases hleft.2
          · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
            exact Or.inr ⟨(i, .tick c (hw.dur qd.ins qd.w qd.view)
              qd.ins.readsArrival) :: pre, suf, qq, by rw [hdecomp, List.cons_append], hqq, hpmem⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
          exact ⟨(i, .tick c (hw.dur qd.ins qd.w qd.view) qd.ins.readsArrival) :: pre,
            t2, evs2, by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      obtain ⟨ihA, ihD⟩ := ih ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨_, rfl, hins, rfl, hpc⟩))))))⟩
      refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · rcases ihA p hp hpask with hleft | hright
          · cases hleft.2
          · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
            exact Or.inr ⟨(i, .tick c (hw.dur qd.ins qd.w qd.view)
              qd.ins.readsArrival) :: pre, suf, qq, by rw [hdecomp, List.cons_append], hqq, hpmem⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
          exact ⟨(i, .tick c (hw.dur qd.ins qd.w qd.view) qd.ins.readsArrival) :: pre,
            t2, evs2, by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      obtain ⟨ihA, ihD⟩ := ih ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))))))))⟩
      refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · rcases ihA p hp hpask with hleft | hright
          · cases hleft.2
          · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
            exact Or.inr ⟨(i, .tick c (hw.dur qd.ins qd.w qd.view)
              qd.ins.readsArrival) :: pre, suf, qq, by rw [hdecomp, List.cons_append], hqq, hpmem⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
          exact ⟨(i, .tick c (hw.dur qd.ins qd.w qd.view) qd.ins.readsArrival) :: pre,
            t2, evs2, by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      obtain ⟨ihA, ihD⟩ := ih ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpc⟩)))))))))⟩
      refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · rcases ihA p hp hpask with hleft | hright
          · cases hleft.2
          · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
            exact Or.inr ⟨(i, .tick c (hw.dur qd.ins qd.w qd.view)
              qd.ins.readsArrival) :: pre, suf, qq, by rw [hdecomp, List.cons_append], hqq, hpmem⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
          exact ⟨(i, .tick c (hw.dur qd.ins qd.w qd.view) qd.ins.readsArrival) :: pre,
            t2, evs2, by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t pd i evs hown htk hcont ih =>
    intro ht
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, -, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)

      obtain ⟨ihA, ihD⟩ := ih ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
        Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩
      refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · rcases ihA p hp hpask with hleft | hright
          rw [hpc] at hleft
          cases hleft.1
          · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
            exact Or.inr ⟨(i, .touch c pd.cell
              (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: pre, suf, qq,
              by rw [hdecomp, List.cons_append], hqq, hpmem⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
          exact ⟨(i, .touch c pd.cell
            (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: pre, t2, evs2,
            by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)

      obtain ⟨ihA, ihD⟩ := ih ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
        Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hpc))⟩⟩
      refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · rcases ihA p hp hpask with hleft | hright
          rw [hpc] at hleft
          cases hleft.1
          · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
            exact Or.inr ⟨(i, .touch c pd.cell
              (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: pre, suf, qq,
              by rw [hdecomp, List.cons_append], hqq, hpmem⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
          exact ⟨(i, .touch c pd.cell
            (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: pre, t2, evs2,
            by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)

      obtain ⟨ihA, ihD⟩ := ih ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
        Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hpc)))⟩⟩
      refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · rcases ihA p hp hpask with hleft | hright
          rw [hpc] at hleft
          cases hleft.1
          · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
            exact Or.inr ⟨(i, .touch c pd.cell
              (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: pre, suf, qq,
              by rw [hdecomp, List.cons_append], hqq, hpmem⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
          exact ⟨(i, .touch c pd.cell
            (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: pre, t2, evs2,
            by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)

      obtain ⟨ihA, ihD⟩ := ih ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
        Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr hpc)))⟩⟩
      refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · rcases ihA p hp hpask with hleft | hright
          rw [hpc] at hleft
          cases hleft.1
          · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
            exact Or.inr ⟨(i, .touch c pd.cell
              (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: pre, suf, qq,
              by rw [hdecomp, List.cons_append], hqq, hpmem⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
          exact ⟨(i, .touch c pd.cell
            (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: pre, t2, evs2,
            by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)

      obtain ⟨ihA, ihD⟩ := ih ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
        Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩
      refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · rcases ihA p hp hpask with hleft | hright
          rw [hpc] at hleft
          cases hleft.1
          · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
            exact Or.inr ⟨(i, .touch c pd.cell
              (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: pre, suf, qq,
              by rw [hdecomp, List.cons_append], hqq, hpmem⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
          exact ⟨(i, .touch c pd.cell
            (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) :: pre, t2, evs2,
            by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr hcont ih =>
    intro ht
    have ht' := ht
    obtain ⟨-, -, -, -, -, -, -, howed⟩ := ht'
    rcases howed with ⟨-, hpc⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩
    · obtain ⟨ihA, ihD⟩ := ih ht
      refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · rcases ihA p hp hpask with hleft | hright
          · exact Or.inl hleft
          · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
            exact Or.inr ⟨(i, .spec c pc n (hw.timingCell dm) w sc ds) :: pre, suf, qq,
              by rw [hdecomp, List.cons_append], hqq, hpmem⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hpask
        · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
          exact ⟨(i, .spec c pc n (hw.timingCell dm) w sc ds) :: pre, t2, evs2,
            by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @stop t i evs dm hown hins hdom htail =>
    intro _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hcont ih =>
    intro _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @answer t i m evs hcont ih =>
    intro ht
    obtain ⟨ihA, ihD⟩ := ih ht
    refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases hpask
      · rcases ihA p hp hpask with hleft | hright
        · exact Or.inl hleft
        · obtain ⟨pre, suf, qq, hdecomp, hqq, hpmem⟩ := hright
          exact Or.inr ⟨(i, .recv c m) :: pre, suf, qq, by rw [hdecomp, List.cons_append], hqq, hpmem⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases hpask
      · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ := ihD p hp hpask
        exact ⟨(i, .recv c m) :: pre, t2, evs2, by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
  | @crash t i evs hcont ih =>
    intro _
    refine ⟨fun p hp hpask => ?_, fun p hp hpask => ?_⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases hpask
      · exact Or.inr ⟨[], evs, (i, .crash), rfl, rfl, hp⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases hpask
      · obtain ⟨pre, t2, evs2, hdecomp, hth2, hinv2', howed2⟩ :=
          (ih (sessBInv_init F c)).2 p hp hpask
        exact ⟨(i, .crash) :: pre, t2, evs2, by rw [hdecomp, List.cons_append], hth2, hinv2', howed2⟩
  | @glitch t i r v h evs hg hown hcont ih =>
    intro _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.Session
