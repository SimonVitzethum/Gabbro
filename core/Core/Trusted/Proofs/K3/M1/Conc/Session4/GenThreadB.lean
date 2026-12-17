module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenRunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session

/-!
  Thread classification for the generalised session body over machine B
  (`thread_sessGen_class`, the W5b pattern of `Conc/Session3/RunsB` generalised
  over `outFirst`): by induction on the thread derivation, every event of a
  context starting from a `SessGenBInv` control is a body event. At the head
  address `1` the emit case is the ask with the ask first and the send with
  the send first; take, payload read and jump are silent. The tick, touch and
  transient cases are uniform over the parameter.
-/

/-- Thread classification for the generalised session body over B. -/
theorem thread_sessGen_class {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt)
    {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    (hrecv : ∀ (c : Ctx) (j : Nat) (m : Message), x.event j = some (.recv c m) →
      m.label = 0 ∧ m.payload < 2 ^ 64) {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw c t evs →
      SessGenBInv outFirst t → ∀ p ∈ evs, SessAllowedBEv c p.2 := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ q hq
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht q hq
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
      simp only [TCtl.atJoin, hctl, List.filter_nil]
    have hctlLab := sessBInv_ctlLab (C := M.code txt) hctl
    have hlab0' : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
    have hmsgLab1' : (t.atJoin (M.code txt).joinAt).msgLab 1 = 0 := hmsgLab 1
    rcases howed with ⟨-, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) :=
        F.instrCases _ _ hins
      · by_cases ho : outFirst = true
        · subst ho
          have hse : ins = .send 0 2 0 0 false none := by rw [rins]; rfl
          rw [hse] at hs
          cases hs
        · have hf : outFirst = false := by
            simp only [Bool.not_eq_true] at ho
            exact ho
          subst hf
          have hsk : ins = .ask 0 := by rw [rins]; rfl
          rw [hsk] at hs
          cases hs
      · rw [rins] at hs
        cases hs with
        | take m q j msg hev hqid _ _ =>
          have hreg0 : t.reg 0 = 0 := hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
          have hqid0 : msg.qid = 0 := hqid.trans hreg0
          obtain ⟨hlabm, hpaym⟩ := hrecv c j msg hev
          refine ih ⟨hreg, hreg2, hlab, ?_, hctl', ?_, ?_,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, ?_⟩)))⟩ q hq
          · intro r
            by_cases hr1 : r = 1
            · subst hr1
              show joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) msg.label)
                ((t.atJoin (M.code txt).joinAt).ctlLab) = 0
              rw [hlab0', hctlLab, hlabm]
              simp only [joinLabel, Nat.or_zero, Nat.zero_or]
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
          refine ih ⟨hreg, hreg2, hlab, ?_, hctl', ?_, ?_,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, ?_⟩)))⟩ q hq
          · intro r
            by_cases hr1 : r = 1
            · subst hr1
              show joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab) = 0
              rw [hlab0', hctlLab]
              simp only [joinLabel, Nat.or_zero, Nat.zero_or]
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
          refine ih ⟨fun r hr => by
              simp only [TCtl.put, TCtl.next, hr, ↓reduceIte]
              exact hreg r hr, by
              simp only [TCtl.put, TCtl.next, ↓reduceIte]
              exact Nat.mod_lt _ (pow_pos (show (0 : Nat) < 2 by omega) 64), ?_,
            fun r => hmsgLab r, hctl', fun r hr => hmsg r hr, hmsg1,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, ?_⟩)))))⟩
            q hq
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
          exact ih ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨_, rfl, rins, rfl, rfl⟩)))))))))⟩ q hq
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
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht q hq
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
      simp only [TCtl.atJoin, hctl, List.filter_nil]
    have hctlLab := sessBInv_ctlLab (C := M.code txt) hctl
    have hlab0' : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
    have hlab2' : (t.atJoin (M.code txt).joinAt).lab 2 = 0 := hlab 2
    rcases howed with ⟨-, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) :=
        F.instrCases _ _ hins
      · by_cases ho : outFirst = true
        · subst ho
          have hse : ins = .send 0 2 0 0 false none := by rw [rins]; rfl
          rw [hse] at hem
          have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
            hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
          cases hem with
          | send qq pp lbl ch rel auth ai hA =>
            have hai : ai = none := hA
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · simp only [SessAllowedBEv, hreg0, hlab0', hlab2', hctlLab, hai,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, joinLabel, Nat.or_zero]
              exact Or.inr (Or.inl ⟨(t.atJoin (M.code txt).joinAt).reg 2, rfl, hreg2⟩)
            · refine ih ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1,
                Or.inr (Or.inl ⟨_, rfl, rins, rfl, ?_⟩)⟩ q hq
              show t.pc + 1 = 2
              rw [hpc]
        · have hf : outFirst = false := by
            simp only [Bool.not_eq_true] at ho
            exact ho
          subst hf
          have hsk : ins = .ask 0 := by rw [rins]; rfl
          rw [hsk] at hem
          have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
            hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
          cases hem with
          | ask qq =>
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact Or.inl (by rw [hreg0])
            · refine ih ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1,
                Or.inr (Or.inl ⟨_, rfl, rins, rfl, ?_⟩)⟩ q hq
              show t.pc + 1 = 2
              rw [hpc]
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
          hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
        cases hem with
        | send qq pp lbl ch rel auth ai hA =>
          have hai : ai = none := hA
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [SessAllowedBEv, hreg0, hlab0', hlab2', hctlLab, hai,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte, joinLabel, Nat.or_zero]
            exact Or.inr (Or.inl ⟨(t.atJoin (M.code txt).joinAt).reg 2, rfl, hreg2⟩)
          · refine ih ⟨hreg, hreg2, hlab, hmsgLab, hctl', hmsg, hmsg1,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨_, rfl, rins, rfl, ?_⟩)))))))⟩ q hq
            show t.pc + 1 = 5
            rw [hpc]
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
  | @tick t pd i evs hown htk hu _ ih =>
    intro ht q hq
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessGenBInv outFirst { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival,
          rfl⟩))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessGenBInv outFirst { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival,
          rfl⟩))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessGenBInv outFirst { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨_, rfl, hins, rfl, hpc⟩))))))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival,
          rfl⟩))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessGenBInv outFirst { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨_, rfl, hins, rfl, hpc⟩))))))))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival,
          rfl⟩))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessGenBInv outFirst { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ((Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpc⟩))))))))))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival,
          rfl⟩))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t pd i evs hown htk _ ih =>
    intro ht q hq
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
      subst hpp
      have hsucc : SessGenBInv outFirst { t with owed := none } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩)))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessGenBInv outFirst { t with owed := none } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hpc))⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩)))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessGenBInv outFirst { t with owed := none } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hpc)))⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩)))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessGenBInv outFirst { t with owed := none } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr hpc)))⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩)))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SessGenBInv outFirst { t with owed := none } :=
        ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1,
          Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩)))
      · exact ih hsucc q hq
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht q hq
    have ht' := ht
    obtain ⟨-, -, -, -, -, -, -, howed⟩ := ht'
    rcases howed with ⟨-, hpc⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, n, hw.timingCell dm,
          w, sc, ds, rfl, ?_⟩)))))
        rw [hpcEq]
        exact hpc
      · exact ih ht q hq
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
    intro _ q _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins
    · cases hof : outFirst <;> simp only [hof, ↓reduceIte] at heq <;> cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ q _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins
    · cases hof : outFirst <;> simp only [hof, ↓reduceIte] at heq <;> cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
  | @answer t i m evs _ ih =>
    intro ht q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))))
    · exact ih ht q hq
  | @crash t i evs _ ih =>
    intro _ q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact ih (sessGenBInv_init F c) q hq
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ q _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.Session4
