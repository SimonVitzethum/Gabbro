module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBLegs2.AskOnceEndsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The labels of a `p_ends` thread (assignment K3-W8, continuation r4): when every
  answer in the execution carries label `0`, the labels, message labels and open
  branch labels of the thread stay `0` throughout, so the loop send goes out at
  label `0`. The payload read joins the answer's label, the message label and the
  control label, all `0`.
-/

/-- The control label of a control whose open branches all carry label `0` is `0`. -/
theorem ctlLab_eq_zero_of {t : TCtl} (h : ∀ e ∈ t.ctl, e.1 = 0) : t.ctlLab = 0 := by
  have aux : ∀ (l : List (Nat × Nat)) (acc : Nat), acc = 0 →
      (∀ e ∈ l, e.1 = 0) → l.foldl (fun a e => a ||| e.1) acc = 0 := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons a l ih =>
      intro acc hacc hl
      simp only [List.foldl_cons]
      exact ih _ (by rw [hacc, hl a List.mem_cons_self]; decide)
        (fun e he => hl e (List.mem_cons_of_mem a he))
  unfold TCtl.ctlLab
  exact aux t.ctl 0 rfl h

/-- The labels of a `p_ends` thread stay `0` when every answer carries label `0`, and
    so its sends go out at label `0`. -/
theorem thread_ends_send_label {C : Code}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = 2 ∧ i = .ask 0) ∨ (pc = 3 ∧ i = .take 1 0) ∨
      (pc = 4 ∧ i = .msgPayload 2 1) ∨ (pc = 5 ∧ i = .branch 2 7) ∨
      (pc = 6 ∧ i = .stop) ∨ (pc = 7 ∧ i = .take 1 0) ∨
      (pc = 8 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 9 ∧ i = .jump 7))
    (hentry : C.entry 0 = 2)
    {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    (hlabx : ∀ j m, x.event j = some (.recv 0 m) → m.label = 0) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw 0 t evs → endsInvX x t →
      ((∀ r, t.lab r = 0) ∧ (∀ r, t.msgLab r = 0) ∧ (∀ e ∈ t.ctl, e.1 = 0)) →
      ∀ p ∈ evs, ∀ m ch rel ai, p.2 = .send 0 m ch rel ai → m.label = 0 := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ _ p hp
    cases hp
  | @silent t t' ins evs dm w hown hinstr hs hdm _ ih =>
    intro ht hlabs
    have ht' := ht
    obtain ⟨-, -, -, -, -, hlink, hph⟩ := ht
    obtain ⟨hlab, hmsgLab, hctl⟩ := hlabs
    have hins' : ∀ pc, t.pc = pc → C.instr pc = some ins := fun pc hpc => hpc ▸ hinstr
    have hctlLab : (t.atJoin C.joinAt).ctlLab = 0 :=
      ctlLab_eq_zero_of (fun e he => hctl e (List.mem_filter.mp he).1)
    have hcontinv : endsInvX x { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } :=
      endsInvX_silent hInstr ht' hown hinstr hs
    rcases hph with (⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
      ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
      ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
      ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hregpay, hmsg1, hbad⟩ |
      ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
      ⟨p, ho, -, hpc, hreg, hmsg1⟩ | ⟨ho, hpc, hreg, hmsg1⟩ |
      ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
      ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
      ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩)
    · have hie : ins = .ask 0 := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 2 ins (hins' 2 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hs
      cases hs
    · rw [ho] at hown; cases hown
    · have hie : ins = .take 1 0 := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 3 ins (hins' 3 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hs
      have hmsgLab' : ∀ r, ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
            hw.timingCell dm, w, false⟩ } : TCtl).msgLab r = 0 := by
        intro r
        cases hs with
        | take m q j msg hev hqid _ _ _ =>
          by_cases hr1 : r = 1
          · subst hr1
            show joinLabel ((t.atJoin C.joinAt).lab 0) (t.atJoin C.joinAt).ctlLab = 0
            rw [hctlLab, show (t.atJoin C.joinAt).lab 0 = 0 from hlab 0]
            decide
          · simp only [hr1, ↓reduceIte]
            exact hmsgLab r
        | takeNone m q _ =>
          by_cases hr1 : r = 1
          · subst hr1
            show joinLabel ((t.atJoin C.joinAt).lab 0) (t.atJoin C.joinAt).ctlLab = 0
            rw [hctlLab, show (t.atJoin C.joinAt).lab 0 = 0 from hlab 0]
            decide
          · simp only [hr1, ↓reduceIte]
            exact hmsgLab r
      exact ih hcontinv ⟨fun r => hlab r, hmsgLab',
        fun e he => hctl e (List.mem_filter.mp he).1⟩
    · rw [ho] at hown; cases hown
    · have hie : ins = .msgPayload 2 1 := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 4 ins (hins' 4 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hs
      have hmsglabel : ((t.atJoin C.joinAt).msg 1).elim 0 (fun p => p.2.label) = 0 := by
        cases hm1 : (t.atJoin C.joinAt).msg 1 with
        | none => rfl
        | some p =>
          obtain ⟨j, m⟩ := p
          have hj : m.qid = 0 ∧ x.event j = some (.recv 0 m) := hlink j m hm1
          exact hlabx j m hj.2
      have hlab' : ∀ r, ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
            hw.timingCell dm, w, false⟩ } : TCtl).lab r = 0 := by
        intro r
        cases hs with
        | msgPayload r' m' =>
          by_cases hr2 : r = 2
          · subst hr2
            show joinLabel (joinLabel (((t.atJoin C.joinAt).msg 1).elim 0
              fun p => p.2.label) ((t.atJoin C.joinAt).msgLab 1))
              (t.atJoin C.joinAt).ctlLab = 0
            rw [hmsglabel, show (t.atJoin C.joinAt).msgLab 1 = 0 from hmsgLab 1, hctlLab]
          · simp only [TCtl.put, TCtl.next, hr2, ↓reduceIte]
            exact hlab r
      exact ih hcontinv ⟨hlab', fun r => hmsgLab r,
        fun e he => hctl e (List.mem_filter.mp he).1⟩
    · rw [ho] at hown; cases hown
    · have hie : ins = .branch 2 7 := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 5 ins (hins' 5 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hs
      have hctl' : ∀ e ∈ ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
            hw.timingCell dm, w, false⟩ } : TCtl).ctl, e.1 = 0 := by
        intro e he
        cases hs with
        | branchTaken r k hr0 =>
          rcases List.mem_cons.mp he with rfl | he
          · have hfind : (((t.atJoin C.joinAt).ctl.find?
                fun e => e.2 == (t.atJoin C.joinAt).pc).map Prod.fst).getD 0 = 0 := by
              cases hf : (t.atJoin C.joinAt).ctl.find? (fun e => e.2 == (t.atJoin C.joinAt).pc) with
              | none => rfl
              | some e0 =>
                have he0 : e0 ∈ (t.atJoin C.joinAt).ctl := List.find?_mem hf
                simp only [Option.map_some, Option.getD_some]
                exact hctl e0 (List.mem_filter.mp he0).1
            show (t.atJoin C.joinAt).lab r ||| _ = 0
            rw [show (t.atJoin C.joinAt).lab r = 0 from hlab r, hfind]
          · exact hctl e (List.mem_filter.mp he).1
        | branchNext r k hr0 =>
          rcases List.mem_cons.mp he with rfl | he
          · have hfind : (((t.atJoin C.joinAt).ctl.find?
                fun e => e.2 == (t.atJoin C.joinAt).pc).map Prod.fst).getD 0 = 0 := by
              cases hf : (t.atJoin C.joinAt).ctl.find? (fun e => e.2 == (t.atJoin C.joinAt).pc) with
              | none => rfl
              | some e0 =>
                have he0 : e0 ∈ (t.atJoin C.joinAt).ctl := List.find?_mem hf
                simp only [Option.map_some, Option.getD_some]
                exact hctl e0 (List.mem_filter.mp he0).1
            show (t.atJoin C.joinAt).lab r ||| _ = 0
            rw [show (t.atJoin C.joinAt).lab r = 0 from hlab r, hfind]
          · exact hctl e (List.mem_filter.mp he).1
      exact ih hcontinv ⟨fun r => hlab r, fun r => hmsgLab r, hctl'⟩
    · rw [ho] at hown; cases hown
    · have hie : ins = .take 1 0 := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 7 ins (hins' 7 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hs
      have hmsgLab' : ∀ r, ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
            hw.timingCell dm, w, false⟩ } : TCtl).msgLab r = 0 := by
        intro r
        cases hs with
        | take m q j msg hev hqid _ _ _ =>
          by_cases hr1 : r = 1
          · subst hr1
            show joinLabel ((t.atJoin C.joinAt).lab 0) (t.atJoin C.joinAt).ctlLab = 0
            rw [hctlLab, show (t.atJoin C.joinAt).lab 0 = 0 from hlab 0]
            decide
          · simp only [hr1, ↓reduceIte]
            exact hmsgLab r
        | takeNone m q _ =>
          by_cases hr1 : r = 1
          · subst hr1
            show joinLabel ((t.atJoin C.joinAt).lab 0) (t.atJoin C.joinAt).ctlLab = 0
            rw [hctlLab, show (t.atJoin C.joinAt).lab 0 = 0 from hlab 0]
            decide
          · simp only [hr1, ↓reduceIte]
            exact hmsgLab r
      exact ih hcontinv ⟨fun r => hlab r, hmsgLab',
        fun e he => hctl e (List.mem_filter.mp he).1⟩
    · rw [ho] at hown; cases hown
    · have hie : ins = .stop := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 6 ins (hins' 6 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hs
      cases hs
    · rw [ho] at hown; cases hown
    · have hie : ins = .send 0 0 0 0 false none := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 8 ins (hins' 8 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hs
      cases hs
    · rw [ho] at hown; cases hown
    · have hie : ins = .jump 7 := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 9 ins (hins' 9 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hs
      cases hs with
      | jump k =>
        exact ih hcontinv ⟨fun r => hlab r, fun r => hmsgLab r,
          fun e he => hctl e (List.mem_filter.mp he).1⟩
    · rw [ho] at hown; cases hown
  | @emit t t' ins i e evs dm w hown hinstr hem hdm _ ih =>
    intro ht hlabs
    have ht' := ht
    obtain ⟨-, -, -, -, -, hlink, hph⟩ := ht
    obtain ⟨hlab, hmsgLab, hctl⟩ := hlabs
    have hins' : ∀ pc, t.pc = pc → C.instr pc = some ins := fun pc hpc => hpc ▸ hinstr
    have hctlLab : (t.atJoin C.joinAt).ctlLab = 0 :=
      ctlLab_eq_zero_of (fun e he => hctl e (List.mem_filter.mp he).1)
    have hcontinv : endsInvX x { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } :=
      (endsInvX_emit hInstr ht' hown hinstr hem).2
    have hcont : ((∀ r, ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } : TCtl).lab r = 0) ∧
        (∀ r, ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } : TCtl).msgLab r = 0) ∧
        (∀ e ∈ ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } : TCtl).ctl, e.1 = 0)) :=
      ⟨fun r => hlab r, fun r => hmsgLab r,
        fun e he => hctl e (List.mem_filter.mp he).1⟩
    rcases hph with (⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
      ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
      ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hmsg1⟩ |
      ⟨ho, hpc, hreg, hmsg1⟩ | ⟨p, ho, -, hpc, hreg, hregpay, hmsg1, hbad⟩ |
      ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
      ⟨p, ho, -, hpc, hreg, hmsg1⟩ | ⟨ho, hpc, hreg, hmsg1⟩ |
      ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
      ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc, hreg, hmsg1, hbad⟩ |
      ⟨p, ho, -, hpc, hreg, hmsg1, hbad⟩)
    · have hie : ins = .ask 0 := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 2 ins (hins' 2 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hem
      cases hem with
      | ask q =>
        intro p hp m ch rel ai hpeq
        rcases List.mem_cons.mp hp with rfl | hp
        · cases hpeq
        · exact ih hcontinv hcont p hp m ch rel ai hpeq
    · rw [ho] at hown; cases hown
    · have hie : ins = .take 1 0 := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 3 ins (hins' 3 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hem; cases hem
    · rw [ho] at hown; cases hown
    · have hie : ins = .msgPayload 2 1 := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 4 ins (hins' 4 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hem; cases hem
    · rw [ho] at hown; cases hown
    · have hie : ins = .branch 2 7 := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 5 ins (hins' 5 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hem; cases hem
    · rw [ho] at hown; cases hown
    · have hie : ins = .take 1 0 := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 7 ins (hins' 7 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hem; cases hem
    · rw [ho] at hown; cases hown
    · have hie : ins = .stop := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 6 ins (hins' 6 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hem; cases hem
    · rw [ho] at hown; cases hown
    · have hie : ins = .send 0 0 0 0 false none := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 8 ins (hins' 8 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hem
      cases hem with
      | @send q p label channel released auth ai hAuth =>
        intro pp hp m ch rel ai2 hpeq
        rcases List.mem_cons.mp hp with rfl | hp
        · cases hpeq
          show joinLabel (joinLabel (joinLabel label ((t.atJoin C.joinAt).lab 0))
            (if released && (t.atJoin C.joinAt).rel 0 then 0 else (t.atJoin C.joinAt).lab 0))
            (t.atJoin C.joinAt).ctlLab = 0
          rw [hctlLab, show (t.atJoin C.joinAt).lab 0 = 0 from hlab 0]
            decide
          simp only [joinLabel, Bool.false_and, ↓reduceIte, Nat.or_zero, Nat.zero_or]
        · exact ih hcontinv hcont pp hp m ch rel ai2 hpeq
    · rw [ho] at hown; cases hown
    · have hie : ins = .jump 7 := by
        obtain (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩) :=
          hInstr 9 ins (hins' 9 hpc) <;> first | exact h2 | cases h1
      rw [hie] at hem; cases hem
    · rw [ho] at hown; cases hown
  | @tick t p i evs hown htk _ _ ih =>
    intro ht hlabs
    intro pp hp m ch rel ai hpeq
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hpeq
    · exact ih (endsInvX_ticked ht hown) hlabs pp hp m ch rel ai hpeq
  | @touch t p i evs hown htk _ ih =>
    intro ht hlabs
    intro pp hp m ch rel ai hpeq
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hpeq
    · exact ih (endsInvX_unticked ht hown) hlabs pp hp m ch rel ai hpeq
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq _ _ _ ih =>
    intro ht hlabs
    intro pp hp m ch rel ai hpeq
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hpeq
    · exact ih ht hlabs pp hp m ch rel ai hpeq
  | @answer t i m evs _ ih =>
    intro ht hlabs
    intro pp hp m ch rel ai hpeq
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hpeq
    · exact ih ht hlabs pp hp m ch rel ai hpeq
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _ pp hp m ch rel ai hpeq
    obtain ⟨hstopforms, -, -⟩ := htail
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hpeq
    · cases hstopforms pp hp with
      | inl h =>
        obtain ⟨m2, hm2⟩ := h
        rw [hm2] at hpeq
        cases hpeq
      | inr h =>
        cases h with
        | inl hm2 =>
          rw [hm2] at hpeq
          cases hpeq
        | inr h =>
          rw [h] at hpeq
          cases hpeq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ hlabs pp hp m ch rel ai hpeq
    obtain ⟨hstopforms, -, -⟩ := htail
    have hinit : ((∀ r, (TCtl.init C 0).lab r = 0) ∧
        (∀ r, (TCtl.init C 0).msgLab r = 0) ∧ (∀ e ∈ (TCtl.init C 0).ctl, e.1 = 0)) :=
      ⟨fun r => rfl, fun r => rfl, fun e he => by cases he⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hpeq
    · rcases List.mem_append.mp hp with hp | hp
      · cases hstopforms pp hp with
        | inl h =>
          obtain ⟨m2, hm2⟩ := h
          rw [hm2] at hpeq
          cases hpeq
        | inr h =>
          cases h with
          | inl hm2 =>
            rw [hm2] at hpeq
            cases hpeq
          | inr h =>
            rw [h] at hpeq
            cases hpeq
      · rcases List.mem_cons.mp hp with rfl | hp
        · cases hpeq
        · exact ih (endsInvX_init hentry x).1 hinit pp hp m ch rel ai hpeq
  | @crash t i evs _ ih =>
    intro _ hlabs pp hp m ch rel ai hpeq
    have hinit : ((∀ r, (TCtl.init C 0).lab r = 0) ∧
        (∀ r, (TCtl.init C 0).msgLab r = 0) ∧ (∀ e ∈ (TCtl.init C 0).ctl, e.1 = 0)) :=
      ⟨fun r => rfl, fun r => rfl, fun e he => by cases he⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hpeq
    · exact ih (endsInvX_init hentry x).1 hinit pp hp m ch rel ai hpeq
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.ProbB
