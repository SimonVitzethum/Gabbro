module

public import Core.Trusted.Proofs.K3.M1.Inout4.FormsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Transfer of transient runs at the ask-once family between an execution and an
  appended execution (assignment K3-W2b r4): the instructions a transient run at
  the family can execute are its ask, take, payload read, send and jump; the take
  reads an answer of the prefix, which happens-before and crash-between agree on,
  and the others do not read the execution. The `p0` original is
  `Proofs/K3/PG/TransientTransferB.lean`, the family one `FamB5/TransientF1B.lean`.
-/

/-- The transient-run transfer at the ask-once family. -/
theorem inout_transientB_transfer {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {x : Execution} (hWFx : x.WellFormed)
    (hcls : ∀ i e, x.event i = some e → BEventFormInout base e)
    (hHoffX : x.handoff = canonicalHandoff x.event) {dom : Ctx → Nat} {tail : List Ev}
    {hw : Hw} {c i : Nat} (hi : i < x.size)
    {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} :
    ∀ {n : Nat} {t : TCtl} {w w1 ds : Nat} {sc : List TChoice},
      TransientB x (M.code txt) hw c i done fw n t w w1 ds sc →
      ∀ {t2 : TCtl}, t2.pc = t.pc → (∀ r, t2.reg r = t.reg r) →
        (∀ r, t2.lab r = t.lab r) → (∀ r, t2.rel r = t.rel r) → t2.ctl = t.ctl →
        t2.ctlLab = t.ctlLab → t2.owed = t.owed → (∀ r, t2.msg r = t.msg r) →
        (∀ r, t2.msgLab r = t.msgLab r) →
        TransientB (Execution.ofList (evList x ++ tail) dom none) (M.code txt) hw c i
          done fw n t2 w w1 ds sc := by
  intro n t w w1 ds sc h1
  induction h1 with
  | @done done fw t w =>
    intro t2 _ _ _ _ _ _ _ _ _
    exact TransientB.done
  | @silent done fw n t t' ins w w' ds sc lab hinstr htrans hpass hsil htail ih =>
    intro t2 hpc hreg hlab hrel hctl hctlLab howed hmsg hmsgLab
    have hzWF := ofList_wellFormed_any (evs := evList x ++ tail) (dom := dom)
      (dur := none)
    obtain (⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩) :=
      F.instrCases _ _ hinstr
    · cases hsil
    · cases hsil with
      | @take _ _ j msg hEv hqid hHb1 hCrash1 hMax1 =>
        have hjlt : j < x.size := lt_trans (hWFx.hbForward _ _ hHb1) hi
        have hview : t2.view (.take 1 0) = t.view (.take 1 0) := by
          have h1 : t2.view (.take 1 0) = ⟨t2.pc, t2.reg, 0, [t2.reg 0]⟩ := rfl
          have h2 : t.view (.take 1 0) = ⟨t.pc, t.reg, 0, [t.reg 0]⟩ := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg, hreg 0]
        have htouch : t2.touchOf { t2.atJoin (M.code txt).joinAt with
              msg := fun r => if r = 1 then some (j, msg) else
                (t2.atJoin (M.code txt).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel ((t2.atJoin (M.code txt).joinAt).lab 0)
                  ((t2.atJoin (M.code txt).joinAt).ctlLab)
                else (t2.atJoin (M.code txt).joinAt).msgLab r,
              pc := (t2.atJoin (M.code txt).joinAt).pc + 1 } (.take 1 0) =
            t.touchOf { t.atJoin (M.code txt).joinAt with
              msg := fun r => if r = 1 then some (j, msg) else
                (t.atJoin (M.code txt).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                  ((t.atJoin (M.code txt).joinAt).ctlLab)
                else (t.atJoin (M.code txt).joinAt).msgLab r,
              pc := (t.atJoin (M.code txt).joinAt).pc + 1 } (.take 1 0) := by
          show (⟨t2.pc, t2.pc + 1, 0, t2.reg, t2.reg, [t2.reg 0],
              ((some (j, msg)).map fun p => p.2.payload).getD 0⟩ : Touch) =
            ⟨t.pc, t.pc + 1, 0, t.reg, t.reg, [t.reg 0],
              ((some (j, msg)).map fun p => p.2.payload).getD 0⟩
          rw [hpc, show t2.reg = t.reg from funext hreg, hreg 0]
        have hsilZ : Silent (Execution.ofList (evList x ++ tail) dom none) hw.hash c i
            t2 (.take 1 0) { t2.atJoin (M.code txt).joinAt with
              msg := fun r => if r = 1 then some (j, msg) else
                (t2.atJoin (M.code txt).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel ((t2.atJoin (M.code txt).joinAt).lab 0)
                  ((t2.atJoin (M.code txt).joinAt).ctlLab)
                else (t2.atJoin (M.code txt).joinAt).msgLab r,
              pc := (t2.atJoin (M.code txt).joinAt).pc + 1 } := by
          have hEvZ : (Execution.ofList (evList x ++ tail) dom none).event j =
              some (.recv c msg) := by
            have h := ofList_append_event hWFx tail hjlt
            rw [h]
            exact hEv
          have hHbZ : Hb (Execution.ofList (evList x ++ tail) dom none) j i :=
            (hb_append_iff_inout hWFx hcls hHoffX dom tail hjlt hi).mpr hHb1
          have hCrashZ : ¬ (Execution.ofList (evList x ++ tail) dom none).CrashBetween
              j i :=
            (crashBetween_append_iff_inout hWFx hcls hHoffX dom tail hjlt hi).mpr
              hCrash1
          refine Silent.take 1 0 j msg hEvZ ?_ hHbZ hCrashZ ?_
          · rw [← hreg 0]
            exact hqid
          · intro j' msg' hj'Ev hj'qid hj'Hb hj'Crash
            have hj'lt : j' < x.size := lt_trans (hzWF.hbForward _ _ hj'Hb) hi
            have hj'lt2 : j' < i := hzWF.hbForward _ _ hj'Hb
            have hEvX : x.event j' = some (.recv c msg') := by
              have h := ofList_append_event hWFx tail hj'lt
              rw [← h]
              exact hj'Ev
            have hHbX : Hb x j' i :=
              (hb_append_iff_inout hWFx hcls hHoffX dom tail hj'lt hi).mp hj'Hb
            have hCrashX : ¬ x.CrashBetween j' i :=
              (crashBetween_append_iff_inout hWFx hcls hHoffX dom tail hj'lt hi).mp
                hj'Crash
            have hj'qidX : msg'.qid = t.reg 0 := by
              rw [← hreg 0]
              exact hj'qid
            rcases hMax1 j' msg' hEvX hj'qidX hHbX hCrashX with rfl | hHb2
            · exact Or.inl rfl
            · refine Or.inr ?_
              have hjlt2 : j < i := hWFx.hbForward _ _ hHb1
              exact (hb_append_iff_inout hWFx hcls hHoffX dom tail hj'lt hjlt).mpr hHb2
        rw [← hview]
        refine TransientB.silent lab hinstr htrans hpass hsilZ ?_
        rw [hview, htouch]
        refine ih rfl (fun r => hreg r) (fun r => hlab r) (fun r => hrel r) rfl
          (by simp only [TCtl.ctlLab, hctl]) howed (fun r => by
            by_cases hr1 : r = 1
            · subst hr1
              simp only [↓reduceIte]
            · simp only [if_neg hr1]
              exact hmsg r) (fun r => by
            by_cases hr1 : r = 1
            · subst hr1
              simp only [↓reduceIte, hlab 0, hctlLab]
            · simp only [if_neg hr1]
              exact hmsgLab r)
      | @takeNone _ _ hnone1 =>
        have hsilZ : Silent (Execution.ofList (evList x ++ tail) dom none) hw.hash c i
            t2 (.take 1 0) { t2.atJoin (M.code txt).joinAt with
              msg := fun r => if r = 1 then none else
                (t2.atJoin (M.code txt).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel ((t2.atJoin (M.code txt).joinAt).lab 0)
                  ((t2.atJoin (M.code txt).joinAt).ctlLab)
                else (t2.atJoin (M.code txt).joinAt).msgLab r,
              pc := (t2.atJoin (M.code txt).joinAt).pc + 1 } := by
          refine Silent.takeNone 1 0 ?_
          intro j' msg' hj'Ev hj'qid hj'Hb
          have hj'lt : j' < x.size := lt_trans (hzWF.hbForward _ _ hj'Hb) hi
          have hEvX : x.event j' = some (.recv c msg') := by
            have h := ofList_append_event hWFx tail hj'lt
            rw [← h]
            exact hj'Ev
          have hHbX : Hb x j' i :=
            (hb_append_iff_inout hWFx hcls hHoffX dom tail hj'lt hi).mp hj'Hb
          have hj'qidX : msg'.qid = t.reg 0 := by
            rw [← hreg 0]
            exact hj'qid
          have hcrX := hnone1 j' msg' hEvX hj'qidX hHbX
          exact (crashBetween_append_iff_inout hWFx hcls hHoffX dom tail hj'lt hi).mpr
            hcrX
        have hview : t2.view (.take 1 0) = t.view (.take 1 0) := by
          have h1 : t2.view (.take 1 0) = ⟨t2.pc, t2.reg, 0, [t2.reg 0]⟩ := rfl
          have h2 : t.view (.take 1 0) = ⟨t.pc, t.reg, 0, [t.reg 0]⟩ := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg, hreg 0]
        have htouch : t2.touchOf { t2.atJoin (M.code txt).joinAt with
              msg := fun r => if r = 1 then none else
                (t2.atJoin (M.code txt).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel ((t2.atJoin (M.code txt).joinAt).lab 0)
                  ((t2.atJoin (M.code txt).joinAt).ctlLab)
                else (t2.atJoin (M.code txt).joinAt).msgLab r,
              pc := (t2.atJoin (M.code txt).joinAt).pc + 1 } (.take 1 0) =
            t.touchOf { t.atJoin (M.code txt).joinAt with
              msg := fun r => if r = 1 then none else
                (t.atJoin (M.code txt).joinAt).msg r,
              msgLab := fun r => if r = 1 then
                joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                  ((t.atJoin (M.code txt).joinAt).ctlLab)
                else (t.atJoin (M.code txt).joinAt).msgLab r,
              pc := (t.atJoin (M.code txt).joinAt).pc + 1 } (.take 1 0) := by
          show (⟨t2.pc, t2.pc + 1, 0, t2.reg, t2.reg, [t2.reg 0],
              ((none).map fun p => p.2.payload).getD 0⟩ : Touch) =
            ⟨t.pc, t.pc + 1, 0, t.reg, t.reg, [t.reg 0],
              ((none).map fun p => p.2.payload).getD 0⟩
          rw [hpc, show t2.reg = t.reg from funext hreg, hreg 0]
        rw [← hview]
        refine TransientB.silent lab hinstr htrans hpass hsilZ ?_
        rw [hview, htouch]
        refine ih rfl (fun r => hreg r) (fun r => hlab r) (fun r => hrel r) rfl
          (by simp only [TCtl.ctlLab, hctl]) howed (fun r => by
            by_cases hr1 : r = 1
            · subst hr1
              simp only [↓reduceIte]
            · simp only [if_neg hr1]
              exact hmsg r) (fun r => by
            by_cases hr1 : r = 1
            · subst hr1
              simp only [↓reduceIte, hlab 0, hctlLab]
            · simp only [if_neg hr1]
              exact hmsgLab r)
    · cases hsil with
      | @msgPayload _ _ =>
        have hview : t2.view (.msgPayload 2 1) = t.view (.msgPayload 2 1) := by
          have h1 : t2.view (.msgPayload 2 1) = ⟨t2.pc, t2.reg, 0, []⟩ := rfl
          have h2 : t.view (.msgPayload 2 1) = ⟨t.pc, t.reg, 0, []⟩ := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg]
        have hregput : ∀ r, ((t2.put 2
              (((t2.msg 1).elim 0 fun p => p.2.payload))
              (joinLabel (joinLabel
                (((t2.msg 1).elim 0 fun p => p.2.label) (t2.msgLab 1))
                t2.ctlLab)).next).reg r =
            ((t.put 2 (((t.msg 1).elim 0 fun p => p.2.payload))
              (joinLabel (joinLabel
                (((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
                t.ctlLab)).next).reg r := by
          intro r
          by_cases hr2 : r = 2
          · subst hr2
            show (if 2 = 2 then ((t2.msg 1).elim 0 fun p => p.2.payload) % 2 ^ 64
                else t2.reg 2) =
              (if 2 = 2 then ((t.msg 1).elim 0 fun p => p.2.payload) % 2 ^ 64
                else t.reg 2)
            rw [hmsg 1]
          · show (if r = 2 then ((t2.msg 1).elim 0 fun p => p.2.payload) % 2 ^ 64
                else t2.reg r) =
              (if r = 2 then ((t.msg 1).elim 0 fun p => p.2.payload) % 2 ^ 64
                else t.reg r)
            rw [if_neg hr2, if_neg hr2]
            exact hreg r
        have htouch : t2.touchOf (t2.put 2
              (((t2.msg 1).elim 0 fun p => p.2.payload))
              (joinLabel (joinLabel
                (((t2.msg 1).elim 0 fun p => p.2.label) (t2.msgLab 1))
                t2.ctlLab)).next (.msgPayload 2 1) =
            t.touchOf (t.put 2 (((t.msg 1).elim 0 fun p => p.2.payload))
              (joinLabel (joinLabel
                (((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
                t.ctlLab)).next (.msgPayload 2 1) := by
          show (⟨t2.pc, t2.pc + 1, 0, t2.reg, (t2.put 2
              (((t2.msg 1).elim 0 fun p => p.2.payload))
              (joinLabel (joinLabel
                (((t2.msg 1).elim 0 fun p => p.2.label) (t2.msgLab 1))
                t2.ctlLab)).next.reg, [], 0⟩ : Touch) =
            ⟨t.pc, t.pc + 1, 0, t.reg, (t.put 2
              (((t.msg 1).elim 0 fun p => p.2.payload))
              (joinLabel (joinLabel
                (((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
                t.ctlLab)).next.reg, [], 0⟩
          rw [hpc, show t2.reg = t.reg from funext hreg,
            show (t2.put 2 (((t2.msg 1).elim 0 fun p => p.2.payload))
              (joinLabel (joinLabel
                (((t2.msg 1).elim 0 fun p => p.2.label) (t2.msgLab 1))
                t2.ctlLab)).next.reg =
              (t.put 2 (((t.msg 1).elim 0 fun p => p.2.payload))
                (joinLabel (joinLabel
                  (((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
                  t.ctlLab)).next.reg from funext hregput]
        rw [← hview]
        refine TransientB.silent lab hinstr htrans hpass (Silent.msgPayload 2 1) ?_
        rw [hview, htouch]
        refine ih ?_ (fun r => hregput r) ?_ (fun r => by
            by_cases hr2 : r = 2
            · subst hr2
              show (if 2 = 2 then false else t2.rel 2) =
                (if 2 = 2 then false else t.rel 2)
            · show (if r = 2 then false else t2.rel r) =
                (if r = 2 then false else t.rel r)
              rw [if_neg hr2, if_neg hr2]
              exact hrel r) rfl (by simp only [TCtl.ctlLab, hctl]) howed
          (fun r => hmsg r) (fun r => hmsgLab r)
        · show t2.pc + 1 = t.pc + 1
          rw [hpc]
        · intro r
          by_cases hr2 : r = 2
          · subst hr2
            show (if 2 = 2 then joinLabel (joinLabel (joinLabel
                (((t2.msg 1).elim 0 fun p => p.2.label) (t2.msgLab 1)) t2.ctlLab)
                t2.ctlLab)
              else t2.lab 2) =
              (if 2 = 2 then joinLabel (joinLabel (joinLabel
                (((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1)) t.ctlLab)
                t.ctlLab)
              else t.lab 2)
            rw [hmsg 1, hmsgLab 1, hctlLab]
          · show (if r = 2 then joinLabel (joinLabel (joinLabel
                (((t2.msg 1).elim 0 fun p => p.2.label) (t2.msgLab 1)) t2.ctlLab)
                t2.ctlLab)
              else t2.lab r) =
              (if r = 2 then joinLabel (joinLabel (joinLabel
                (((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1)) t.ctlLab)
                t.ctlLab)
              else t.lab r)
            rw [if_neg hr2, if_neg hr2]
            exact hlab r
    · cases hsil
    · cases hsil with
      | @jump _ =>
        have hview : t2.view (.jump (base + 1)) = t.view (.jump (base + 1)) := by
          have h1 : t2.view (.jump (base + 1)) = ⟨t2.pc, t2.reg, 0, []⟩ := rfl
          have h2 : t.view (.jump (base + 1)) = ⟨t.pc, t.reg, 0, []⟩ := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg]
        have htouch : t2.touchOf { t2 with pc := base + 1 } (.jump (base + 1)) =
            t.touchOf { t with pc := base + 1 } (.jump (base + 1)) := by
          show (⟨t2.pc, base + 1, 0, t2.reg, t2.reg, [], 0⟩ : Touch) =
            ⟨t.pc, base + 1, 0, t.reg, t.reg, [], 0⟩
          rw [hpc, show t2.reg = t.reg from funext hreg]
        rw [← hview]
        refine TransientB.silent lab hinstr htrans hpass (Silent.jump (base + 1)) ?_
        rw [hview, htouch]
        refine ih rfl (fun r => hreg r) (fun r => hlab r) (fun r => hrel r) hctl
          hctlLab howed (fun r => hmsg r) (fun r => hmsgLab r)
  | @emit done fw n t t' ins e w w' ds sc lab hinstr htrans hpass hne hem hrf hrfv htail ih =>
    intro t2 hpc hreg hlab hrel hctl hctlLab howed hmsg hmsgLab
    obtain (⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩) :=
      F.instrCases _ _ hinstr
    · cases hem with
      | @ask _ =>
        have hem2 := Emits.ask (x := Execution.ofList (evList x ++ tail) dom none)
          (hw := hw) (dur := fun ins' => hw.dur ins' w (t2.view ins')) (c := c)
          (i := i) (t := t2) 0
        rw [hreg 0] at hem2
        have hview : t2.view (.ask 0) = t.view (.ask 0) := by
          have h1 : t2.view (.ask 0) = ⟨t2.pc, t2.reg, 0, [t2.reg 0]⟩ := rfl
          have h2 : t.view (.ask 0) = ⟨t.pc, t.reg, 0, [t.reg 0]⟩ := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg, hreg 0]
        have htouch : t2.touchOf t2.next (.ask 0) = t.touchOf t.next (.ask 0) := by
          show (⟨t2.pc, t2.pc + 1, 0, t2.reg, t2.reg, [t2.reg 0], 0⟩ : Touch) =
            ⟨t.pc, t.pc + 1, 0, t.reg, t.reg, [t.reg 0], 0⟩
          rw [hpc, show t2.reg = t.reg from funext hreg, hreg 0]
        rw [← hview]
        refine TransientB.emit lab hinstr htrans hpass hne hem2 ?_ ?_ ?_
        · intro w' hw'
          exact False.elim hw'
        · exact True.intro
        rw [hview, htouch]
        refine ih ?_ (fun r => hreg r) (fun r => hlab r) (fun r => hrel r) hctl
          hctlLab howed (fun r => hmsg r) (fun r => hmsgLab r)
        show t2.pc + 1 = t.pc + 1
        rw [hpc]
    · cases hem
    · cases hem
    · cases hem with
      | @send _ _ _ _ _ _ _ hA =>
        have hai : ai = none := hA
        subst hai
        have hem2 := Emits.send (x := Execution.ofList (evList x ++ tail) dom none)
          (hw := hw) (dur := fun ins' => hw.dur ins' w (t2.view ins')) (c := c)
          (i := i) (t := t2) 0 2 0 0 false none none rfl
        rw [show t2.reg = t.reg from funext hreg,
          show t2.lab = t.lab from funext hlab,
          show t2.rel = t.rel from funext hrel, hctlLab] at hem2
        have hview : t2.view (.send 0 2 0 0 false none) =
            t.view (.send 0 2 0 0 false none) := by
          have h1 : t2.view (.send 0 2 0 0 false none) =
              ⟨t2.pc, t2.reg, 0, []⟩ := rfl
          have h2 : t.view (.send 0 2 0 0 false none) = ⟨t.pc, t.reg, 0, []⟩ := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg]
        have htouch : t2.touchOf t2.next (.send 0 2 0 0 false none) =
            t.touchOf t.next (.send 0 2 0 0 false none) := by
          show (⟨t2.pc, t2.pc + 1, 0, t2.reg, t2.reg, [], 0⟩ : Touch) =
            ⟨t.pc, t.pc + 1, 0, t.reg, t.reg, [], 0⟩
          rw [hpc, show t2.reg = t.reg from funext hreg]
        rw [← hview]
        refine TransientB.emit lab hinstr htrans hpass hne hem2 ?_ ?_ ?_
        · intro w' hw'
          exact False.elim hw'
        · exact True.intro
        rw [hview, htouch]
        refine ih ?_ (fun r => hreg r) (fun r => hlab r) (fun r => hrel r) hctl
          hctlLab howed (fun r => hmsg r) (fun r => hmsgLab r)
        show t2.pc + 1 = t.pc + 1
        rw [hpc]
    · cases hem
  | @clock done fw n t w w' ds cr v sc lab hinstr htrans hpass hclock htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) := F.instrCases _ _ hinstr <;> cases hcontra
  | @stale done fw n t w w' ds r k off order ty width v lb j f c' l' sc idx hinstr
      hcond hbypass hread htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) := F.instrCases _ _ hinstr <;> cases hcontra
  | @halt done fw n t w w' ds sc hinstr htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) := F.instrCases _ _ hinstr <;> cases hcontra
  | @redirect done fw n t w w' ds sc pc' hredir htail ih =>
    intro t2 hpc hreg hlab hrel hctl hctlLab howed hmsg hmsgLab
    refine TransientB.redirect pc' (by rw [hpc]; exact hredir) ?_
    exact ih rfl hreg hlab hrel hctl hctlLab howed hmsg hmsgLab
  | @forward done fw n t w w' ds r k off order ty width v lb a' sc idx hinstr hfw haddr
      htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) := F.instrCases _ _ hinstr <;> cases hcontra
  | @pass done fw n t w w' ds ins sc hinstr hpassins htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) :=
      F.instrCases _ _ hinstr <;>
      rw [rins] at hpassins <;>
      exact absurd hpassins (fun hh => Bool.false_ne_true hh)
  | @alloc done fw n t w w' ds k size label kind purpose layout exec sc base hinstr htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) := F.instrCases _ _ hinstr <;> cases hcontra
  | @allocS done fw n t w w' ds k st size label kind purpose layout exec sc base hinstr
      htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) := F.instrCases _ _ hinstr <;> cases hcontra
  | @squash done fw t w ch sc hfit =>
    intro t2 hpc _ _ _ _ _ _ _ _
    refine TransientB.squash ?_
    intro hFz
    apply hfit
    cases ch with
    | step =>
      obtain ⟨ins, hins, htr, hps⟩ := hFz
      rw [hpc] at hins
      exact ⟨ins, hins, htr, hps⟩
    | stale idx =>
      obtain ⟨r, k, off, order, ty, width, c', l', j, f, hins, -, -⟩ := hFz
      obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
        ⟨_hpc, hcontra⟩) := F.instrCases _ _ hins <;> cases hcontra
    | redirect pc' =>
      intro hf
      rcases hFz hf with ⟨r, tg, hins, hpc'⟩ | ⟨tg, hins, hpc'⟩
      · rw [hpc] at hins hpc'
        exact Or.inl ⟨r, tg, hins, hpc'⟩
      · rw [hpc] at hins hpc'
        exact Or.inr ⟨tg, hins, hpc'⟩
    | forward idx =>
      obtain ⟨r, k, off, order, ty, width, a', v, hins, -, -⟩ := hFz
      obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
        ⟨_hpc, hcontra⟩) := F.instrCases _ _ hins <;> cases hcontra
    | pass =>
      obtain ⟨ins, hins, hps⟩ := hFz
      rw [hpc] at hins
      exact ⟨ins, hins, hps⟩
    | alloc base =>
      rcases hFz with ⟨k, size, label, kind, purpose, layout, exec, hins⟩ |
        ⟨k, st, size, label, kind, purpose, layout, exec, hins⟩
      · obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
          ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) := F.instrCases _ _ hins <;>
          cases hcontra
      · obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
          ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩) := F.instrCases _ _ hins <;>
          cases hcontra
    | current a =>
      obtain ⟨r, k, off, order, ty, width, hins⟩ := hFz.1
      obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
        ⟨_hpc, hcontra⟩) := F.instrCases _ _ hins <;> cases hcontra
  | @current done fw n t w w' ds r k off order ty width v lb sc a hinstr hcond hread htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) := F.instrCases _ _ hinstr <;> cases hcontra

end Gabbro.Core.Goal.M1.Inout
