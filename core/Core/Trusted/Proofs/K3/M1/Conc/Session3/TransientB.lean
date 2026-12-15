module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.HbAppendB
public import Core.Trusted.Proofs.K3.M1.Conc.Session.BridgeB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Transfer of transient runs at a session text between an execution and its
  event-list append (assignment K3-W5b r2, task 2; the `TransientF1B` pattern
  of W1e): the instructions a transient run at a session text can execute are
  the five body instructions; the take steps read the prefix, whose events
  and happens-before the append preserves, and the other steps do not read
  the execution.
-/

/-- The transient-run transfer at a session text under appending. -/
theorem sess_transientB_transfer_append {M : CodeModel} {txt : String}
    (F : SessFacts M txt) {h : Hw} (hc : h.cpuFaults = false) {y : Execution}
    (hyE : M.execsB txt h y) {tail : List Ev} (htailY : ∀ e ∈ tail, SessYEvForm e)
    {c i : Nat} {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} (hi : i < y.size) :
    ∀ {n : Nat} {t : TCtl} {w w1 ds : Nat} {sc : List TChoice},
      TransientB y (M.code txt) h c i done fw n t w w1 ds sc →
      ∀ {t2 : TCtl}, t2.pc = t.pc → (∀ r, t2.reg r = t.reg r) →
        (∀ r, t2.lab r = t.lab r) → (∀ r, t2.rel r = t.rel r) →
        (∀ r, t2.cap r = t.cap r) → t2.ctl = t.ctl →
        t2.owed = t.owed → (∀ r, t2.msg r = t.msg r) →
        (∀ r, t2.msgLab r = t.msgLab r) →
        TransientB (Execution.ofList (evList y ++ tail) (M.initDom txt) none)
          (M.code txt) h c i done fw n t2 w w1 ds sc := by
  have hWF : y.WellFormed := hyE.1.1
  have hHoffY : y.handoff = canonicalHandoff y.event := hyE.1.2.2.2.2.2.2.2.2.2
  have hcls : ∀ i e, y.event i = some e → SessBEventForm e := sess_b_class F hc hyE
  intro n t w w1 ds sc h1
  induction h1 with
  | @done done fw t w =>
    intro t2 _ _ _ _ _ _ _ _ _
    exact TransientB.done
  | @silent done fw n t t' ins w w' ds sc lab hinstr htrans hpass hsil htail ih =>
    intro t2 hpc hreg hlab hrel hcap hctl howed hmsg hmsgLab
    have hctlLab : t2.ctlLab = t.ctlLab := by
      simp only [TCtl.ctlLab, hctl]
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
      F.instrCases t.pc ins hinstr
    · rw [rins] at hsil
      cases hsil
    · -- Take: the answer and its maximality transport over the prefix.
      subst rins
      have hview : t2.view (Instr.take 1 0) = t.view (Instr.take 1 0) := by
        simp only [TCtl.view, TCtl.touchAddr, TCtl.cellBases, hpc,
          show t2.reg = t.reg from funext hreg, show t2.cap = t.cap from funext hcap]
      cases hsil with
      | take m q j msg hev hqid hHb hnc hmax =>
        have hj : j < y.size := Nat.lt_trans (hWF.hbForward _ _ hHb) hi
        have hevZ : (evList y ++ tail)[j]? = some (.recv c msg) := by
          rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hj)]
          obtain ⟨e, he, hi'⟩ := getElem_evList hWF hj
          have hee : e = Ev.recv c msg := Option.some.inj (he.symm.trans hev)
          rw [hee] at hi'
          exact hi'
        rw [← hview]
        have hsilZ : Silent (Execution.ofList (evList y ++ tail) (M.initDom txt) none)
            h.hash c i t2 (Instr.take 1 0)
            { t2 with
              msg :=  (fun r => if r = 1 then some (j, msg) else t2.msg r),
              msgLab := (fun r => if r = 1 then joinLabel (t2.lab 0) t2.ctlLab else t2.msgLab r), 
              pc := t2.pc + 1 } :=
          Silent.take 1 0 j msg hevZ hqid
            (by
              exact sess_hb_append hWF hcls hHoffY hj hi hHb)
            (by
              rintro ⟨k, hkEv, hk1, hk2⟩
              have hklt : k < y.size := Nat.lt_trans
                ((ofList_wellFormed_any (evs := evList y ++ tail)
                  (dom := M.initDom txt) (dur := none)).hbForward _ _ hk2) hi
              have hkj : j < k := (ofList_wellFormed_any (evs := evList y ++ tail)
                (dom := M.initDom txt) (dur := none)).hbForward _ _ hk1
              have hkEvL : y.event k = some .crash := by
                have h2 : (evList y ++ tail)[k]? = some .crash := hkEv
                rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hklt)] at h2
                obtain ⟨e, he, hi'⟩ := getElem_evList hWF hklt
                rw [he, Option.some.inj (hi'.symm.trans h2)]
              exact hnc ⟨k, hkEvL,
                sess_hb_append_rev hWF hcls hHoffY hj hklt hk1,
                sess_hb_append_rev hWF hcls hHoffY hklt hi hk2⟩)
            (fun j' msg' hev' hqid' hHb' hnc' => by
              have hj'lt : j' < y.size := Nat.lt_trans
                ((ofList_wellFormed_any (evs := evList y ++ tail)
                  (dom := M.initDom txt) (dur := none)).hbForward _ _ hHb') hi
              have hevL : y.event j' = some (.recv c msg') := by
                have h2 : (evList y ++ tail)[j']? = some (.recv 0 msg') := hev'
                rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hj'lt)] at h2
                obtain ⟨e, he, hi'⟩ := getElem_evList hWF hj'lt
                rw [he, Option.some.inj (hi'.symm.trans h2)]
              have hHbY : Hb y j' i :=
                sess_hb_append_rev hWF hcls hHoffY hj'lt hi hHb'
              have hncY : ¬ y.CrashBetween j' i := by
                rintro ⟨k, hkEv, hk1, hk2⟩
                have hklt : k < y.size := Nat.lt_trans (hWF.hbForward _ _ hk2) hi
                have hevK : (evList y ++ tail)[k]? = some .crash := by
                  rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hklt)]
                  obtain ⟨e, he, hi'⟩ := getElem_evList hWF hklt
                  rw [← hkEv] at hi'
                  exact hi'
                exact hnc' ⟨k, hevK,
                  sess_hb_append hWF hcls hHoffY hj'lt hklt hk1,
                  sess_hb_append hWF hcls hHoffY hklt hi hk2⟩
              rcases hmax j' msg' hevL hqid' hHbY hncY with rfl | hHbJJ
              · exact Or.inl rfl
              · exact Or.inr (sess_hb_append hWF hcls hHoffY hj'lt hj hHbJJ))
        refine TransientB.silent lab (by rw [hpc]; exact hinstr) htrans hpass hsilZ ?_
        have htouch : t2.touchOf {t2 with msg := fun r => if r = 1 then some (j, msg)
              else t2.msg r,
            msgLab := (fun r => if r = 1 then joinLabel (t2.lab 0) t2.ctlLab else t2.msgLab r), 
            pc := t2.pc + 1} (Instr.take 1 0) =
            t.touchOf {t with msg := (fun r => if r = 1 then some (j, msg) else t.msg r),
              msgLab := (fun r => if r = 1 then joinLabel (t.lab 0) t.ctlLab else t.msgLab r), 
              pc := t.pc + 1} (Instr.take 1 0) := by
          have h1 : t2.touchOf {t2 with msg := fun r => if r = 1 then some (j, msg)
                else t2.msg r,
              msgLab := (fun r => if r = 1 then joinLabel (t2.lab 0) t2.ctlLab else t2.msgLab r), 
              pc := t2.pc + 1} (Instr.take 1 0) =
              (⟨t2.pc, t2.pc + 1, 0, t2.reg, t2.reg, [], 0⟩ : Touch) := rfl
          have h2 : t.touchOf {t with msg := fun r => if r = 1 then some (j, msg)
                else t.msg r,
              msgLab := (fun r => if r = 1 then joinLabel (t.lab 0) t.ctlLab else t.msgLab r), 
              pc := t.pc + 1} (Instr.take 1 0) =
              (⟨t.pc, t.pc + 1, 0, t.reg, t.reg, [], 0⟩ : Touch) := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg]
        rw [htouch]
        refine ih (by rw [hpc]) (fun r => rfl) (fun r => rfl) (fun r => rfl) (fun r => rfl) rfl howed
          (fun r => by
            by_cases hr1 : r = 1
            · subst hr1
              rfl
            · simp only [hr1, ↓reduceIte]
              exact hmsg r)
          (fun r => by
            by_cases hr1 : r = 1
            · subst hr1
              show joinLabel (t2.lab 0) t2.ctlLab = joinLabel (t.lab 0) t.ctlLab
              rw [hlab 0, hctlLab]
            · simp only [hr1, ↓reduceIte]
              exact hmsgLab r)
      | takeNone m q hcond =>
        rw [← hview]
        have hsilZ : Silent (Execution.ofList (evList y ++ tail) (M.initDom txt) none)
            h.hash c i t2 (Instr.take 1 0)
            { t2 with
              msg :=  (fun r => if r = 1 then none else t2.msg r),
              msgLab := (fun r => if r = 1 then joinLabel (t2.lab 0) t2.ctlLab else t2.msgLab r), 
              pc := t2.pc + 1 } :=
          Silent.takeNone 1 0 (fun j' msg' hev' hqid' hHb' => by
            have hj'lt : j' < y.size := Nat.lt_trans
              ((ofList_wellFormed_any (evs := evList y ++ tail)
                (dom := M.initDom txt) (dur := none)).hbForward _ _ hHb') hi
            have hevL : y.event j' = some (.recv 0 msg') := by
              have h2 : (evList y ++ tail)[j']? = some (.recv 0 msg') := hev'
              rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hj'lt)] at h2
              obtain ⟨e, he, hi'⟩ := getElem_evList hWF hj'lt
              rw [he, Option.some.inj (hi'.symm.trans h2)]
            have hHbY : Hb y j' i :=
              sess_hb_append_rev hWF hcls hHoffY hj'lt hi hHb'
            obtain ⟨k, hkEv, hk1, hk2⟩ := hcond j' msg' hevL hqid' hHbY
            have hklt : k < y.size := Nat.lt_trans (hWF.hbForward _ _ hk2) hi
            have hevK : (evList y ++ tail)[k]? = some .crash := by
              rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hklt)]
              obtain ⟨e, he, hi'⟩ := getElem_evList hWF hklt
              rw [← hkEv] at hi'
              exact hi'
            exact ⟨k, hevK,
              sess_hb_append hWF hcls hHoffY hj'lt hklt hk1,
              sess_hb_append hWF hcls hHoffY hklt hi hk2⟩)
        refine TransientB.silent lab (by rw [hpc]; exact hinstr) htrans hpass hsilZ ?_
        have htouch : t2.touchOf {t2 with msg := (fun r => if r = 1 then none else t2.msg r),
              msgLab := (fun r => if r = 1 then joinLabel (t2.lab 0) t2.ctlLab else t2.msgLab r), 
              pc := t2.pc + 1} (Instr.take 1 0) =
            t.touchOf {t with msg := (fun r => if r = 1 then none else t.msg r),
              msgLab := (fun r => if r = 1 then joinLabel (t.lab 0) t.ctlLab else t.msgLab r), 
              pc := t.pc + 1} (Instr.take 1 0) := by
          have h1 : t2.touchOf {t2 with msg := (fun r => if r = 1 then none else t2.msg r),
                msgLab := (fun r => if r = 1 then joinLabel (t2.lab 0) t2.ctlLab else t2.msgLab r), 
                pc := t2.pc + 1} (Instr.take 1 0) =
              (⟨t2.pc, t2.pc + 1, 0, t2.reg, t2.reg, [], 0⟩ : Touch) := rfl
          have h2 : t.touchOf {t with msg := (fun r => if r = 1 then none else t.msg r),
                msgLab := (fun r => if r = 1 then joinLabel (t.lab 0) t.ctlLab else t.msgLab r), 
                pc := t.pc + 1} (Instr.take 1 0) =
              (⟨t.pc, t.pc + 1, 0, t.reg, t.reg, [], 0⟩ : Touch) := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg]
        rw [htouch]
        refine ih (by rw [hpc]) (fun r => rfl) (fun r => rfl) (fun r => rfl) (fun r => rfl) rfl howed
          (fun r => by
            by_cases hr1 : r = 1
            · subst hr1
              rfl
            · simp only [hr1, ↓reduceIte]
              exact hmsg r)
          (fun r => by
            by_cases hr1 : r = 1
            · subst hr1
              show joinLabel (t2.lab 0) t2.ctlLab = joinLabel (t.lab 0) t.ctlLab
              rw [hlab 0, hctlLab]
            · simp only [hr1, ↓reduceIte]
              exact hmsgLab r)
    · -- Payload read: silent, no execution reading.
      subst rins
      cases hsil with
      | msgPayload r m =>
        have hview : t2.view (Instr.msgPayload 2 1) = t.view (Instr.msgPayload 2 1) := by
          simp only [TCtl.view, TCtl.touchAddr, TCtl.cellBases, hpc,
            show t2.reg = t.reg from funext hreg, show t2.cap = t.cap from funext hcap]
        rw [← hview]
        have htouch : t2.touchOf
              ((t2.put 2 ((t2.msg 1).elim 0 fun p => p.2.payload)
                (joinLabel (joinLabel ((t2.msg 1).elim 0 fun p => p.2.label) (t2.msgLab 1))
                  t2.ctlLab)).next) (Instr.msgPayload 2 1) =
            t.touchOf
              ((t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
                (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
                  t.ctlLab)).next) (Instr.msgPayload 2 1) := by
          have h1 : t2.touchOf
                ((t2.put 2 ((t2.msg 1).elim 0 fun p => p.2.payload)
                  (joinLabel (joinLabel ((t2.msg 1).elim 0 fun p => p.2.label) (t2.msgLab 1))
                    t2.ctlLab)).next) (Instr.msgPayload 2 1) =
              (⟨t2.pc, t2.pc + 1, 0, t2.reg, t2.reg, [], 0⟩ : Touch) := rfl
          have h2 : t.touchOf
                ((t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
                  (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
                    t.ctlLab)).next) (Instr.msgPayload 2 1) =
              (⟨t.pc, t.pc + 1, 0, t.reg, t.reg, [], 0⟩ : Touch) := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg]
        refine TransientB.silent lab (by rw [hpc]; exact hinstr) htrans hpass
          (Silent.msgPayload 2 1) ?_
        rw [hview, htouch]
        refine ih ?_ ?_ (fun r => by
            by_cases hr2 : r = 2
            · subst hr2
              show t2.put 2 ((t2.msg 1).elim 0 fun p => p.2.payload)
                  (joinLabel (joinLabel ((t2.msg 1).elim 0 fun p => p.2.label) (t2.msgLab 1))
                    t2.ctlLab) |>.reg 2 =
                t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
                  (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
                    t.ctlLab) |>.reg 2
              simp only [TCtl.put, hmsg 1, hmsgLab 1, hctlLab, hlab]
            · simp only [TCtl.put, hr2, ↓reduceIte]
              exact hreg r) (fun r => by
            by_cases hr2 : r = 2
            · subst hr2
              simp only [TCtl.put, TCtl.next]
              show joinLabel (joinLabel ((t2.msg 1).elim 0 fun p => p.2.label) (t2.msgLab 1))
                  t2.ctlLab =
                joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
                  t.ctlLab
              rw [hmsgLab 1, hctlLab]
              cases hm1 : t.msg 1 with
              | none =>
                have hm2 : t2.msg 1 = none := by rw [hmsg 1]; exact hm1
                rw [hm1, hm2]
              | some p =>
                obtain ⟨idx, mm⟩ := p
                have hm2 : t2.msg 1 = some (idx, mm) := by rw [hmsg 1]; exact hm1
                rw [hm1, hm2]
            · simp only [TCtl.put, TCtl.next, hr2, ↓reduceIte]
              exact hlab r) (fun r => by
            by_cases hr2 : r = 2
            · subst hr2
              simp only [TCtl.put, TCtl.next]
              exact hrel r
            · simp only [TCtl.put, TCtl.next, hr2, ↓reduceIte]
              exact hrel r) (fun r => rfl) ?_ howed (fun r => by
            show ((t2.put 2 ((t2.msg 1).elim 0 fun p => p.2.payload)
                (joinLabel (joinLabel ((t2.msg 1).elim 0 fun p => p.2.label) (t2.msgLab 1))
                  t2.ctlLab)).next).msg r =
              ((t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
                (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
                  t.ctlLab)).next).msg r
            simp only [TCtl.put, TCtl.next]
            exact hmsg r) (fun r => by
            show ((t2.put 2 ((t2.msg 1).elim 0 fun p => p.2.payload)
                (joinLabel (joinLabel ((t2.msg 1).elim 0 fun p => p.2.label) (t2.msgLab 1))
                  t2.ctlLab)).next).msgLab r =
              ((t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
                (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
                  t.ctlLab)).next).msgLab r
            simp only [TCtl.put, TCtl.next]
            exact hmsgLab r)
        · show t2.pc + 1 = t.pc + 1
          rw [hpc]
        · show ((t2.put 2 ((t2.msg 1).elim 0 fun p => p.2.payload)
              (joinLabel (joinLabel ((t2.msg 1).elim 0 fun p => p.2.label) (t2.msgLab 1))
                t2.ctlLab)).next).ctl =
            ((t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
              (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
                t.ctlLab)).next).ctl
          simp only [TCtl.put, TCtl.next]
          exact hctl
    · rw [rins] at hsil
      cases hsil
    · -- Jump: silent, no execution reading.
      subst rins
      cases hsil with
      | jump k =>
        have hview : t2.view (Instr.jump 2) = t.view (Instr.jump 2) := by
          have h1 : t2.view (Instr.jump 2) = ⟨t2.pc, t2.reg, 0, []⟩ := rfl
          have h2 : t.view (Instr.jump 2) = ⟨t.pc, t.reg, 0, []⟩ := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg]
        rw [← hview]
        have htouch : t2.touchOf {t2 with pc := 2} (Instr.jump 2) =
            t.touchOf {t with pc := 2} (Instr.jump 2) := by
          show (⟨t2.pc, 2, 0, t2.reg, t2.reg, [], 0⟩ : Touch) =
            ⟨t.pc, 2, 0, t.reg, t.reg, [], 0⟩
          rw [hpc, show t2.reg = t.reg from funext hreg]
        refine TransientB.silent lab (by rw [hpc]; exact hinstr) htrans hpass
          (Silent.jump 2) ?_
        rw [hview, htouch]
        refine ih rfl (fun r => rfl) (fun r => rfl) (fun r => rfl) (fun r => rfl) rfl howed
          (fun r => rfl) (fun r => rfl)
  | @emit done fw n t t' ins e w w' ds sc lab hinstr htrans hpass hne hem hrf hrfv htail ih =>
    intro t2 hpc hreg hlab hrel hcap hctl howed hmsg hmsgLab
    have hctlLab : t2.ctlLab = t.ctlLab := by
      simp only [TCtl.ctlLab, hctl]
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
      F.instrCases t.pc ins hinstr
    · -- Ask: emitting, no execution reading.
      subst rins
      cases hem with
      | ask q =>
        have hem2 := Emits.ask (x :=
          Execution.ofList (evList y ++ tail) (M.initDom txt) none) (hw := h)
          (dur := fun ins' => h.dur ins' w (t2.view ins')) (c := c) (i := i)
          (t := t2) 0
        have hview : t2.view (Instr.ask 0) = t.view (Instr.ask 0) := by
          have h1 : t2.view (Instr.ask 0) = ⟨t2.pc, t2.reg, 0, []⟩ := rfl
          have h2 : t.view (Instr.ask 0) = ⟨t.pc, t.reg, 0, []⟩ := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg]
        rw [← hview]
        have htouch : t2.touchOf t2.next (Instr.ask 0) =
            t.touchOf t.next (Instr.ask 0) := by
          show (⟨t2.pc, t2.pc + 1, 0, t2.reg, t2.reg, [], 0⟩ : Touch) =
            ⟨t.pc, t.pc + 1, 0, t.reg, t.reg, [], 0⟩
          rw [hpc, show t2.reg = t.reg from funext hreg]
        refine TransientB.emit lab (by rw [hpc]; exact hinstr) htrans hpass
          (by
            intro w' hw'
            exact False.elim hw') hem2 ?_ ?_ ?_
        · exact True.intro
        · rw [hview, htouch]
          refine ih ?_ (fun r => rfl) (fun r => rfl) (fun r => rfl) (fun r => rfl) rfl howed
            (fun r => rfl) (fun r => rfl)
          show t2.pc + 1 = t.pc + 1
          rw [hpc]
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      cases hem
    · -- Send: emitting, no execution reading.
      subst rins
      cases hem with
      | send q0 p0 lb ch0 rel auth ai hA =>
        have hai : ai = none := hA
        subst hai
        have hem2 := Emits.send (x :=
          Execution.ofList (evList y ++ tail) (M.initDom txt) none) (hw := h)
          (dur := fun ins' => h.dur ins' w (t2.view ins')) (c := c) (i := i)
          (t := t2) 0 2 0 0 false none none rfl
        have hview : t2.view (.send 0 2 0 0 false none) =
            t.view (.send 0 2 0 0 false none) := by
          have h1 : t2.view (.send 0 2 0 0 false none) = ⟨t2.pc, t2.reg, 0, []⟩ := rfl
          have h2 : t.view (.send 0 2 0 0 false none) = ⟨t.pc, t.reg, 0, []⟩ := rfl
          rw [h1, h2, hpc, show t2.reg = t.reg from funext hreg]
        rw [← hview]
        have htouch : t2.touchOf t2.next (.send 0 2 0 0 false none) =
            t.touchOf t.next (.send 0 2 0 0 false none) := by
          show (⟨t2.pc, t2.pc + 1, 0, t2.reg, t2.reg, [], 0⟩ : Touch) =
            ⟨t.pc, t.pc + 1, 0, t.reg, t.reg, [], 0⟩
          rw [hpc, show t2.reg = t.reg from funext hreg]
        refine TransientB.emit lab (by rw [hpc]; exact hinstr) htrans hpass
          (by
            intro w' hw'
            exact False.elim hw') hem2 ?_ ?_ ?_
        · exact True.intro
        · rw [hview, htouch]
          refine ih ?_ (fun r => rfl) (fun r => rfl) (fun r => rfl) (fun r => rfl) rfl howed
            (fun r => rfl) (fun r => rfl)
          show t2.pc + 1 = t.pc + 1
          rw [hpc]
    · rw [rins] at hem
      cases hem
  | @clock done fw n t w w' ds cr v sc lab hinstr htrans hpass hclock htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) := F.instrCases t.pc (.clock cr) hinstr <;>
      simp only [reduceCtorEq] at hcontra
  | @stale done fw n t w w' ds r k off order ty width v lb j f c' l' sc idx hinstr
      hcond hbypass hread htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) := F.instrCases t.pc (.load r k off order ty width) hinstr <;>
      simp only [reduceCtorEq] at hcontra
  | @halt done fw n t w w' ds sc hinstr htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) := F.instrCases t.pc .stop hinstr <;>
      simp only [reduceCtorEq] at hcontra
  | @redirect done fw n t w w' ds sc pc' hredir htail ih =>
    intro t2 hpc hreg hlab hrel hcap hctl howed hmsg hmsgLab
    refine TransientB.redirect pc' (by rw [hpc]; exact hredir) ?_
    exact ih rfl hreg hlab hrel hcap hctl howed hmsg hmsgLab
  | @forward done fw n t w w' ds r k off order ty width v lb a' sc idx hinstr hfw haddr
      htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) := F.instrCases t.pc (.load r k off order ty width) hinstr <;>
      simp only [reduceCtorEq] at hcontra
  | @pass done fw n t w w' ds ins sc hinstr hpassins htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) :=
      F.instrCases t.pc ins hinstr <;>
      · rw [rins] at hpassins
        exact absurd hpassins (fun hh => Bool.false_ne_true hh)
  | @alloc done fw n t w w' ds k size label kind purpose layout exec sc base hinstr htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) :=
      F.instrCases t.pc (.alloc k size label kind purpose layout exec) hinstr <;>
      simp only [reduceCtorEq] at hcontra
  | @allocS done fw n t w w' ds k st size label kind purpose layout exec sc base hinstr
      htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) :=
      F.instrCases t.pc (.allocS k st size label kind purpose layout exec) hinstr <;>
      simp only [reduceCtorEq] at hcontra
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
        ⟨_hpc, hcontra⟩) :=
        F.instrCases t2.pc (.load r k off order ty width) hins <;>
        simp only [reduceCtorEq] at hcontra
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
        ⟨_hpc, hcontra⟩) :=
        F.instrCases t2.pc (.load r k off order ty width) hins <;>
        simp only [reduceCtorEq] at hcontra
    | pass =>
      obtain ⟨ins, hins, hps⟩ := hFz
      rw [hpc] at hins
      exact ⟨ins, hins, hps⟩
    | alloc base =>
      rcases hFz with ⟨k, size, label, kind, purpose, layout, exec, hins⟩ |
        ⟨k, st, size, label, kind, purpose, layout, exec, hins⟩
      · obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
          ⟨_hpc, hcontra⟩) :=
          F.instrCases t2.pc (.alloc k size label kind purpose layout exec) hins <;>
          simp only [reduceCtorEq] at hcontra
      · obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
          ⟨_hpc, hcontra⟩) :=
          F.instrCases t2.pc (.allocS k st size label kind purpose layout exec) hins <;>
          simp only [reduceCtorEq] at hcontra
    | current a =>
      obtain ⟨r, k, off, order, ty, width, hins⟩ := hFz.1
      obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
        ⟨_hpc, hcontra⟩) :=
        F.instrCases t2.pc (.load r k off order ty width) hins <;>
        simp only [reduceCtorEq] at hcontra
  | @current done fw n t w w' ds r k off order ty width v lb sc a hinstr hcond hread htail =>
    intro t2 _ _ _ _ _ _ _ _ _
    obtain (⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ | ⟨_hpc, hcontra⟩ |
      ⟨_hpc, hcontra⟩) :=
      F.instrCases t.pc (.load r k off order ty width) hinstr <;>
      simp only [reduceCtorEq] at hcontra

end Gabbro.Core.Goal.M1.Session
