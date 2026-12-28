module

public import Core.Trusted.Proofs.AB.Sim.Values
public import Core.Trusted.Proofs.AB.Sim.FreshFree
public import Core.Trusted.Proofs.AB.Sim.EmitA

/-
  A step of a context of A that records a step, other than a stop, is a step of B that emits the reading of
  that step, with agreeing controls after it.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem sim_emit {code : Code} {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    {evs pre : List Ev} {domB : Ctx → Nat} {τ w : Nat} {t : TCtl}
    (hx : Exec hw s c (l.atJoin code) d tl i (some r) l') (hd : d = hw.dur i w (ctlView s l i)) (hstop : i ≠ .stop)
    (hrel : CtlRel evs c τ (l.atJoin code) (t.atJoin code.joinAt)) (E : EmitCtx s c evs pre domB dR ua τ)
    (hτ : evs[τ]? = some (readStep s pre r)) (hms : memorySafeAt s r) (hto : toctouFreeAt s r) (hch : cryptoHygienicAt s r)
    (hsn : (Execution.ofList evs domB dR (ua0 := ua)).startNo τ = s.starts)
    (htl : (Execution.ofList evs domB dR (ua0 := ua)).clockTicks hw.isolated c τ = tl)
    (hdet : (Execution.ofList evs domB dR (ua0 := ua)).domainAtDet c τ = s.dom c) :
    ∃ t', Emits (Execution.ofList evs domB dR (ua0 := ua)) hw (fun ins => hw.dur ins w (ctlView s l ins)) c τ (t.atJoin code.joinAt) i (readStep s pre r) t' ∧
      CtlRel evs c (τ + 1) l' t' := by
  subst hd
  have hctl : (l.atJoin code).ctlLab = (t.atJoin code.joinAt).ctlLab := hrel.ctlLab
  have hnc1 : ∀ k, τ ≤ k → k < τ + 1 → evs[k]? ≠ some .crash := by
    intro k h1 h2 he
    have hk : k = τ := by omega
    subst hk
    rw [hτ] at he
    have hr := readStep_crash_inv (Option.some.inj he)
    subst hr
    exact (exec_progStep hx : False)
  have hnext := hrel.next.mono (Nat.le_succ τ) hnc1
  cases hx with
  | alloc k size label kind purpose layout exec base hpos halign _ _ hbnd hdur hin =>
    refine ⟨_, ?_, (hrel.withCapLab k _ (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) (s.room
        hw))).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.alloc (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd) (fun b
          n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h)) (by
        rw [show (Execution.ofList evs domB dR (ua0 := ua)).durRegion = s.durRegion from E.durEq.symm, E.sizesEq,
          ← hrel.reg]
        exact hin)
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.roomEq hw]
    exact hE
  | allocFresh k size label kind purpose layout exec base content hz hkeep hpos halign hdisj hfreed hbnd hdur hin
      hcontent =>
    refine ⟨_, ?_, (hrel.withCapLab k _ (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) (s.room
        hw))).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocFresh (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c) content
      hz E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd)
      (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h)) (by
        rw [show (Execution.ofList evs domB dR (ua0 := ua)).durRegion = s.durRegion from E.durEq.symm, E.sizesEq,
          ← hrel.reg]
        exact hin)
      (fun b n hdur hb hn => not_keeps_premise E (by rw [← hrel.reg]; exact hkeep)
        ⟨c, s.dom c, label, toCellKind (kindOf kind) exec, purpose,
          hw.dur (.alloc k size label kind purpose layout exec) w (ctlView s l (.alloc k size label kind purpose layout exec)),
          layout, joinLabel ((l.atJoin code).lab size) ((l.atJoin code).ctlLab), content,
          by rw [hτ]; simp only [readStep, hrel.reg]⟩ b n hdur hb hn)
      hcontent
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.roomEq hw]
    exact hE
  | allocFail k size label kind purpose layout exec hno =>
    refine ⟨{ (t.atJoin code.joinAt) with cap := fun r => if r = k then noHandle else (t.atJoin code.joinAt).cap r,
                                          capLab := fun r => if r = k then joinLabel (joinLabel ((l.atJoin code).lab
                                            size) (l.atJoin code).ctlLab) (s.room hw) else (t.atJoin code.joinAt).capLab
                                            r, pc := (t.atJoin code.joinAt).pc + 1 }, ?_,
      (hrel.withCapLab k noCap (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) (s.room
          hw))).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocFail (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k size label kind purpose layout exec (s.dom c) E.dom
      (by rw [show (Execution.ofList evs domB dR (ua0 := ua)).durRegion = s.durRegion from E.durEq.symm, E.sizesEq,
        ← hrel.reg]; exact hno)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.roomEq hw]
    exact hE
  | allocS k st size label kind purpose layout exec base hpos halign _ _ hbnd hdur hin =>
    refine ⟨_, ?_, ((hrel.withCapLab k _ (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab)
        (s.room hw))).set st 1 (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) (s.room
        hw))).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocS (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd) (fun b
          n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h)) (by
        rw [show (Execution.ofList evs domB dR (ua0 := ua)).durRegion = s.durRegion from E.durEq.symm, E.sizesEq,
          ← hrel.reg]
        exact hin)
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.roomEq hw]
    exact hE
  | allocSFresh k st size label kind purpose layout exec base content hz hkeep hpos halign hdisj hfreed hbnd hdur hin
      hcontent =>
    refine ⟨_, ?_, ((hrel.withCapLab k _ (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab)
        (s.room hw))).set st 1 (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) (s.room
        hw))).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocSFresh (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c) content
      hz E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd)
      (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h)) (by
        rw [show (Execution.ofList evs domB dR (ua0 := ua)).durRegion = s.durRegion from E.durEq.symm, E.sizesEq,
          ← hrel.reg]
        exact hin)
      (fun b n hdur hb hn => not_keeps_premise E (by rw [← hrel.reg]; exact hkeep)
        ⟨c, s.dom c, label, toCellKind (kindOf kind) exec, purpose,
          hw.dur (.allocS k st size label kind purpose layout exec) w (ctlView s l (.allocS k st size label kind purpose layout exec)),
          layout, joinLabel ((l.atJoin code).lab size) ((l.atJoin code).ctlLab), content,
          by rw [hτ]; simp only [readStep, hrel.reg]⟩ b n hdur hb hn)
      hcontent
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.roomEq hw]
    exact hE
  | allocSFail k st size label kind purpose layout exec hno =>
    refine ⟨_, ?_, ((hrel.withCapLab k noCap (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab)
        (s.room hw))).set st 0 (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) (s.room
        hw))).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocSFail (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st size label kind purpose layout exec (s.dom c) E.dom
      (by rw [show (Execution.ofList evs domB dR (ua0 := ua)).durRegion = s.durRegion from E.durEq.symm, E.sizesEq,
        ← hrel.reg]; exact hno)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.roomEq hw]
    exact hE
  | allocP k st pages label purpose base hpos halign _ _ hbnd hdur hin =>
    refine ⟨_, ?_, ((hrel.withCapLab k _ (joinLabel (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab) s.shapeLab)).set st 1
      (joinLabel (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab) s.shapeLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocP (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st pages label purpose base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) halign (by rw [← hrel.reg]; exact hbnd)
      (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h)) (by rw [← hrel.reg]; exact hin)
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocPFresh k st pages label purpose base content hz hkeep hpos halign hdisj hfreed hbnd hdur hin hcontent =>
    refine ⟨_, ?_, ((hrel.withCapLab k _ (joinLabel (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab) s.shapeLab)).set st 1
      (joinLabel (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab) s.shapeLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocPFresh (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st pages label purpose base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c) content
      hz E.dom (by rw [← hrel.reg]; exact hpos) halign (by rw [← hrel.reg]; exact hbnd)
      (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h)) (by rw [← hrel.reg]; exact hin)
      (fun b n hdur hb hn => not_keeps_premise E (by rw [← hrel.reg]; exact hkeep)
        ⟨c, s.dom c, label, toCellKind (kindOf purpose.kind) false, purpose.purpose,
          hw.dur (.allocP k st pages label purpose) w (ctlView s l (.allocP k st pages label purpose)),
          rawLayout (((l.atJoin code).reg pages) * hw.pageWords),
          joinLabel ((l.atJoin code).lab pages) ((l.atJoin code).ctlLab), content,
          by rw [hτ]; simp only [readStep, hrel.reg]⟩ b n hdur hb hn)
      hcontent
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocPFail k st pages label purpose =>
    refine ⟨_, ?_, ((hrel.withCapLab k noCap (joinLabel (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab) s.shapeLab)).set st 0
      (joinLabel (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab) s.shapeLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocPFail (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st pages label purpose (s.dom c) E.dom
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | free k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    obtain ⟨cell, hcell, hstL, hgen⟩ : ∃ cell, s.cells (l.cap k).loc = some cell ∧ cell.state ≠ .freed ∧
        (l.cap k).gen = cell.gen := by
      rcases hms with ⟨⟨_, cell, hcell, hst, hgen⟩, _⟩ | ⟨_, _, cell, hcell, hst, hgen⟩ <;>
        exact ⟨cell, hcell, by rw [hst]; decide, hgen⟩
    have hcl := hrel.cap k ▸ E.cl (l.cap k) cell hcell hgen hstL
    have hE := Emits.free (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k (cellLabel s (l.cap k)) hcl
    rw [← hrel.cap k, ← hrel.capLab, ← hrel.ctlLab] at hE
    exact hE
  | load r k off order ty width =>
    have hloc : (t.atJoin code.joinAt).addr k off = ((l.atJoin code).addr k off) := by
      show wrapLoc (((t.atJoin code.joinAt).cap k).base + (t.atJoin code.joinAt).reg off) =
        wrapLoc (((l.atJoin code).cap k).loc + (l.atJoin code).reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    obtain ⟨⟨_, cell, hcell, hstL, hgen⟩, _⟩ := hms
    obtain ⟨v₀, hv₀, hb₀, hk₀, hg₀⟩ := readPart_of E ((l.atJoin code).addr k off) _
    have hcl := hrel.cap k ▸ E.cl (l.cap k) cell hcell hgen (by rw [hstL]; decide)
    have hlab : (Execution.ofList evs domB dR (ua0 := ua)).wordLabel τ ((l.atJoin code).addr k off) (cellLabel s ((l.atJoin code).cap k)) =
        s.wordLabel ((l.atJoin code).cap k) ((l.atJoin code).addr k off) := by
      unfold Execution.wordLabel State.wordLabel
      by_cases hf : ((l.atJoin code).addr k off) ∈ s.freshFree
      · rw [if_pos hf, if_pos ((E.freshIn _).mp hf)]
      · rw [if_neg hf, if_neg (fun h => hf ((E.freshIn _).mpr h))]
    refine ⟨((t.atJoin code.joinAt).put r ((width.bytes (l.atJoin code).reg).get (s.word (l.addr k off))) (joinLabel
        (joinLabel ((Execution.ofList evs domB dR (ua0 := ua)).wordLabel τ (l.addr k off) (cellLabel s (l.cap k)))
        (width.label (l.atJoin code).lab off)) (joinLabel ((l.atJoin code).capLab k) (l.atJoin code).ctlLab))).next,
        ?_, ?_⟩
    · have hE := Emits.load (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
        (t := t.atJoin code.joinAt) r k off order ty width (visibleUpdate s.durRegion pre (l.addr k off) (width.bytes
            (l.atJoin code).reg)) v₀
        (cellLabel s (l.cap k)) (by rw [hloc]; exact hv₀) hb₀ hcl
      rw [hloc, ← hrel.cap k, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl, hk₀, hg₀] at hE
      exact hE
    · rw [← hlab]
      exact (hrel.set _ _ _).next.mono (Nat.le_succ τ) hnc1
  | store k off v order ty width auth =>
    have hloc : (t.atJoin code.joinAt).addr k off = ((l.atJoin code).addr k off) := by
      show wrapLoc (((t.atJoin code.joinAt).cap k).base + (t.atJoin code.joinAt).reg off) =
        wrapLoc (((l.atJoin code).cap k).loc + (l.atJoin code).reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hreal : ∀ q, auth = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exact newestReceived_some_of rfl hto.1
    have hE := Emits.store (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k off v order ty width auth ((authMsg s c l auth).bind (answerIndex pre c))
      _ (s.word (l.addr k off)) (authIdx_take hrel E hτ rfl rfl auth hreal)
      (by rw [hloc, ← hrel.reg]; exact intoWord_of E (l.addr k off) _ (k := .write)
                                   (by simp only [ne_eq, reduceCtorEq, not_false_eq_true]))
    rw [hloc, ← hrel.cap k, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | rmw op r k off v order ty width n hn =>
    have hloc : (t.atJoin code.joinAt).addr k off = ((l.atJoin code).addr k off) := by
      show wrapLoc (((t.atJoin code.joinAt).cap k).base + (t.atJoin code.joinAt).reg off) =
        wrapLoc (((l.atJoin code).cap k).loc + (l.atJoin code).reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    obtain ⟨⟨_, cell, hcell, hstL, hgen⟩, _⟩ := hms
    obtain ⟨v₀, hv₀, hb₀, hk₀, hg₀⟩ := readPart_of E ((l.atJoin code).addr k off) _
    have hcl := hrel.cap k ▸ E.cl (l.cap k) cell hcell hgen (by rw [hstL]; decide)
    have hlab : (Execution.ofList evs domB dR (ua0 := ua)).wordLabel τ ((l.atJoin code).addr k off)
        (cellLabel s ((l.atJoin code).cap k)) = s.wordLabel ((l.atJoin code).cap k) ((l.atJoin code).addr k off) := by
      unfold Execution.wordLabel State.wordLabel
      by_cases hf : ((l.atJoin code).addr k off) ∈ s.freshFree
      · rw [if_pos hf, if_pos ((E.freshIn _).mp hf)]
      · rw [if_neg hf, if_neg (fun h => hf ((E.freshIn _).mpr h))]
    refine ⟨_, ?_, (hrel.found op r _ _ true).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.rmw (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ) (t := t.atJoin code.joinAt) op r k off v
      order ty width (visibleUpdate s.durRegion pre ((l.atJoin code).addr k off) (width.bytes (l.atJoin code).reg)) v₀
      (cellLabel s ((l.atJoin code).cap k)) _ (s.word ((l.atJoin code).addr k off)) n (by rw [hloc]; exact hv₀) hb₀ hcl
      (by rw [hloc, ← hrel.reg]; exact intoWord_of E ((l.atJoin code).addr k off) _ (k := .rmw)
                                   (by simp only [ne_eq, reduceCtorEq, not_false_eq_true]))
      (fun _ => by rw [← hrel.reg]; exact hg₀) (by rw [← hrel.reg, hg₀]; exact hn)
    rw [hloc, ← hrel.cap k, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl, hg₀, hlab] at hE
    exact hE
  | rmwFail op r k off v order ty width g hn =>
    have hloc : (t.atJoin code.joinAt).addr k off = ((l.atJoin code).addr k off) := by
      show wrapLoc (((t.atJoin code.joinAt).cap k).base + (t.atJoin code.joinAt).reg off) =
        wrapLoc (((l.atJoin code).cap k).loc + (l.atJoin code).reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    obtain ⟨⟨_, cell, hcell, hstL, hgen⟩, _⟩ := hms
    obtain ⟨v₀, hv₀, hb₀, hk₀, hg₀⟩ := readPart_of E ((l.atJoin code).addr k off) _
    have hcl := hrel.cap k ▸ E.cl (l.cap k) cell hcell hgen (by rw [hstL]; decide)
    have hlab : (Execution.ofList evs domB dR (ua0 := ua)).wordLabel τ ((l.atJoin code).addr k off)
        (cellLabel s ((l.atJoin code).cap k)) = s.wordLabel ((l.atJoin code).cap k) ((l.atJoin code).addr k off) := by
      unfold Execution.wordLabel State.wordLabel
      by_cases hf : ((l.atJoin code).addr k off) ∈ s.freshFree
      · rw [if_pos hf, if_pos ((E.freshIn _).mp hf)]
      · rw [if_neg hf, if_neg (fun h => hf ((E.freshIn _).mpr h))]
    refine ⟨_, ?_, (hrel.found op r _ _ false).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.rmwFail (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ) (t := t.atJoin code.joinAt) op r k off v
      order ty width (visibleUpdate s.durRegion pre ((l.atJoin code).addr k off) (width.bytes (l.atJoin code).reg)) v₀
      (cellLabel s ((l.atJoin code).cap k)) g (by rw [hloc]; exact hv₀) hb₀ hcl (by rw [← hrel.reg, hg₀]; exact hn)
    rw [hloc, ← hrel.cap k, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl, hk₀, hg₀, hlab] at hE
    exact hE
  | fence order => exact ⟨_, Emits.fence order, hnext⟩
  | send qid payload label channel released auth =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hreal : ∀ q, auth = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exact newestReceived_some_of rfl hto.1
    have hE := Emits.send (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) qid payload label channel released auth ((authMsg s c l auth).bind (answerIndex pre c))
      (authIdx_take hrel E hτ rfl rfl auth hreal)
    rw [← hrel.reg, ← hrel.lab, ← hrel.rel, ← hctl] at hE
    exact hE
  | ask qid =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    rw [hrel.reg]
    exact Emits.ask qid
  | grant k dst auth =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hreal : ∀ q, auth = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exact newestReceived_some_of rfl hto.1
    have hE := Emits.grant (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k dst auth ((authMsg s c l auth).bind (answerIndex pre c)) (authIdx_take hrel E hτ rfl rfl auth hreal)
    rw [← hrel.reg, ← hrel.cap k, ← hrel.capLab, ← hctl, E.createdLab] at hE
    exact hE
  | quarantine k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.quarantine (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c)
      (i := τ) (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k, ← hrel.capLab, ← hctl, E.createdLab] at hE
    exact hE
  | revoke k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.revoke (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k, ← hrel.capLab, ← hctl, E.createdLab] at hE
    exact hE
  | erase k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.erase (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k] at hE
    exact hE
  | persist k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.persist (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c)
      (i := τ) (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k] at hE
    exact hE
  | protect k =>
    refine ⟨(t.atJoin code.joinAt).protectNext k, ?_,
      (hrel.protectNext k).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.protect (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c)
      (i := τ) (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k, E.createdLab, ← hrel.capLab, ← hrel.ctlLab] at hE
    exact hE
  | spawn st r dom =>
    refine ⟨_, ?_, (hrel.set st 1 (joinLabel (joinLabel ((l.atJoin code).lab r) (l.atJoin code).ctlLab)
      s.shapeLab)).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.spawn (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ) (t := t.atJoin code.joinAt) st r dom
    rw [← hrel.reg, ← hrel.lab, ← hctl, ← E.shapeEq] at hE
    exact hE
  | spawnFail st r dom =>
    refine ⟨_, ?_, (hrel.set st 0 (joinLabel (joinLabel ((l.atJoin code).lab r) (l.atJoin code).ctlLab)
      s.shapeLab)).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.spawnFail (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ) (t := t.atJoin code.joinAt) st r dom
    rw [← hrel.reg, ← hrel.lab, ← hctl, ← E.shapeEq] at hE
    exact hE
  | join r _ =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    rw [hrel.reg]
    exact Emits.join r
  | preempt r hne =>
    refine ⟨_, ?_, (hrel.set r (distinct (s.held (l.reg r))).length (joinLabel (joinLabel (joinLabel (hw.domLevel (s.dom c)) s.shapeLab) (joinLabel
          ((s.held (l.reg r)).foldl (fun a h => joinLabel a (cellLabel s h)) 0) ((l.atJoin code).lab r))) (l.atJoin code).ctlLab)).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.preempt (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ) (t := t.atJoin code.joinAt) r (by rw [← hrel.reg]; exact hne.1)
      (by rw [← hrel.reg]; simp only [Execution.ofList]; exact E.startedB (l.reg r) hne.2.1)
      (by
        rw [← hrel.reg]
        intro e _ hdisj
        rcases hdisj with ⟨shp, he⟩ | ⟨c0, hs, shp, he⟩
        · exact E.endedB (l.reg r) hne.2.2.1 e shp (by assumption) (Or.inl (show evs[e]? = some (.endCtx (l.reg r) shp) from he))
        · exact E.endedB (l.reg r) hne.2.2.1 e shp (by assumption) (Or.inr ⟨c0, hs, shp, show evs[e]? = some (.preempt c0 (l.reg r) hs shp) from he⟩))
      ⟨fun ll rk hl => hne.2.2.2.1 ll rk (by
        have hf : ((Execution.ofList evs domB dR (ua0 := ua)).locksAt τ) ll = s.locks ll :=
          congrFun E.locksAt ll
        rw [← hf, hl, hrel.reg]),
       fun ll => by
        have hf := congrArg (fun p => p.1 ((t.atJoin code.joinAt).reg r) ll) E.ticketsAt
        rw [hf, ← hrel.reg]
        exact hne.2.2.2.2 ll⟩
    rw [← hrel.reg, ← hctl, ← hrel.lab, hdet, ← E.shapeEq, E.held, distinct_map_toHandle, List.length_map, List.foldl_map] at hE
    simp only [E.createdLab] at hE
    exact hE
  | stop => exact absurd rfl hstop
  | switchDomain dom =>
    have hE := Emits.switchDomain (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ) (t := t.atJoin code.joinAt) dom
    rw [← hctl] at hE
    exact ⟨_, hE, hrel.cleared.mono (Nat.le_succ τ) hnc1⟩
  | clock r v hiv =>
    refine ⟨_, Emits.clock r v (by rw [hsn, htl]; exact hiv), ?_⟩
    rw [← hctl, hdet]
    exact (hrel.set r v (joinLabel (hw.domLevel (s.dom c)) (l.atJoin code).ctlLab)).next.mono (Nat.le_succ τ) hnc1
  | crypto key nonce purpose algo =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have halgo : authMsg s c l algo = none := hch.2.1
    have hreal : ∀ q, algo = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exfalso
      have hne : authMsg s c l (some q) ≠ none := by
        intro hcon
        cases hn : newestReceived s c (l.reg q) <;> simp only [authMsg, hn, Option.getD, reduceCtorEq] at hcon
      exact hne halgo
    cases nonce with
    | none =>
      have hE := Emits.crypto (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c)
        (i := τ) (t := t.atJoin code.joinAt) key none purpose algo none ((authMsg s c l algo).bind (answerIndex pre c)) none
        (authIdx_take hrel E hτ rfl rfl algo hreal) rfl
      rw [← hrel.cap key] at hE
      exact hE
    | some nr =>
      have hE := Emits.crypto (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c)
        (i := τ) (t := t.atJoin code.joinAt) key (some nr) purpose algo (some ((l.cap nr).loc, s.word (l.cap nr).loc))
        ((authMsg s c l algo).bind (answerIndex pre c))
        (visibleUpdate s.durRegion pre (l.cap nr).loc) (authIdx_take hrel E hτ rfl rfl algo hreal)
        ⟨congrArg Handle.base (hrel.cap nr), readsAt_of E _⟩
      rw [← hrel.cap key] at hE
      exact hE
  | mac r key data purpose =>
    refine ⟨_, ?_, (hrel.setRel r (hw.mac (hw.keyOf (l.cap key).loc (l.cap key).gen) (l.reg data)) (joinLabel (joinLabel ((l.atJoin code).lab data) ((l.atJoin code).capLab key)) (l.atJoin code).ctlLab)
      (decide (¬ TagPurpose purpose))).next.mono
      (Nat.le_succ τ) hnc1⟩
    have hE := Emits.mac (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins))
      (c := c) (i := τ) (t := t.atJoin code.joinAt) r key data purpose
    rw [← hrel.cap key, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | wrap key dest =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.wrap (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) key dest
    rw [← hrel.cap key, ← hrel.cap dest] at hE
    exact hE
  | lock lk rank _ _ => exact ⟨_, Emits.lock lk rank, hnext⟩
  | lockWait lk rank _ => exact ⟨_, Emits.lockWait lk rank, hrel.mono (Nat.le_succ τ) hnc1⟩
  | unlock lk => exact ⟨_, Emits.unlock lk, hnext⟩
  | ctEq r a b v hv1 hv =>
    obtain ⟨⟨_, ca, hca, hstA, hga⟩, ⟨_, cb, hcb, hstB, hgb⟩, _⟩ := hms
    have hla := hrel.cap a ▸ E.cl (l.cap a) ca hca hga (by rw [hstA]; decide)
    have hlb := hrel.cap b ▸ E.cl (l.cap b) cb hcb hgb (by rw [hstB]; decide)
    have hlab_a : (Execution.ofList evs domB dR (ua0 := ua)).wordLabel τ ((l.atJoin code).cap a).loc (cellLabel s ((l.atJoin code).cap a)) =
        s.wordLabel ((l.atJoin code).cap a) ((l.atJoin code).cap a).loc := by
      unfold Execution.wordLabel State.wordLabel
      by_cases hf : ((l.atJoin code).cap a).loc ∈ s.freshFree
      · rw [if_pos hf, if_pos ((E.freshIn _).mp hf)]
      · rw [if_neg hf, if_neg (fun h => hf ((E.freshIn _).mpr h))]
    have hlab_b : (Execution.ofList evs domB dR (ua0 := ua)).wordLabel τ ((l.atJoin code).cap b).loc (cellLabel s ((l.atJoin code).cap b)) =
        s.wordLabel ((l.atJoin code).cap b) ((l.atJoin code).cap b).loc := by
      unfold Execution.wordLabel State.wordLabel
      by_cases hf : ((l.atJoin code).cap b).loc ∈ s.freshFree
      · rw [if_pos hf, if_pos ((E.freshIn _).mp hf)]
      · rw [if_neg hf, if_neg (fun h => hf ((E.freshIn _).mpr h))]
    refine ⟨((t.atJoin code.joinAt).putRel r v
      (joinLabel (joinLabel (if hw.reveals c = 0 then joinLabel ((Execution.ofList evs domB dR (ua0 := ua)).wordLabel τ (l.cap a).loc (cellLabel s (l.cap a)))
        ((Execution.ofList evs domB dR (ua0 := ua)).wordLabel τ (l.cap b).loc (cellLabel s (l.cap b))) else 0)
        (joinLabel ((l.atJoin code).capLab a) ((l.atJoin code).capLab b))) (l.atJoin code).ctlLab)).next, ?_, ?_⟩
    · have hE := Emits.ctEq (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
        (t := t.atJoin code.joinAt) r a b (s.word (l.cap a).loc) (s.word (l.cap b).loc) (cellLabel s (l.cap a))
        (cellLabel s (l.cap b)) v _ _ hv1 hv hla hlb (by rw [← hrel.cap a]; exact readsAt_of E _) (by rw [← hrel.cap b]; exact readsAt_of E _)
      simp only [← hrel.cap a, ← hrel.cap b, ← hrel.capLab, ← hctl] at hE
      exact hE
    · rw [← hlab_a, ← hlab_b]
      exact (hrel.setRel _ _ _).next.mono (Nat.le_succ τ) hnc1
  | mark p => exact ⟨_, Emits.mark p, hnext⟩
  | require p => exact ⟨_, Emits.require p, hnext⟩
  | assert r =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.assert (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) r
    rw [← hrel.reg] at hE
    exact hE
  | share k dst =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.share (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView s l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k dst
    rw [← hrel.cap k, ← hrel.reg, ← hrel.capLab, ← hctl, E.createdLab] at hE
    exact hE

end Gabbro.Core.AB
