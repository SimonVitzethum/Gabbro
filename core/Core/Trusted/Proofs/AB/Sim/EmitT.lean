module

public import Core.Trusted.Proofs.AB.Sim.Emit

/-
  An instruction that a transient run of a context of A executes is an instruction B's transient run of the
  context executes at an event with the same stores, reads-from and visible updates as the reading of A's
  step (its cited answer index may be the phantom past the end of the execution when no answer has arrived),
  with agreeing controls after it but for the labels, which play no part in a transient run, whatever cells
  it reaches.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- Every handle names a cell label in B: the label its creation gave it, or the top label when no
    creation names its generation. -/
theorem cellLabel_ex (x : Execution) (i : Nat) (h : Handle) : ∃ lb, x.CellLabel i h lb := by
  by_cases hc : ∃ a size owner lb kind purpose st, a < i ∧
      x.Created a h.base size h.gen owner lb kind purpose ∧
      x.cellsAt i h.base = some (size, h.gen, st) ∧ st ≠ CellState.freed
  · obtain ⟨a, size, owner, lb, kind, purpose, st, hai, hcr, hcells, hst⟩ := hc
    exact ⟨lb, Or.inl ⟨a, size, owner, kind, purpose, st, hai, hcr, hcells, hst⟩⟩
  · exact ⟨1 <<< 64, Or.inr ⟨fun a size owner l kind purpose st h =>
      hc ⟨a, size, owner, l, kind, purpose, st, h⟩, rfl⟩⟩

theorem sim_emitT {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat} {t : TCtl} {e₀ : Ev} (dur : Instr → Nat)
    (hx : Exec hw s c l d tl i (some r) l') (hd : d = dur i) (hstop : i ≠ .stop)
    (hrel : CtlRel evs c τ l t) (E : EmitCtx s c evs pre domB dR ua τ)
    (hτ : evs[τ]? = some e₀) (hctx₀ : e₀.ctx = c) (hhw₀ : e₀.ofHw = false)
    (htl : (Execution.ofList evs domB dR (ua0 := ua)).timelineBefore τ = tl)
    {F : Nat → Nat}
    (hdet : (Execution.ofList evs domB dR (ua0 := ua)).domainAtDet c τ = s.dom c)
    (hdetTick : ∀ k c' d _rd, k < τ → (Execution.ofList evs domB dR (ua0 := ua)).event k = some (.tick c' d _rd) →
      (Execution.ofList evs domB dR (ua0 := ua)).domainAtDet c' k = F k)
    (hdetSpec : ∀ k c' pc n cell w ds sc, k < τ →
      (Execution.ofList evs domB dR (ua0 := ua)).event k = some (.spec c' pc n cell w sc ds) →
      (Execution.ofList evs domB dR (ua0 := ua)).domainAtDet c' k = F k)
    (hel : (Execution.ofList evs domB dR (ua0 := ua)).elapsedWith F (s.dom c) τ = s.elapsed (s.dom c)) :
    ∃ t' e, Emits (Execution.ofList evs domB dR (ua0 := ua)) hw dur c τ t i e t' ∧
      e.stores = (readStep s pre r).stores ∧
      (∀ w, e.ReadsFrom w ↔ (readStep s pre r).ReadsFrom w) ∧
      (∀ (du : Option (Nat × Nat)) (pre' : List Ev), e.RfVisible du pre' ↔ (readStep s pre r).RfVisible du pre') ∧
      CtlRel evs c τ l' { t' with lab := l'.lab } := by
  subst hd
  have hctl : l.ctlLab = t.ctlLab := hrel.ctlLab
  have hnext := hrel.next
  cases hx with
  | alloc k size label kind purpose layout exec base hpos halign _ _ hbnd hdur =>
    refine ⟨_, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, (hrel.withCapLab k _ (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).lab'⟩
    have hE := Emits.alloc (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd) (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocFresh k size label kind purpose layout exec base content hz hkeep hpos halign hdisj hfreed hbnd hdur =>
    refine ⟨_, .alloc c base (t.reg size) ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c) label ((cellKindOf kind).withExec exec) purpose (dur (.alloc k size label kind purpose layout exec)) layout (joinLabel (t.lab size) t.ctlLab), ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, (hrel.withCapLab k _ (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).lab'⟩
    have hE := Emits.alloc (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd) (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocFail k size label kind purpose layout exec =>
    refine ⟨{ t with cap := fun r => if r = k then noHandle else t.cap r, capLab := fun r => if r = k then joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab else t.capLab r, pc := t.pc + 1 }, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl,
      (hrel.withCapLab k noCap (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).lab'⟩
    have hE := Emits.allocFail (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k size label kind purpose layout exec (s.dom c) E.dom
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocS k st size label kind purpose layout exec base hpos halign _ _ hbnd hdur =>
    refine ⟨_, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, ((hrel.withCapLab k _ (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).set st 1 (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).lab'⟩
    have hE := Emits.allocS (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k st size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd) (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocSFresh k st size label kind purpose layout exec base content hz hkeep hpos halign hdisj hfreed hbnd hdur =>
    refine ⟨_, .alloc c base (t.reg size) ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c) label ((cellKindOf kind).withExec exec) purpose (dur (.allocS k st size label kind purpose layout exec)) layout (joinLabel (t.lab size) t.ctlLab), ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, ((hrel.withCapLab k _ (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).set st 1 (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).lab'⟩
    have hE := Emits.allocS (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k st size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd) (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocSFail k st size label kind purpose layout exec =>
    refine ⟨_, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, ((hrel.withCapLab k noCap (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).set st 0 (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).lab'⟩
    have hE := Emits.allocSFail (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k st size label kind purpose layout exec (s.dom c) E.dom
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocP k st pages label purpose base hpos halign _ _ hbnd hdur =>
    refine ⟨_, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl,
      ((hrel.withCapLab k _ (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)).set st 1 (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)).lab'⟩
    have hE := Emits.allocP (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k st pages label purpose base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) halign (by rw [← hrel.reg]; exact hbnd)
      (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocPFresh k st pages label purpose base content hz hkeep hpos halign hdisj hfreed hbnd hdur =>
    refine ⟨_, .alloc c base (t.reg pages * hw.pageWords) ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c) label ((cellKindOf 0).withExec false) purpose (dur (.allocP k st pages label purpose)) (rawLayout (t.reg pages * hw.pageWords)) (joinLabel (t.lab pages) t.ctlLab), ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl,
      ((hrel.withCapLab k _ (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)).set st 1 (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)).lab'⟩
    have hE := Emits.allocP (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k st pages label purpose base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) halign (by rw [← hrel.reg]; exact hbnd)
      (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocPFail k st pages label purpose =>
    refine ⟨_, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl,
      ((hrel.withCapLab k noCap (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)).set st 0 (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)).lab'⟩
    have hE := Emits.allocPFail (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k st pages label purpose (s.dom c) E.dom
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | free k =>
    obtain ⟨lb, hcl⟩ := cellLabel_ex (Execution.ofList evs domB dR (ua0 := ua)) τ (t.cap k)
    refine ⟨t.next, .free c (t.cap k) (dur (.free k))
      (joinLabel (joinLabel lb (t.capLab k)) t.ctlLab), ?_, rfl, fun w => Iff.rfl,
      fun du pre' => Iff.rfl, hnext.lab'⟩
    have hE := Emits.free (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k lb hcl
    exact hE
  | load r k off order ty width =>
    have hloc : t.addr k off = l.addr k off := by
      show wrapLoc ((t.cap k).base + t.reg off) = wrapLoc ((l.cap k).loc + l.reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    obtain ⟨lb, hcl⟩ := cellLabel_ex (Execution.ofList evs domB dR (ua0 := ua)) τ (t.cap k)
    refine ⟨(t.put r (s.word (l.addr k off)) (joinLabel (joinLabel ((Execution.ofList evs domB dR (ua0 := ua)).wordLabel τ (l.addr k off) lb) (l.lab off)) (joinLabel (l.capLab k) l.ctlLab))).next, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl,
      (hrel.set r (s.word (l.addr k off)) (joinLabel (joinLabel (s.wordLabel (l.cap k) (l.addr k off)) (l.lab off)) (joinLabel (l.capLab k) l.ctlLab))).next.relabel
        rfl rfl rfl rfl rfl rfl rfl rfl⟩
    have hE := Emits.load (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) r k off order ty width (visibleUpdate s.durRegion pre (l.addr k off)) (s.word (l.addr k off))
      lb (by rw [hloc]; exact readValue_of E (l.addr k off))
      (fun w hw => by have h := readsAt_of E (l.addr k off); rw [hw] at h; exact h.2.2.1) hcl
    rw [hloc, ← hrel.cap k, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | store k off v order ty width auth =>
    have hloc : t.addr k off = l.addr k off := by
      show wrapLoc ((t.cap k).base + t.reg off) = wrapLoc ((l.cap k).loc + l.reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    refine ⟨t.next, withAi (authIdxB s c l pre auth) (readStep s pre _), ?_,
      withAi_stores _ _, fun w => by rw [withAi_readsFrom], fun du pre' => by rw [withAi_rfVisible], hnext.lab'⟩
    have hE := Emits.store (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k off v order ty width auth (authIdxB s c l pre auth)
      (authIdx_take_transient hrel E hτ hctx₀ hhw₀ auth)
    rw [hloc, ← hrel.cap k, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | swap r k off v order ty width =>
    have hloc : t.addr k off = l.addr k off := by
      show wrapLoc ((t.cap k).base + t.reg off) = wrapLoc ((l.cap k).loc + l.reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    obtain ⟨lb, hcl⟩ := cellLabel_ex (Execution.ofList evs domB dR (ua0 := ua)) τ (t.cap k)
    refine ⟨(t.put r (s.word (l.addr k off)) (joinLabel (joinLabel ((Execution.ofList evs domB dR (ua0 := ua)).wordLabel τ (l.addr k off) lb) (l.lab off)) (joinLabel (l.capLab k) l.ctlLab))).next, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl,
      (hrel.set r (s.word (l.addr k off)) (joinLabel (joinLabel (s.wordLabel (l.cap k) (l.addr k off)) (l.lab off)) (joinLabel (l.capLab k) l.ctlLab))).next.relabel
        rfl rfl rfl rfl rfl rfl rfl rfl⟩
    have hE := Emits.swap (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) r k off v order ty width (visibleUpdate s.durRegion pre (l.addr k off))
      (s.word (l.addr k off)) lb (by rw [hloc]; exact readValue_of E (l.addr k off))
      (fun w hw => by have h := readsAt_of E (l.addr k off); rw [hw] at h; exact h.2.2.1) hcl
    rw [hloc, ← hrel.cap k, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | fence order => exact ⟨_, readStep s pre _, Emits.fence order, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
  | send qid payload label channel released auth =>
    refine ⟨t.next, withAi (authIdxB s c l pre auth) (readStep s pre _), ?_,
      withAi_stores _ _, fun w => by rw [withAi_readsFrom], fun du pre' => by rw [withAi_rfVisible], hnext.lab'⟩
    have hE := Emits.send (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) qid payload label channel released auth (authIdxB s c l pre auth)
      (authIdx_take_transient hrel E hτ hctx₀ hhw₀ auth)
    rw [← hrel.reg, ← hrel.lab, ← hrel.rel, ← hctl] at hE
    exact hE
  | ask qid =>
    refine ⟨t.next, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
    rw [hrel.reg]
    exact Emits.ask qid
  | grant k dst auth =>
    refine ⟨t.next, withAi (authIdxB s c l pre auth) (readStep s pre _), ?_,
      withAi_stores _ _, fun w => by rw [withAi_readsFrom], fun du pre' => by rw [withAi_rfVisible], hnext.lab'⟩
    have hE := Emits.grant (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k dst auth (authIdxB s c l pre auth) (authIdx_take_transient hrel E hτ hctx₀ hhw₀ auth)
    rw [← hrel.reg, ← hrel.cap k, ← hrel.capLab, ← hctl, E.createdLab] at hE
    exact hE
  | quarantine k =>
    refine ⟨t.next, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
    have hE := Emits.quarantine (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c)
      (i := τ) (t := t) k
    rw [← hrel.cap k, ← hrel.capLab, ← hctl, E.createdLab] at hE
    exact hE
  | revoke k =>
    refine ⟨t.next, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
    have hE := Emits.revoke (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k
    rw [← hrel.cap k, ← hrel.capLab, ← hctl, E.createdLab] at hE
    exact hE
  | erase k =>
    refine ⟨t.next, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
    have hE := Emits.erase (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k
    rw [← hrel.cap k] at hE
    exact hE
  | persist k =>
    refine ⟨t.next, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
    have hE := Emits.persist (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c)
      (i := τ) (t := t) k
    rw [← hrel.cap k] at hE
    exact hE
  | protect k =>
    refine ⟨t.protectNext k, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl,
      (hrel.protectNext k).lab'⟩
    have hE := Emits.protect (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c)
      (i := τ) (t := t) k
    rw [← hrel.cap k, E.createdLab, ← hrel.capLab, ← hrel.ctlLab] at hE
    exact hE
  | spawn st r dom =>
    refine ⟨_, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl,
      (hrel.set st 1 (joinLabel (joinLabel (l.lab r) l.ctlLab) s.shapeLab)).next.lab'⟩
    have hE := Emits.spawn (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) st r dom
    rw [← hrel.reg, ← hrel.lab, ← hctl, ← E.shapeEq] at hE
    exact hE
  | spawnFail st r dom =>
    refine ⟨_, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl,
      (hrel.set st 0 (joinLabel (joinLabel (l.lab r) l.ctlLab) s.shapeLab)).next.lab'⟩
    have hE := Emits.spawnFail (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) st r dom
    rw [← hrel.reg, ← hrel.lab, ← hctl, ← E.shapeEq] at hE
    exact hE
  | join r _ =>
    refine ⟨t.next, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
    rw [hrel.reg]
    exact Emits.join r
  | preempt r hne =>
    refine ⟨_, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, (hrel.set r (distinct (s.held (l.reg r))).length (joinLabel (joinLabel (joinLabel (hw.domLevel (s.dom c)) s.shapeLab) (joinLabel
          ((s.held (l.reg r)).foldl (fun a h => joinLabel a (cellLabel s h)) 0) (l.lab r))) l.ctlLab)).next.lab'⟩
    have hE := Emits.preempt (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ) (t := t) r
      (by rw [← hrel.reg]; exact hne.1)
      (by rw [← hrel.reg]; simp only [Execution.ofList]; exact E.startedB (l.reg r) hne.2.1)
      (by
        intro e _ hdisj
        rcases hdisj with ⟨shp, he⟩ | ⟨c0, hsx, shp, he⟩
        · rw [← hrel.reg] at he
          exact E.endedB (l.reg r) hne.2.2.1 e shp (by assumption) (Or.inl he)
        · rw [← hrel.reg] at he
          exact E.endedB (l.reg r) hne.2.2.1 e shp (by assumption) (Or.inr ⟨c0, hsx, shp, he⟩))
      ⟨fun ll rk hl => hne.2.2.2.1 ll rk (by
        have hf : ((Execution.ofList evs domB dR (ua0 := ua)).locksAt τ) ll = s.locks ll :=
          congrFun E.locksAt ll
        rw [← hf, hl, hrel.reg]),
       fun ll => by
        have hf := congrArg (fun p => p.1 (t.reg r) ll) E.ticketsAt
        rw [hf, ← hrel.reg]
        exact hne.2.2.2.2 ll⟩
    rw [← hrel.reg, ← hctl, ← hrel.lab, hdet, ← E.shapeEq, E.held, distinct_map_toHandle, List.length_map, List.foldl_map] at hE
    simp only [E.createdLab] at hE
    exact hE
  | stop => exact absurd rfl hstop
  | switchDomain dom =>
    have hE := Emits.switchDomain (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ) (t := t) dom
    rw [← hctl] at hE
    exact ⟨_, readStep s pre (.switchDomain c dom l.ctlLab), hE, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hrel.cleared.lab'⟩
  | clock r v hiv =>
    have hcong : (Execution.ofList evs domB dR (ua0 := ua)).elapsedWith
        (fun k => match (Execution.ofList evs domB dR (ua0 := ua)).event k with | some e => (Execution.ofList evs domB dR (ua0 := ua)).domainAtDet e.ctx k | none => 0)
        (s.dom c) τ = s.elapsed (s.dom c) := by
      rw [elapsedWith_congr (s.dom c) τ (fun k hk ht => ?_), hel]
      cases hek : (Execution.ofList evs domB dR (ua0 := ua)).event k with
      | none => rw [hek] at ht; exact absurd rfl ht
      | some e =>
        rw [hek] at ht
        have hte : e.tickOf ≠ none := ht
        cases e with
        | tick c' d rd => exact hdetTick k c' d rd hk hek
        | spec c' pc n cell w sc ds => exact hdetSpec k c' pc n cell w ds sc hk hek
        | _ => exact absurd rfl hte
    refine ⟨_, readStep s pre _, Emits.clock r v ⟨fun hiso => by rw [hdet] at hiso; rw [htl]; exact hiv.2 hiso,
        fun hiso => by rw [hdet] at hiso ⊢; exact (hiv.1 hiso).trans hcong.symm⟩, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, ?_⟩
    rw [← hctl, hdet]
    exact (hrel.set r v (joinLabel (hw.domLevel (s.dom c)) l.ctlLab)).next.lab'
  | crypto key nonce purpose algo =>
    refine ⟨t.next, withAi (authIdxB s c l pre algo) (readStep s pre _), ?_,
      withAi_stores _ _, fun w => by rw [withAi_readsFrom], fun du pre' => by rw [withAi_rfVisible], hnext.lab'⟩
    cases nonce with
    | none =>
      have hE := Emits.crypto (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c)
        (i := τ) (t := t) key none purpose algo none (authIdxB s c l pre algo) none
        (authIdx_take_transient hrel E hτ hctx₀ hhw₀ algo) rfl
      rw [← hrel.cap key] at hE
      exact hE
    | some nr =>
      have hE := Emits.crypto (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c)
        (i := τ) (t := t) key (some nr) purpose algo (some ((l.cap nr).loc, s.word (l.cap nr).loc))
        (authIdxB s c l pre algo)
        (visibleUpdate s.durRegion pre (l.cap nr).loc) (authIdx_take_transient hrel E hτ hctx₀ hhw₀ algo)
        ⟨congrArg Handle.base (hrel.cap nr), readsAt_of E _⟩
      rw [← hrel.cap key] at hE
      exact hE
  | mac r key data purpose =>
    refine ⟨_, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, (hrel.setRel r (hw.mac (hw.keyOf (l.cap key).loc (l.cap key).gen) (l.reg data)) (joinLabel (joinLabel (l.lab data) (l.capLab key)) l.ctlLab)
      (decide (¬ TagPurpose purpose))).next.lab'⟩
    have hE := Emits.mac (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ) (t := t) r key
      data purpose
    rw [← hrel.cap key, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | wrap key dest =>
    refine ⟨t.next, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
    have hE := Emits.wrap (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) key dest
    rw [← hrel.cap key, ← hrel.cap dest] at hE
    exact hE
  | lock lk rank _ _ => exact ⟨_, readStep s pre _, Emits.lock lk rank, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
  | lockWait lk rank _ => exact ⟨_, readStep s pre _, Emits.lockWait lk rank, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hrel.lab'⟩
  | unlock lk => exact ⟨_, readStep s pre _, Emits.unlock lk, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
  | ctEq r a b v hv1 hv =>
    obtain ⟨la, hla⟩ := cellLabel_ex (Execution.ofList evs domB dR (ua0 := ua)) τ (t.cap a)
    obtain ⟨lb, hlb⟩ := cellLabel_ex (Execution.ofList evs domB dR (ua0 := ua)) τ (t.cap b)
    refine ⟨(t.putRel r v
      (joinLabel (joinLabel (if hw.reveals c = 0 then joinLabel ((Execution.ofList evs domB dR (ua0 := ua)).wordLabel τ (l.cap a).loc la)
        ((Execution.ofList evs domB dR (ua0 := ua)).wordLabel τ (l.cap b).loc lb) else 0)
        (joinLabel (l.capLab a) (l.capLab b))) l.ctlLab)).next, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl,
      (hrel.setRel r v
        (joinLabel (joinLabel (if hw.reveals c = 0 then joinLabel (s.wordLabel (l.cap a) (l.cap a).loc) (s.wordLabel (l.cap b) (l.cap b).loc) else 0)
          (joinLabel (l.capLab a) (l.capLab b))) l.ctlLab)).next.relabel rfl rfl rfl rfl rfl rfl rfl rfl⟩
    have hE := Emits.ctEq (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) r a b (s.word (l.cap a).loc) (s.word (l.cap b).loc) la lb v _ _ hv1 hv hla hlb (by rw [← hrel.cap a]; exact readsAt_of E _) (by rw [← hrel.cap b]; exact readsAt_of E _)
    simp only [← hrel.cap a, ← hrel.cap b, ← hrel.capLab, ← hctl] at hE
    exact hE
  | mark p => exact ⟨_, readStep s pre _, Emits.mark p, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
  | require p => exact ⟨_, readStep s pre _, Emits.require p, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
  | assert r =>
    refine ⟨t.next, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
    have hE := Emits.assert (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) r
    rw [← hrel.reg] at hE
    exact hE
  | share k dst =>
    refine ⟨t.next, readStep s pre _, ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl, hnext.lab'⟩
    have hE := Emits.share (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
      (t := t) k dst
    rw [← hrel.cap k, ← hrel.reg, ← hrel.capLab, ← hctl, E.createdLab] at hE
    exact hE

/-- A transient start that A records as a success is a success in B: B's transient run refuses no start. -/
theorem sim_emitT_start {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat} {t : TCtl} {e₀ : Ev} (dur : Instr → Nat)
    (hx : Exec hw s c l d tl i (some r) l') (hd : d = dur i) (hstop : i ≠ .stop)
    (hns : ∀ c₀ c' dm, r ≠ .spawnFail c₀ c' dm)
    (hrel : CtlRel evs c τ l t) (E : EmitCtx s c evs pre domB dR ua τ)
    (hτ : evs[τ]? = some e₀) (hctx₀ : e₀.ctx = c) (hhw₀ : e₀.ofHw = false)
    (htl : (Execution.ofList evs domB dR (ua0 := ua)).timelineBefore τ = tl)
    {F : Nat → Nat}
    (hdet : (Execution.ofList evs domB dR (ua0 := ua)).domainAtDet c τ = s.dom c)
    (hdetTick : ∀ k c' d _rd, k < τ → (Execution.ofList evs domB dR (ua0 := ua)).event k = some (.tick c' d _rd) →
      (Execution.ofList evs domB dR (ua0 := ua)).domainAtDet c' k = F k)
    (hdetSpec : ∀ k c' pc n cell w ds sc, k < τ →
      (Execution.ofList evs domB dR (ua0 := ua)).event k = some (.spec c' pc n cell w sc ds) →
      (Execution.ofList evs domB dR (ua0 := ua)).domainAtDet c' k = F k)
    (hel : (Execution.ofList evs domB dR (ua0 := ua)).elapsedWith F (s.dom c) τ = s.elapsed (s.dom c)) :
    ∃ t' e, (∀ c₀ c' dm, e ≠ .spawnFail c₀ c' dm) ∧ Emits (Execution.ofList evs domB dR (ua0 := ua)) hw dur c τ t i e t' ∧
      e.stores = (readStep s pre r).stores ∧
      (∀ w, e.ReadsFrom w ↔ (readStep s pre r).ReadsFrom w) ∧
      (∀ (du : Option (Nat × Nat)) (pre' : List Ev), e.RfVisible du pre' ↔ (readStep s pre r).RfVisible du pre') ∧
      CtlRel evs c τ l' { t' with lab := l'.lab } := by
  by_cases hi : ∃ st rr dom, i = .spawn st rr dom
  · obtain ⟨st, rr, dom, rfl⟩ := hi
    cases hx with
    | spawn =>
      refine ⟨_, readStep s pre (.spawn c (l.reg rr) dom), (fun _ _ _ h => by cases h), ?_, rfl, fun w => Iff.rfl, fun du pre' => Iff.rfl,
        (hrel.set st 1 (joinLabel (joinLabel (l.lab rr) l.ctlLab) s.shapeLab)).next.lab'⟩
      have hE := Emits.spawn (x := Execution.ofList evs domB dR (ua0 := ua)) (hw := hw) (dur := dur) (c := c) (i := τ)
        (t := t) st rr dom
      rw [← hrel.reg, ← hrel.lab, ← hrel.ctlLab, ← E.shapeEq] at hE
      exact hE
    | spawnFail => exact absurd rfl (hns _ _ _)
  · obtain ⟨t', e, hem, hrest⟩ := sim_emitT dur hx hd hstop hrel E hτ hctx₀ hhw₀ htl hdet hdetTick hdetSpec hel
    refine ⟨t', e, ?_, hem, hrest⟩
    rintro c₀ c' dm rfl
    cases hem
    exact hi ⟨_, _, _, rfl⟩

end Gabbro.Core.AB
