module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemRunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The stale, forward, allocation and current cases of transient determinacy for
  `p_mem` (assignment K3-W2b, extracted from `MemProbSecureA.lean` so each
  declaration elaborates within its heartbeat budget).
-/

/-- Stale case of transient determinacy for `p_mem`. -/
theorem transient_det_mem_stale {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {hw : Hw} {s : State} {c : Ctx}
    {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)}
    {l : Ctl} {w w' ds : Nat} {r k off : Reg} {order : Order}
    {ty width v lb : Nat} {f : Bool} {c' : Ctx} {a' : Loc}
    {nt : Nat} {idx : Nat} {sc0 : List TChoice}
    (hinstr : (M.code txt).instr l.pc = some (.load r k off order ty width))
    (hcond : (c' = c ∧ a' = l.addr k off ∧ hw.storeBypass = true ∧
      (f = true → hw.specBarrier = false)) ∨ hw.bufferSampling = true)
    (hbypass : s.bypass[idx]? = some (c', a', v, f))
    (htail : Transient (M.code txt) hw s c tl
      (done ++ [(c, hw.dur (.load r k off order ty width) w
        (ctlView l (.load r k off order ty width)))]) fw nt (l.set r v lb).next
      (hw.touch w (.load r k off order ty width)
        (touchOf l (l.set r v lb).next (.load r k off order ty width))) w' ds sc0)
    (ih : ∀ {done2 n2 l2 w2' ds2},
      Transient (M.code txt) hw s c tl done2 fw n2 l2
          (hw.touch w (.load r k off order ty width)
            (touchOf l (l.set r v lb).next (.load r k off order ty width))) w2' ds2 sc0 →
      ((l.set r v lb).next).pc = l2.pc → (∀ r', ((l.set r v lb).next).reg r' = l2.reg r') →
      (∀ r, ((l.set r v lb).next).cap r = l2.cap r) →
      ((l.set r v lb).next).ctl = l2.ctl →
      (∀ r', r' ≠ 3 → ((l.set r v lb).next).lab r' = l2.lab r') →
      nt = n2 ∧ w' = w2' ∧ ds = ds2)
    {done2 : List (Ctx × Nat)} {n2 : Nat} {l2 : Ctl} {w2' ds2 : Nat}
    (h2 : Transient (M.code txt) hw s c tl done2 fw n2 l2 w w2' ds2 (.stale idx :: sc0))
    (hpc : l.pc = l2.pc) (hreg : ∀ r, l.reg r = l2.reg r) (hcap : ∀ r, l.cap r = l2.cap r)
    (hctl : l.ctl = l2.ctl) (hlab : ∀ r, r ≠ 3 → l.lab r = l2.lab r) :
    nt + 1 = n2 ∧ w' = w2' ∧
      hw.dur (.load r k off order ty width) w (ctlView l (.load r k off order ty width)) + ds = ds2 := by
    cases h2 with
    | stale idx2 hinstr2 hcond2 hbypass2 htail2 =>
        rename_i _n _ds r2 k2 off2 order2 ty2 width2 v2 lb2 f2 c'2 a'2
        obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
          ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · have hr : r = 3 := congrArg (fun i : Instr => match i with | .load r _ _ _ _ _ => r | _ => 0) hi
          subst hr
          have hk : k = 1 := congrArg (fun i : Instr => match i with | .load _ k _ _ _ _ => k | _ => 0) hi
          subst hk
          have hoff : off = 4 := congrArg (fun i : Instr => match i with | .load _ _ off _ _ _ => off | _ => 0) hi
          subst hoff
          have horder : order = .sc := congrArg (fun i : Instr => match i with | .load _ _ _ o _ _ => o | _ => .rlx) hi
          subst horder
          have hty : ty = 0 := congrArg (fun i : Instr => match i with | .load _ _ _ _ ty _ => ty | _ => 0) hi
          subst hty
          have hwidth : width = 1 := congrArg (fun i : Instr => match i with | .load _ _ _ _ _ w => w | _ => 0) hi
          subst hwidth
          have hinstrw : (M.code txt).instr l2.pc = some (.load 3 1 4 .sc 0 1) := by
            rw [← hpc]
            exact hinstr
          cases Option.some.inj (hinstr2.symm.trans hinstrw)
          rw [hbypass] at hbypass2
          cases hbypass2
          have hpc' : (((l.set 3 v lb).next).pc) = (((l2.set 3 v lb2).next).pc) := by
            simp only [Ctl.next, Ctl.set]
            rw [hpc]
          have hreg' : ∀ r, (((l.set 3 v lb).next).reg r) =
              (((l2.set 3 v lb2).next).reg r) := fun r => by
            by_cases hr : r = 3
            · subst hr
              simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
            · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
              exact hreg r
          have hlab' : ∀ r, r ≠ 3 → (((l.set 3 v lb).next).lab r) =
              (((l2.set 3 v lb2).next).lab r) := fun r hr => by
            simp only [Ctl.set, Ctl.next, upd, if_neg hr]
            exact hlab r hr
          have haddr : l.addr 1 4 = l2.addr 1 4 := by
            simp only [Ctl.addr, hcap 1, hreg 4]
          have htouch : hw.touch w (.load 3 1 4 .sc 0 1)
              (touchOf l ((l.set 3 v lb).next) (.load 3 1 4 .sc 0 1)) =
              hw.touch w (.load 3 1 4 .sc 0 1)
              (touchOf l2 ((l2.set 3 v lb2).next) (.load 3 1 4 .sc 0 1)) :=
            congrArg (hw.touch w (.load 3 1 4 .sc 0 1)) (by
              have htaddr : touchAddr l (.load 3 1 4 .sc 0 1) = touchAddr l2 (.load 3 1 4 .sc 0 1) := haddr
              have hbases : cellBases l (.load 3 1 4 .sc 0 1) = cellBases l2 (.load 3 1 4 .sc 0 1) 
                := by simp only [cellBases, hcap]
              simp only [touchOf, Touch.mk.injEq]
              exact ⟨hpc, hpc', htaddr, funext hreg, funext hreg', hbases, rfl⟩)
          rw [← htouch] at htail2
          obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
          exact ⟨by rw [hn], hw2, by
            have hview : ctlView l (.load 3 1 4 .sc 0 1) =
                ctlView l2 (.load 3 1 4 .sc 0 1) := by
              simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap, haddr]
            rw [hview, hd]⟩
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
    | squash hnotfits2 =>
        have haddr : l.addr k off = l2.addr k off := by
          simp only [Ctl.addr, hcap k, hreg off]
        refine (hnotfits2 ⟨_, _, _, _, _, _, _, _, _, _, by rw [← hpc]; exact hinstr, hbypass, ?_⟩).elim
        rcases hcond with ⟨h1, h2, h3, h4⟩ | h5
        · exact Or.inl ⟨h1, by rw [haddr] at h2; exact h2, h3, h4⟩
        · exact Or.inr h5

/-- Forward case of transient determinacy for `p_mem`. -/
theorem transient_det_mem_forward {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {hw : Hw} {s : State} {c : Ctx}
    {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)}
    {l : Ctl} {w w' ds : Nat} {r k off : Reg} {order : Order}
    {ty width v lb : Nat} {a' : Loc} {nt : Nat} {idx : Nat} {sc0 : List TChoice}
    (hinstr : (M.code txt).instr l.pc = some (.load r k off order ty width))
    (hfw : fw[idx]? = some (a', v))
    (hcond : a' = l.addr k off ∨ hw.storeBypass = true)
    (htail : Transient (M.code txt) hw s c tl
      (done ++ [(c, hw.dur (.load r k off order ty width) w
        (ctlView l (.load r k off order ty width)))]) fw nt (l.set r v lb).next
      (hw.touch w (.load r k off order ty width)
        (touchOf l (l.set r v lb).next (.load r k off order ty width))) w' ds sc0)
    (ih : ∀ {done2 n2 l2 w2' ds2},
      Transient (M.code txt) hw s c tl done2 fw n2 l2
          (hw.touch w (.load r k off order ty width)
            (touchOf l (l.set r v lb).next (.load r k off order ty width))) w2' ds2 sc0 →
      ((l.set r v lb).next).pc = l2.pc → (∀ r', ((l.set r v lb).next).reg r' = l2.reg r') →
      (∀ r, ((l.set r v lb).next).cap r = l2.cap r) →
      ((l.set r v lb).next).ctl = l2.ctl →
      (∀ r', r' ≠ 3 → ((l.set r v lb).next).lab r' = l2.lab r') →
      nt = n2 ∧ w' = w2' ∧ ds = ds2)
    {done2 : List (Ctx × Nat)} {n2 : Nat} {l2 : Ctl} {w2' ds2 : Nat}
    (h2 : Transient (M.code txt) hw s c tl done2 fw n2 l2 w w2' ds2 (.forward idx :: sc0))
    (hpc : l.pc = l2.pc) (hreg : ∀ r, l.reg r = l2.reg r) (hcap : ∀ r, l.cap r = l2.cap r)
    (hctl : l.ctl = l2.ctl) (hlab : ∀ r, r ≠ 3 → l.lab r = l2.lab r) :
    nt + 1 = n2 ∧ w' = w2' ∧
      hw.dur (.load r k off order ty width) w (ctlView l (.load r k off order ty width)) + ds = ds2 := by
    cases h2 with
    | forward idx2 hinstr2 hfw2 hcond2 htail2 =>
        rename_i _n _ds r2 k2 off2 order2 ty2 width2 v2 lb2 a'2
        obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
          ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · have hr : r = 3 := congrArg (fun i : Instr => match i with | .load r _ _ _ _ _ => r | _ => 0) hi
          subst hr
          have hk : k = 1 := congrArg (fun i : Instr => match i with | .load _ k _ _ _ _ => k | _ => 0) hi
          subst hk
          have hoff : off = 4 := congrArg (fun i : Instr => match i with | .load _ _ off _ _ _ => off | _ => 0) hi
          subst hoff
          have horder : order = .sc := congrArg (fun i : Instr => match i with | .load _ _ _ o _ _ => o | _ => .rlx) hi
          subst horder
          have hty : ty = 0 := congrArg (fun i : Instr => match i with | .load _ _ _ _ ty _ => ty | _ => 0) hi
          subst hty
          have hwidth : width = 1 := congrArg (fun i : Instr => match i with | .load _ _ _ _ _ w => w | _ => 0) hi
          subst hwidth
          have hinstrw : (M.code txt).instr l2.pc = some (.load 3 1 4 .sc 0 1) := by
            rw [← hpc]
            exact hinstr
          cases Option.some.inj (hinstr2.symm.trans hinstrw)
          rw [hfw] at hfw2
          cases hfw2
          have hpc' : (((l.set 3 v lb).next).pc) = (((l2.set 3 v lb2).next).pc) := by
            simp only [Ctl.next, Ctl.set]
            rw [hpc]
          have hreg' : ∀ r, (((l.set 3 v lb).next).reg r) =
              (((l2.set 3 v lb2).next).reg r) := fun r => by
            by_cases hr : r = 3
            · subst hr
              simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
            · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
              exact hreg r
          have hlab' : ∀ r, r ≠ 3 → (((l.set 3 v lb).next).lab r) =
              (((l2.set 3 v lb2).next).lab r) := fun r hr => by
            simp only [Ctl.set, Ctl.next, upd, if_neg hr]
            exact hlab r hr
          have haddr : l.addr 1 4 = l2.addr 1 4 := by
            simp only [Ctl.addr, hcap 1, hreg 4]
          have htouch : hw.touch w (.load 3 1 4 .sc 0 1)
              (touchOf l ((l.set 3 v lb).next) (.load 3 1 4 .sc 0 1)) =
              hw.touch w (.load 3 1 4 .sc 0 1)
              (touchOf l2 ((l2.set 3 v lb2).next) (.load 3 1 4 .sc 0 1)) :=
            congrArg (hw.touch w (.load 3 1 4 .sc 0 1)) (by
              have htaddr : touchAddr l (.load 3 1 4 .sc 0 1) = touchAddr l2 (.load 3 1 4 .sc 0 1) := haddr
              have hbases : cellBases l (.load 3 1 4 .sc 0 1) = cellBases l2 (.load 3 1 4 .sc 0 1) 
                := by simp only [cellBases, hcap]
              simp only [touchOf, Touch.mk.injEq]
              exact ⟨hpc, hpc', htaddr, funext hreg, funext hreg', hbases, rfl⟩)
          rw [← htouch] at htail2
          obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
          exact ⟨by rw [hn], hw2, by
            have hview : ctlView l (.load 3 1 4 .sc 0 1) =
                ctlView l2 (.load 3 1 4 .sc 0 1) := by
              simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap, haddr]
            rw [hview, hd]⟩
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
    | squash hnotfits2 =>
        have haddr : l.addr k off = l2.addr k off := by
          simp only [Ctl.addr, hcap k, hreg off]
        refine (hnotfits2 ⟨_, _, _, _, _, _, _, _, by rw [← hpc]; exact hinstr, hfw, ?_⟩).elim
        rcases hcond with h2 | h2
        · exact Or.inl (by rw [haddr] at h2; exact h2)
        · exact Or.inr h2

/-- Allocation case of transient determinacy for `p_mem`. -/
theorem transient_det_mem_alloc {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {hw : Hw} {s : State} {c : Ctx}
    {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)}
    {l : Ctl} {w w' ds : Nat} {k size : Reg}
    {label kind purpose : Nat} {layout : Nat → Option (Nat × Nat)} {exec : Bool}
    {nt : Nat} {base1 : Nat} {sc0 : List TChoice}
    (hinstr : (M.code txt).instr l.pc =
      some (.alloc k size label kind purpose layout exec))
    (htail : Transient (M.code txt) hw s c tl
      (done ++ [(c, hw.dur (.alloc k size label kind purpose layout exec) w
        (ctlView l (.alloc k size label kind purpose layout exec)))])
      fw nt (l.withCap k ⟨base1, 0, true⟩)
      (hw.touch w (.alloc k size label kind purpose layout exec)
        (touchOf l (l.withCap k ⟨base1, 0, true⟩)
          (.alloc k size label kind purpose layout exec))) w' ds sc0)
    (ih : ∀ {done2 n2 l2 w2' ds2},
      Transient (M.code txt) hw s c tl done2 fw n2 l2
          (hw.touch w (.alloc k size label kind purpose layout exec)
            (touchOf l (l.withCap k ⟨base1, 0, true⟩)
              (.alloc k size label kind purpose layout exec))) w2' ds2 sc0 →
      (l.withCap k ⟨base1, 0, true⟩).pc = l2.pc →
      (∀ r, (l.withCap k ⟨base1, 0, true⟩).reg r = l2.reg r) →
      (∀ r, (l.withCap k ⟨base1, 0, true⟩).cap r = l2.cap r) →
      (l.withCap k ⟨base1, 0, true⟩).ctl = l2.ctl →
      (∀ r, r ≠ 3 → (l.withCap k ⟨base1, 0, true⟩).lab r = l2.lab r) →
      nt = n2 ∧ w' = w2' ∧ ds = ds2)
    {done2 : List (Ctx × Nat)} {n2 : Nat} {l2 : Ctl} {w2' ds2 : Nat}
    (h2 : Transient (M.code txt) hw s c tl done2 fw n2 l2 w w2' ds2 (.alloc base1 :: sc0))
    (hpc : l.pc = l2.pc) (hreg : ∀ r, l.reg r = l2.reg r) (hcap : ∀ r, l.cap r = l2.cap r)
    (hctl : l.ctl = l2.ctl) (hlab : ∀ r, r ≠ 3 → l.lab r = l2.lab r) :
    nt + 1 = n2 ∧ w' = w2' ∧
      hw.dur (.alloc k size label kind purpose layout exec) w
        (ctlView l (.alloc k size label kind purpose layout exec)) + ds = ds2 := by
    cases h2 with
    | alloc base2 hinstr2 htail2 =>
        obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
          ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
          simp only [reduceCtorEq] at hi
    | allocS base2 hinstr2 htail2 =>
        have hinstrw : (M.code txt).instr l2.pc =
            some (.alloc k size label kind purpose layout exec) := by
          rw [← hpc]
          exact hinstr
        cases Option.some.inj (hinstr2.symm.trans hinstrw)
    | squash hnotfits2 =>
        exact (hnotfits2 (Or.inl ⟨k, size, label, kind, purpose, layout, exec,
          by rw [← hpc]; exact hinstr⟩)).elim
    | allocP base2 hinstr2 htail2 =>
        have hinstrw : (M.code txt).instr l2.pc =
            some (.alloc k size label kind purpose layout exec) := by
          rw [← hpc]
          exact hinstr
        cases Option.some.inj (hinstr2.symm.trans hinstrw)

/-- Reporting-allocation case of transient determinacy for `p_mem`. -/
theorem transient_det_mem_allocS {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {hw : Hw} {s : State} {c : Ctx}
    {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)}
    {l : Ctl} {w w' ds : Nat} {k st size : Reg}
    {label kind purpose : Nat} {layout : Nat → Option (Nat × Nat)} {exec : Bool}
    {nt : Nat} {base1 : Nat} {sc0 : List TChoice}
    (hinstr : (M.code txt).instr l.pc =
      some (.allocS k st size label kind purpose layout exec))
    (htail : Transient (M.code txt) hw s c tl
      (done ++ [(c, hw.dur (.allocS k st size label kind purpose layout exec) w
        (ctlView l (.allocS k st size label kind purpose layout exec)))])
      fw nt ((l.withCap k ⟨base1, 0, true⟩).set st 1 0)
      (hw.touch w (.allocS k st size label kind purpose layout exec)
        (touchOf l ((l.withCap k ⟨base1, 0, true⟩).set st 1 0)
          (.allocS k st size label kind purpose layout exec))) w' ds sc0)
    (ih : ∀ {done2 n2 l2 w2' ds2},
      Transient (M.code txt) hw s c tl done2 fw n2 l2
          (hw.touch w (.allocS k st size label kind purpose layout exec)
            (touchOf l ((l.withCap k ⟨base1, 0, true⟩).set st 1 0)
              (.allocS k st size label kind purpose layout exec))) w2' ds2 sc0 →
      (((l.withCap k ⟨base1, 0, true⟩).set st 1 0)).pc = l2.pc →
      (∀ r, (((l.withCap k ⟨base1, 0, true⟩).set st 1 0)).reg r = l2.reg r) →
      (∀ r, (((l.withCap k ⟨base1, 0, true⟩).set st 1 0)).cap r = l2.cap r) →
      (((l.withCap k ⟨base1, 0, true⟩).set st 1 0)).ctl = l2.ctl →
      (∀ r, r ≠ 3 → (((l.withCap k ⟨base1, 0, true⟩).set st 1 0)).lab r = l2.lab r) →
      nt = n2 ∧ w' = w2' ∧ ds = ds2)
    {done2 : List (Ctx × Nat)} {n2 : Nat} {l2 : Ctl} {w2' ds2 : Nat}
    (h2 : Transient (M.code txt) hw s c tl done2 fw n2 l2 w w2' ds2 (.alloc base1 :: sc0))
    (hpc : l.pc = l2.pc) (hreg : ∀ r, l.reg r = l2.reg r) (hcap : ∀ r, l.cap r = l2.cap r)
    (hctl : l.ctl = l2.ctl) (hlab : ∀ r, r ≠ 3 → l.lab r = l2.lab r) :
    nt + 1 = n2 ∧ w' = w2' ∧
      hw.dur (.allocS k st size label kind purpose layout exec) w
        (ctlView l (.allocS k st size label kind purpose layout exec)) + ds = ds2 := by
    cases h2 with
    | allocS base2 hinstr2 htail2 =>
        obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
          ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr
        · simp only [reduceCtorEq] at hi
        · cases hi
          have hinstrw : (M.code txt).instr l2.pc =
              some (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) := by
            rw [← hpc]
            exact hinstr
          cases Option.some.inj (hinstr2.symm.trans hinstrw)
          have hreg' : ∀ r, (((l.withCap 1 ⟨base1, 0, true⟩).set 8 1 0).reg r) =
              (((l2.withCap 1 ⟨base1, 0, true⟩).set 8 1 0).reg r) := fun r => by
            by_cases hr : r = 8
            · subst hr
              simp only [Ctl.set, upd, ↓reduceIte]
            · simp only [Ctl.set, upd, if_neg hr, Ctl.withCap]
              exact hreg r
          have hcap' : ∀ r, (((l.withCap 1 ⟨base1, 0, true⟩).set 8 1 0).cap r) =
              (((l2.withCap 1 ⟨base1, 0, true⟩).set 8 1 0).cap r) := fun r => by
            by_cases hr : r = 1
            · subst hr
              simp only [Ctl.set, Ctl.withCap, upd, ↓reduceIte]
            · simp only [Ctl.set, Ctl.withCap, upd, if_neg hr]
              exact hcap r
          have hlab' : ∀ r, r ≠ 3 → (((l.withCap 1 ⟨base1, 0, true⟩).set 8 1 0).lab r) =
              (((l2.withCap 1 ⟨base1, 0, true⟩).set 8 1 0).lab r) := fun r hr => by
            by_cases hr8 : r = 8
            · subst hr8
              simp only [Ctl.set, upd, ↓reduceIte]
            · simp only [Ctl.set, upd, if_neg hr8, Ctl.withCap]
              exact hlab r hr
          have htouch : hw.touch w (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)
              (touchOf l ((l.withCap 1 ⟨base1, 0, true⟩).set 8 1 0)
                (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)) =
              hw.touch w (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)
              (touchOf l2 ((l2.withCap 1 ⟨base1, 0, true⟩).set 8 1 0)
                (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)) :=
            congrArg (hw.touch w (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)) (by
              have htaddr : touchAddr l (.allocS 1 8 0 0 0 0 (fun _ => some (0,
                1)) false) = touchAddr l2 (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) := rfl
              have hbases : cellBases l (.allocS 1 8 0 0 0 0 (fun _ => some (0,
                1)) false) = cellBases l2 (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) := rfl
              simp only [touchOf, Touch.mk.injEq]
              exact ⟨hpc, congrArg (· + 1) hpc, htaddr, funext hreg, funext hreg', hbases, rfl⟩)
          rw [← htouch] at htail2
          obtain ⟨hn, hw2, hd⟩ := ih htail2 (congrArg (· + 1) hpc) hreg' hcap' hctl hlab'
          exact ⟨by rw [hn], hw2, by
            have hview : ctlView l (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) =
                ctlView l2 (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) := by
              simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
            rw [hview, hd]⟩
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
    | alloc base2 hinstr2 htail2 =>
        have hinstrw : (M.code txt).instr l2.pc =
            some (.allocS k st size label kind purpose layout exec) := by
          rw [← hpc]
          exact hinstr
        have hk : (0 : Nat) = 1 := congrArg (fun i : Instr => match i with
          | .allocS _ _ _ _ _ _ _ _ => 1 | .alloc _ _ _ _ _ _ _ => 0 | _ => 0)
          (Option.some.inj (hinstr2.symm.trans hinstrw))
        cases hk
    | allocP base2 hinstr2 htail2 =>
        have hinstrw : (M.code txt).instr l2.pc =
            some (.allocS k st size label kind purpose layout exec) := by
          rw [← hpc]
          exact hinstr
        have hk : (1 : Nat) = 0 := congrArg (fun i : Instr => match i with
          | .allocP _ _ _ _ _ => 1 | .allocS _ _ _ _ _ _ _ _ => 0 | _ => 0)
          (Option.some.inj (hinstr2.symm.trans hinstrw))
        cases hk
    | squash hnotfits2 =>
        exact (hnotfits2 (Or.inr (Or.inl ⟨k, st, size, label, kind, purpose, layout,
          exec, by rw [← hpc]; exact hinstr⟩))).elim

/-- Current case of transient determinacy for `p_mem`. -/
theorem transient_det_mem_current {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {hw : Hw} {s : State} {c : Ctx}
    {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)}
    {l : Ctl} {w w' ds : Nat} {r k off : Reg} {order : Order}
    {ty width lb : Nat} {nt : Nat} {a : Nat} {sc0 : List TChoice}
    (hinstr : (M.code txt).instr l.pc = some (.load r k off order ty width))
    (hcond : hw.bufferSampling = true ∨ hw.specFollowsCode = false)
    (htail : Transient (M.code txt) hw s c tl
      (done ++ [(c, hw.dur (.load r k off order ty width) w
        (ctlView l (.load r k off order ty width)))]) fw nt (l.set r (s.word a) lb).next
      (hw.touch w (.load r k off order ty width)
        (touchOf l (l.set r (s.word a) lb).next (.load r k off order ty width))) w' ds sc0)
    (ih : ∀ {done2 n2 l2 w2' ds2},
      Transient (M.code txt) hw s c tl done2 fw n2 l2
          (hw.touch w (.load r k off order ty width)
            (touchOf l (l.set r (s.word a) lb).next (.load r k off order ty width))) w2' ds2 sc0 →
      ((l.set r (s.word a) lb).next).pc = l2.pc →
      (∀ r', ((l.set r (s.word a) lb).next).reg r' = l2.reg r') →
      (∀ r, ((l.set r (s.word a) lb).next).cap r = l2.cap r) →
      ((l.set r (s.word a) lb).next).ctl = l2.ctl →
      (∀ r', r' ≠ 3 → ((l.set r (s.word a) lb).next).lab r' = l2.lab r') →
      nt = n2 ∧ w' = w2' ∧ ds = ds2)
    {done2 : List (Ctx × Nat)} {n2 : Nat} {l2 : Ctl} {w2' ds2 : Nat}
    (h2 : Transient (M.code txt) hw s c tl done2 fw n2 l2 w w2' ds2 (.current a :: sc0))
    (hpc : l.pc = l2.pc) (hreg : ∀ r, l.reg r = l2.reg r) (hcap : ∀ r, l.cap r = l2.cap r)
    (hctl : l.ctl = l2.ctl) (hlab : ∀ r, r ≠ 3 → l.lab r = l2.lab r) :
    nt + 1 = n2 ∧ w' = w2' ∧
      hw.dur (.load r k off order ty width) w (ctlView l (.load r k off order ty width)) + ds = ds2 := by
    cases h2 with
    | current a2 hinstr2 hcond2 htail2 =>
        rename_i _n _ds r2 k2 off2 order2 ty2 width2 lb2
        obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
          ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · have hr : r = 3 := congrArg (fun i : Instr => match i with | .load r _ _ _ _ _ => r | _ => 0) hi
          subst hr
          have hk : k = 1 := congrArg (fun i : Instr => match i with | .load _ k _ _ _ _ => k | _ => 0) hi
          subst hk
          have hoff : off = 4 := congrArg (fun i : Instr => match i with | .load _ _ off _ _ _ => off | _ => 0) hi
          subst hoff
          have horder : order = .sc := congrArg (fun i : Instr => match i with | .load _ _ _ o _ _ => o | _ => .rlx) hi
          subst horder
          have hty : ty = 0 := congrArg (fun i : Instr => match i with | .load _ _ _ _ ty _ => ty | _ => 0) hi
          subst hty
          have hwidth : width = 1 := congrArg (fun i : Instr => match i with | .load _ _ _ _ _ w => w | _ => 0) hi
          subst hwidth
          have hinstrw : (M.code txt).instr l2.pc = some (.load 3 1 4 .sc 0 1) := by
            rw [← hpc]
            exact hinstr
          cases Option.some.inj (hinstr2.symm.trans hinstrw)
          have hpc' : (((l.set 3 (s.word a) lb).next).pc) = (((l2.set 3 (s.word a) lb2).next).pc) := by
            simp only [Ctl.next, Ctl.set]
            rw [hpc]
          have hreg' : ∀ r, (((l.set 3 (s.word a) lb).next).reg r) =
              (((l2.set 3 (s.word a) lb2).next).reg r) := fun r => by
            by_cases hr : r = 3
            · subst hr
              simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
            · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
              exact hreg r
          have hlab' : ∀ r, r ≠ 3 → (((l.set 3 (s.word a) lb).next).lab r) =
              (((l2.set 3 (s.word a) lb2).next).lab r) := fun r hr => by
            simp only [Ctl.set, Ctl.next, upd, if_neg hr]
            exact hlab r hr
          have haddr : l.addr 1 4 = l2.addr 1 4 := by
            simp only [Ctl.addr, hcap 1, hreg 4]
          have htouch : hw.touch w (.load 3 1 4 .sc 0 1)
              (touchOf l ((l.set 3 (s.word a) lb).next) (.load 3 1 4 .sc 0 1)) =
              hw.touch w (.load 3 1 4 .sc 0 1)
              (touchOf l2 ((l2.set 3 (s.word a) lb2).next) (.load 3 1 4 .sc 0 1)) :=
            congrArg (hw.touch w (.load 3 1 4 .sc 0 1)) (by
              have htaddr : touchAddr l (.load 3 1 4 .sc 0 1) = touchAddr l2 (.load 3 1 4 .sc 0 1) := haddr
              have hbases : cellBases l (.load 3 1 4 .sc 0 1) = cellBases l2 (.load 3 1 4 .sc 0 1) 
                := by simp only [cellBases, hcap]
              simp only [touchOf, Touch.mk.injEq]
              exact ⟨hpc, hpc', htaddr, funext hreg, funext hreg', hbases, rfl⟩)
          rw [← htouch] at htail2
          obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
          exact ⟨by rw [hn], hw2, by
            have hview : ctlView l (.load 3 1 4 .sc 0 1) =
                ctlView l2 (.load 3 1 4 .sc 0 1) := by
              simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap, haddr]
            rw [hview, hd]⟩
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
        · simp only [reduceCtorEq] at hi
    | squash hnotfits2 =>
        exact (hnotfits2 ⟨⟨_, _, _, _, _, _, by rw [← hpc]; exact hinstr⟩, hcond⟩).elim


end Gabbro.Core.Goal.M1.Inout
