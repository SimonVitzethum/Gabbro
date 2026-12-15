module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemSecureProbA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Probabilistic noninterference over machine A for `p_mem` (assignment K3-W2b):
  two valid adversaries that pick alike at every level on a common history pick
  literally alike, since every step from an invariant state is determined by its
  pick (acting steps by the instruction at the address and the pick's event,
  transient runs by their script, receipts at label `0` by their message), and
  nothing draws, so the expectation over a common history agrees by induction.
  Transient determinacy is generalized to controls agreeing off register `3`'s
  label, which a stale or forwarded load may set arbitrarily.
-/

/-- No choice draws in `p_mem`: it declares no random question. -/
theorem randomDraw_mem_none {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) (ch : Choice) : randomDraw (M.decl txt) ch.1 = none := by
  obtain ⟨eopt, st⟩ := ch
  cases eopt with
  | none => rfl
  | some e =>
      cases e with
      | act c r v d cell w => rfl
      | env r =>
          cases r <;> first
            | rfl
            | simp only [randomDraw, F.randomF, ↓reduceIte]
      | spec c pc n cell w sc ds => rfl
      | noise cell w => rfl
      | glitch c pc r v cap => rfl

/-- The step taken at `p_mem` when a draw is filled is the adversary's pick, since
    nothing draws. -/
theorem withDraw_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) (u : CSys) (ch : Choice) (d : Nat) :
    withDraw (M.decl txt) u ch d = ch := by
  simp only [withDraw, randomDraw_mem_none F ch]

/-- Every history a valid adversary reaches in `p_mem` keeps the invariant. -/
theorem reached_inv_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {A : Adversary} (hvalid : A.Valid (M.code txt) (M.decl txt) h (M.init txt)) :
    ∀ {hist : List Choice}, Reached (M.decl txt) (M.init txt) A hist →
      MemInv base (lastState (M.init txt) hist) := by
  intro hist hreach
  induction hreach with
  | nil => exact memInv_init F
  | step d hd hreach ih =>
      rename_i hist0
      have hd0 : Drawable ((randomDraw (M.decl txt) (A hist0).1).map fun r => r.2.2) d := by
        rw [randomDraw_mem_none F]
        intro ws hws
        cases hws
      have hstep := hvalid hist0 d hreach hd0
      rw [withDraw_mem F] at hstep
      have hlast : lastState (M.init txt) (hist0 ++ [A hist0]) = (A hist0).2 := by
        simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.map_some, Option.getD_some]
      simp only [randomDraw_mem_none F, Option.map_none]
      rw [hlast]
      rcases hstep with hstep | ⟨-, hstate⟩
      · exact (cstep_mem_class F hf hc ih hstep).1
      · rw [hstate]
        exact ih

/-- A transient run of `p_mem` is determined by its script, up to the label of
    register `3`: the only instructions it can meet are the nine body forms, whose
    executions are unique given the control off that label (an allocation runs by
    its own rule, at the base its script names), a choice that does not fit ends
    it, and every other choice is given by its head. -/
theorem transient_det_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {hw : Hw} {s : State} {c : Ctx} {tl : List (Ctx × Nat)} :
    ∀ {done fw : List (Ctx × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {sc : List TChoice},
      Transient (M.code txt) hw s c tl done fw n l w w' ds sc →
      ∀ {done2 fw2 : List (Ctx × Nat)} {n2 : Nat} {l2 : Ctl} {w2' ds2 : Nat},
      Transient (M.code txt) hw s c tl done2 fw2 n2 l2 w w2' ds2 sc →
      l.pc = l2.pc → (∀ r, l.reg r = l2.reg r) → (∀ r, l.cap r = l2.cap r) →
      l.ctl = l2.ctl → (∀ r, r ≠ 3 → l.lab r = l2.lab r) →
      n = n2 ∧ w' = w2' ∧ ds = ds2 := by
  intro done fw n l0 w w' ds sc h1
  induction h1 with
  | stop =>
      intro done2 fw2 n2 l2 w2' ds2 h2 _ _ _ _ _
      cases h2
      exact ⟨rfl, rfl, rfl⟩
  | step hinstr htrans hpass hnotclock hexec htail ih =>
      rename_i done fw n l l' w w' ds i r sc
      intro done2 fw2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      cases h2 with
      | step hinstr2 htrans2 hpass2 _ hexec2 htail2 =>
          rcases F.instrCases _ _ hinstr with ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ |
            ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ |
            ⟨hpc1, rfl⟩ <;>
          rcases F.instrCases _ _ hinstr2 with ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ |
            ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ |
            ⟨hpc2, rfl⟩ <;> try (exfalso; omega) <;> try (simp only [Instr.transient] at htrans)
          · cases hexec <;> cases hexec2
            have hpc' : ((l.set 0 512 l.ctlLab).next).pc =
                ((l2.set 0 512 l2.ctlLab).next).pc := by
              simp only [Ctl.next, Ctl.set]
              rw [hpc]
            have hreg' : ∀ r, ((l.set 0 512 l.ctlLab).next).reg r =
                ((l2.set 0 512 l2.ctlLab).next).reg r := fun r => by
              by_cases hr : r = 0
              · subst hr
                simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
              · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
                exact hreg r
            have hlab' : ∀ r, r ≠ 3 → ((l.set 0 512 l.ctlLab).next).lab r =
                ((l2.set 0 512 l2.ctlLab).next).lab r := fun r hr => by
              by_cases hr0 : r = 0
              · subst hr0
                simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
                simp only [Ctl.ctlLab, hctl]
              · simp only [Ctl.set, Ctl.next, upd, if_neg hr0]
                exact hlab r hr
            have htouch : hw.touch w (.const 0 512)
                (touchOf l ((l.set 0 512 l.ctlLab).next) (.const 0 512)) =
                hw.touch w (.const 0 512)
                (touchOf l2 ((l2.set 0 512 l2.ctlLab).next) (.const 0 512)) := by
              congr 1
              simp only [touchOf, Touch.mk.injEq, touchAddr, cellBases, takenPayload,
                hpc, hreg, hcap, hpc', hreg', show _ = _ from funext hreg', show l.reg = l2.reg from funext hreg,
                show l.cap = l2.cap from funext hcap]
            rw [← htouch] at htail2
            obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
            exact ⟨by rw [hn], hw2, by
              have hview : ctlView l (.const 0 512) = ctlView l2 (.const 0 512) := by
                simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap, show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
              rw [hview, hd]⟩
          · cases hexec <;> cases hexec2
            have hpc' : ((l.set 2 7 l.ctlLab).next).pc =
                ((l2.set 2 7 l2.ctlLab).next).pc := by
              simp only [Ctl.next, Ctl.set]
              rw [hpc]
            have hreg' : ∀ r, ((l.set 2 7 l.ctlLab).next).reg r =
                ((l2.set 2 7 l2.ctlLab).next).reg r := fun r => by
              by_cases hr : r = 2
              · subst hr
                simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
              · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
                exact hreg r
            have hlab' : ∀ r, r ≠ 3 → ((l.set 2 7 l.ctlLab).next).lab r =
                ((l2.set 2 7 l2.ctlLab).next).lab r := fun r hr => by
              by_cases hr2 : r = 2
              · subst hr2
                simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
                simp only [Ctl.ctlLab, hctl]
              · simp only [Ctl.set, Ctl.next, upd, if_neg hr2]
                exact hlab r hr
            have htouch : hw.touch w (.const 2 7)
                (touchOf l ((l.set 2 7 l.ctlLab).next) (.const 2 7)) =
                hw.touch w (.const 2 7)
                (touchOf l2 ((l2.set 2 7 l2.ctlLab).next) (.const 2 7)) := by
              congr 1
              simp only [touchOf, Touch.mk.injEq, touchAddr, cellBases, takenPayload,
                hpc, hreg, hcap, hpc', hreg', show _ = _ from funext hreg', show l.reg = l2.reg from funext hreg,
                show l.cap = l2.cap from funext hcap]
            rw [← htouch] at htail2
            obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
            exact ⟨by rw [hn], hw2, by
              have hview : ctlView l (.const 2 7) = ctlView l2 (.const 2 7) := by
                simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap, show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
              rw [hview, hd]⟩
          · cases hexec <;> cases hexec2
            have hpc' : ((l.set 4 0 l.ctlLab).next).pc =
                ((l2.set 4 0 l2.ctlLab).next).pc := by
              simp only [Ctl.next, Ctl.set]
              rw [hpc]
            have hreg' : ∀ r, ((l.set 4 0 l.ctlLab).next).reg r =
                ((l2.set 4 0 l2.ctlLab).next).reg r := fun r => by
              by_cases hr : r = 4
              · subst hr
                simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
              · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
                exact hreg r
            have hlab' : ∀ r, r ≠ 3 → ((l.set 4 0 l.ctlLab).next).lab r =
                ((l2.set 4 0 l2.ctlLab).next).lab r := fun r hr => by
              by_cases hr4 : r = 4
              · subst hr4
                simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
                simp only [Ctl.ctlLab, hctl]
              · simp only [Ctl.set, Ctl.next, upd, if_neg hr4]
                exact hlab r hr
            have htouch : hw.touch w (.const 4 0)
                (touchOf l ((l.set 4 0 l.ctlLab).next) (.const 4 0)) =
                hw.touch w (.const 4 0)
                (touchOf l2 ((l2.set 4 0 l2.ctlLab).next) (.const 4 0)) := by
              congr 1
              simp only [touchOf, Touch.mk.injEq, touchAddr, cellBases, takenPayload,
                hpc, hreg, hcap, hpc', hreg', show _ = _ from funext hreg', show l.reg = l2.reg from funext hreg,
                show l.cap = l2.cap from funext hcap]
            rw [← htouch] at htail2
            obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
            exact ⟨by rw [hn], hw2, by
              have hview : ctlView l (.const 4 0) = ctlView l2 (.const 4 0) := by
                simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap, show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
              rw [hview, hd]⟩
          · cases hexec <;> cases hexec2
            have hpc' : (l.next).pc = (l2.next).pc := by
              simp only [Ctl.next]
              rw [hpc]
            have haddr : l.addr 1 4 = l2.addr 1 4 := by
              simp only [Ctl.addr, hcap 1, hreg 4]
            have htouch : hw.touch w (.store 1 4 2 .sc 0 1 none)
                (touchOf l l.next (.store 1 4 2 .sc 0 1 none)) =
                hw.touch w (.store 1 4 2 .sc 0 1 none)
                (touchOf l2 l2.next (.store 1 4 2 .sc 0 1 none)) := by
              congr 1
              simp only [touchOf, Touch.mk.injEq, touchAddr, cellBases, takenPayload,
                hpc, hreg, hcap, hpc', hreg', show _ = _ from funext hreg', show l.reg = l2.reg from funext hreg,
                show l.cap = l2.cap from funext hcap, haddr]
            rw [← htouch] at htail2
            obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg hcap hctl hlab
            exact ⟨by rw [hn], hw2, by
              have hview : ctlView l (.store 1 4 2 .sc 0 1 none) =
                  ctlView l2 (.store 1 4 2 .sc 0 1 none) := by
                simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap, show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap, haddr]
              rw [hview, hd]⟩
          · cases hexec <;> cases hexec2
            have haddr : l.addr 1 4 = l2.addr 1 4 := by
              simp only [Ctl.addr, hcap 1, hreg 4]
            have hpc' : (((l.set 3 (s.word (l.addr 1 4))
                (joinLabel (joinLabel (cellLabel s (l.cap 1)) (l.lab 4))
                  (joinLabel (l.capLab 1) l.ctlLab))).next).pc =
                (((l2.set 3 (s.word (l2.addr 1 4))
                (joinLabel (joinLabel (cellLabel s (l2.cap 1)) (l2.lab 4))
                  (joinLabel (l2.capLab 1) l2.ctlLab))).next).pc) ) := by
              simp only [Ctl.next, Ctl.set]
              rw [hpc]
            have hreg' : ∀ r, (((l.set 3 (s.word (l.addr 1 4))
                (joinLabel (joinLabel (cellLabel s (l.cap 1)) (l.lab 4))
                  (joinLabel (l.capLab 1) l.ctlLab))).next).reg r =
                (((l2.set 3 (s.word (l2.addr 1 4))
                (joinLabel (joinLabel (cellLabel s (l2.cap 1)) (l2.lab 4))
                  (joinLabel (l2.capLab 1) l2.ctlLab))).next).reg r )) := fun r => by
              by_cases hr : r = 3
              · subst hr
                simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
                rw [haddr]
              · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
                exact hreg r
            have hlab' : ∀ r, r ≠ 3 → (((l.set 3 (s.word (l.addr 1 4))
                (joinLabel (joinLabel (cellLabel s (l.cap 1)) (l.lab 4))
                  (joinLabel (l.capLab 1) l.ctlLab))).next).lab r =
                (((l2.set 3 (s.word (l2.addr 1 4))
                (joinLabel (joinLabel (cellLabel s (l2.cap 1)) (l2.lab 4))
                  (joinLabel (l2.capLab 1) l2.ctlLab))).next).lab r )) := fun r hr => by
              simp only [Ctl.set, Ctl.next, upd, if_neg hr]
              exact hlab r hr
            have haddr : l.addr 1 4 = l2.addr 1 4 := by
              simp only [Ctl.addr, hcap 1, hreg 4]
            have htouch : hw.touch w (.load 3 1 4 .sc 0 1)
                (touchOf l ((l.set 3 (s.word (l.addr 1 4))
                  (joinLabel (joinLabel (cellLabel s (l.cap 1)) (l.lab 4))
                    (joinLabel (l.capLab 1) l.ctlLab))).next) (.load 3 1 4 .sc 0 1)) =
                hw.touch w (.load 3 1 4 .sc 0 1)
                (touchOf l2 ((l2.set 3 (s.word (l2.addr 1 4))
                  (joinLabel (joinLabel (cellLabel s (l2.cap 1)) (l2.lab 4))
                    (joinLabel (l2.capLab 1) l2.ctlLab))).next) (.load 3 1 4 .sc 0 1)) := by
              congr 1
              simp only [touchOf, Touch.mk.injEq, touchAddr, cellBases, takenPayload,
                hpc, hreg, hcap, hpc', hreg', show _ = _ from funext hreg', haddr, show l.reg = l2.reg from funext hreg,
                show l.cap = l2.cap from funext hcap, haddr]
            rw [← htouch] at htail2
            obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
            exact ⟨by rw [hn], hw2, by
              have hview : ctlView l (.load 3 1 4 .sc 0 1) =
                  ctlView l2 (.load 3 1 4 .sc 0 1) := by
                simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap, show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap, haddr]
              rw [hview, hd]⟩
          · cases hexec <;> cases hexec2
            have hpc' : (((l.set 3 (ArithOp.eval .add (l.reg 3) (l.reg 2))
                (joinLabel (joinLabel (l.lab 3) (l.lab 2)) l.ctlLab)).next).pc =
                (((l2.set 3 (ArithOp.eval .add (l2.reg 3) (l2.reg 2))
                (joinLabel (joinLabel (l2.lab 3) (l2.lab 2)) l2.ctlLab)).next).pc) ) := by
              simp only [Ctl.next, Ctl.set]
              rw [hpc]
            have hreg' : ∀ r, (((l.set 3 (ArithOp.eval .add (l.reg 3) (l.reg 2))
                (joinLabel (joinLabel (l.lab 3) (l.lab 2)) l.ctlLab)).next).reg r =
                (((l2.set 3 (ArithOp.eval .add (l2.reg 3) (l2.reg 2))
                (joinLabel (joinLabel (l2.lab 3) (l2.lab 2)) l2.ctlLab)).next).reg r)) :=
              fun r => by
              by_cases hr : r = 3
              · subst hr
                simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
                rw [hreg 3, hreg 2]
              · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
                exact hreg r
            have hlab' : ∀ r, r ≠ 3 → (((l.set 3 (ArithOp.eval .add (l.reg 3) (l.reg 2))
                (joinLabel (joinLabel (l.lab 3) (l.lab 2)) l.ctlLab)).next).lab r =
                (((l2.set 3 (ArithOp.eval .add (l2.reg 3) (l2.reg 2))
                (joinLabel (joinLabel (l2.lab 3) (l2.lab 2)) l2.ctlLab)).next).lab r)) :=
              fun r hr => by
              simp only [Ctl.set, Ctl.next, upd, if_neg hr]
              exact hlab r hr
            have htouch : hw.touch w (.arith .add 3 3 2)
                (touchOf l ((l.set 3 (ArithOp.eval .add (l.reg 3) (l.reg 2))
                  (joinLabel (joinLabel (l.lab 3) (l.lab 2)) l.ctlLab)).next)
                  (.arith .add 3 3 2)) =
                hw.touch w (.arith .add 3 3 2)
                (touchOf l2 ((l2.set 3 (ArithOp.eval .add (l2.reg 3) (l2.reg 2))
                  (joinLabel (joinLabel (l2.lab 3) (l2.lab 2)) l2.ctlLab)).next)
                  (.arith .add 3 3 2)) := by
              congr 1
              simp only [touchOf, Touch.mk.injEq, touchAddr, cellBases, takenPayload,
                hpc, hreg, hcap, hpc', hreg', show _ = _ from funext hreg', show l.reg = l2.reg from funext hreg,
                show l.cap = l2.cap from funext hcap]
            rw [← htouch] at htail2
            obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
            exact ⟨by rw [hn], hw2, by
              have hview : ctlView l (.arith .add 3 3 2) =
                  ctlView l2 (.arith .add 3 3 2) := by
                simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap, show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
              rw [hview, hd]⟩
          · cases hexec <;> cases hexec2
            have hpc' : (l.next).pc = (l2.next).pc := by
              simp only [Ctl.next]
              rw [hpc]
            have htouch : hw.touch w (.send 0 0 0 0 false none)
                (touchOf l l.next (.send 0 0 0 0 false none)) =
                hw.touch w (.send 0 0 0 0 false none)
                (touchOf l2 l2.next (.send 0 0 0 0 false none)) := by
              congr 1
              simp only [touchOf, Touch.mk.injEq, touchAddr, cellBases, takenPayload,
                hpc, hreg, hcap, hpc', hreg', show _ = _ from funext hreg', show l.reg = l2.reg from funext hreg,
                show l.cap = l2.cap from funext hcap]
            rw [← htouch] at htail2
            obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg hcap hctl hlab
            exact ⟨by rw [hn], hw2, by
              have hview : ctlView l (.send 0 0 0 0 false none) =
                  ctlView l2 (.send 0 0 0 0 false none) := by
                simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap, show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
              rw [hview, hd]⟩
          · cases hexec <;> cases hexec2
            obtain ⟨hn, hw2, hd⟩ := ih htail2 rfl hreg hcap hctl hlab
            exact ⟨by rw [hn], hw2, by
              have hview : ctlView l (.jump (base + 7)) =
                  ctlView l2 (.jump (base + 7)) := by
                simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap, show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
              rw [hview, hd]⟩
      | clock hinstr2 _ _ _ _ =>
          rw [← hpc] at hinstr2
          exact (hnotclock _ (Option.some.inj (hinstr.symm.trans hinstr2))).elim
      | squash hnotfits2 =>
          exact (hnotfits2 ⟨_, hinstr, htrans, hpass⟩).elim
  | clock hinstr _ _ _ _ =>
      intro done2 fw2 n2 l2 w2' ds2 _ _ _ _ _ _
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
        ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        simp only [reduceCtorEq] at hi
  | stale idx hinstr hcond hbypass htail ih =>
      rename_i done fw n l w w' ds r k off order ty width v lb f c' a' sc
      intro done2 fw2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      cases h2 with
      | stale idx2 hinstr2 hcond2 hbypass2 htail2 =>
          obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
            ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · cases hi
            rw [hbypass] at hbypass2
            cases hbypass2
            have hpc' : (((l.set 3 _ _).next).pc) = (((l2.set 3 _ _).next).pc) := by
              simp only [Ctl.next, Ctl.set]
              rw [hpc]
            have hreg' : ∀ r, (((l.set 3 _ _).next).reg r) =
                (((l2.set 3 _ _).next).reg r) := fun r => by
              by_cases hr : r = 3
              · subst hr
                simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
              · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
                exact hreg r
            have hlab' : ∀ r, r ≠ 3 → (((l.set 3 _ _).next).lab r) =
                (((l2.set 3 _ _).next).lab r) := fun r hr => by
              simp only [Ctl.set, Ctl.next, upd, if_neg hr]
              exact hlab r hr
            have haddr : l.addr 1 4 = l2.addr 1 4 := by
              simp only [Ctl.addr, hcap 1, hreg 4]
            have htouch : hw.touch w (.load 3 1 4 .sc 0 1)
                (touchOf l ((l.set 3 _ _).next) (.load 3 1 4 .sc 0 1)) =
                hw.touch w (.load 3 1 4 .sc 0 1)
                (touchOf l2 ((l2.set 3 _ _).next) (.load 3 1 4 .sc 0 1)) := by
              congr 1
              simp only [touchOf, Touch.mk.injEq, touchAddr, cellBases, takenPayload,
                hpc, hreg, hcap, hpc', hreg', show _ = _ from funext hreg', show l.reg = l2.reg from funext hreg,
                show l.cap = l2.cap from funext hcap, haddr]
            rw [← htouch] at htail2
            obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
            exact ⟨by rw [hn], hw2, by
              have hview : ctlView l (.load 3 1 4 .sc 0 1) =
                  ctlView l2 (.load 3 1 4 .sc 0 1) := by
                simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap, show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap, haddr]
              rw [hview, hd]⟩
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
      | squash hnotfits2 =>
          exact (hnotfits2 ⟨_, _, _, _, _, _, _, _, _, _, hinstr, hbypass, hcond⟩).elim
  | redirect pc' hcond htail ih =>
      intro done2 fw2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      cases h2 with
      | redirect _ _ htail2 =>
          exact ih htail2 rfl hreg hcap hctl hlab
      | squash hnotfits2 => exact (hnotfits2 hcond).elim
  | forward idx hinstr hfw hcond htail ih =>
      rename_i done fw n l w w' ds r k off order ty width v lb a' sc
      intro done2 fw2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      cases h2 with
      | forward idx2 hinstr2 hfw2 hcond2 htail2 =>
          obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
            ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · cases hi
            rw [hfw] at hfw2
            cases hfw2
            have hpc' : (((l.set 3 _ _).next).pc) = (((l2.set 3 _ _).next).pc) := by
              simp only [Ctl.next, Ctl.set]
              rw [hpc]
            have hreg' : ∀ r, (((l.set 3 _ _).next).reg r) =
                (((l2.set 3 _ _).next).reg r) := fun r => by
              by_cases hr : r = 3
              · subst hr
                simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
              · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
                exact hreg r
            have hlab' : ∀ r, r ≠ 3 → (((l.set 3 _ _).next).lab r) =
                (((l2.set 3 _ _).next).lab r) := fun r hr => by
              simp only [Ctl.set, Ctl.next, upd, if_neg hr]
              exact hlab r hr
            have haddr : l.addr 1 4 = l2.addr 1 4 := by
              simp only [Ctl.addr, hcap 1, hreg 4]
            have htouch : hw.touch w (.load 3 1 4 .sc 0 1)
                (touchOf l ((l.set 3 _ _).next) (.load 3 1 4 .sc 0 1)) =
                hw.touch w (.load 3 1 4 .sc 0 1)
                (touchOf l2 ((l2.set 3 _ _).next) (.load 3 1 4 .sc 0 1)) := by
              congr 1
              simp only [touchOf, Touch.mk.injEq, touchAddr, cellBases, takenPayload,
                hpc, hreg, hcap, hpc', hreg', show _ = _ from funext hreg', show l.reg = l2.reg from funext hreg,
                show l.cap = l2.cap from funext hcap, haddr]
            rw [← htouch] at htail2
            obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
            exact ⟨by rw [hn], hw2, by
              have hview : ctlView l (.load 3 1 4 .sc 0 1) =
                  ctlView l2 (.load 3 1 4 .sc 0 1) := by
                simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap, show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap, haddr]
              rw [hview, hd]⟩
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
      | squash hnotfits2 =>
          exact (hnotfits2 ⟨_, _, _, _, _, _, _, _, hinstr, hfw, hcond⟩).elim
  | pass hinstr hpass htail ih =>
      intro done2 fw2 n2 l2 w2' ds2 _ _ _ _ _
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
        ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        simp only [reduceCtorEq] at hi
  | alloc base1 hinstr htail ih =>
      rename_i done fw n l w w' ds k size label kind purpose layout exec sc
      intro done2 fw2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      cases h2 with
      | alloc base2 hinstr2 htail2 =>
          obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
            ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr
          · simp only [reduceCtorEq] at hi
          · cases hi
            have hcap' : ∀ r, ((l.withCap 1 ⟨base1, 0, true⟩).cap r) =
                ((l2.withCap 1 ⟨base1, 0, true⟩).cap r) := fun r => by
              by_cases hr : r = 1
              · subst hr
                simp only [Ctl.withCap, upd, ↓reduceIte]
              · simp only [Ctl.withCap, upd, if_neg hr]
                exact hcap r hr
            have htouch : hw.touch w (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)
                (touchOf l (l.withCap 1 ⟨base1, 0, true⟩)
                  (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)) =
                hw.touch w (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)
                (touchOf l2 (l2.withCap 1 ⟨base1, 0, true⟩)
                  (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)) := by
              congr 1
              simp only [touchOf, Touch.mk.injEq, touchAddr, cellBases, takenPayload,
                hpc, hreg, hcap, Ctl.withCap, show l.reg = l2.reg from funext hreg,
                show l.cap = l2.cap from funext hcap]
            rw [← htouch] at htail2
            obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc hreg hcap' hctl hlab
            exact ⟨by rw [hn], hw2, by
              have hview : ctlView l (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) =
                  ctlView l2 (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) := by
                simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap, show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
              rw [hview, hd]⟩
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
      | squash hnotfits2 =>
          exact (hnotfits2 (Or.inl ⟨_, _, _, _, _, _, _, hinstr⟩)).elim
  | allocS base1 hinstr htail ih =>
      intro done2 fw2 n2 l2 w2' ds2 _ _ _ _ _
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
        ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        simp only [reduceCtorEq] at hi
  | squash hnotfits =>
      intro done2 fw2 n2 l2 w2' ds2 h2 _ _ _ _ _
      cases h2 with
      | squash => exact ⟨rfl, rfl, rfl⟩
      | step hinstr2 htrans2 hpass2 _ _ _ =>
          exact (hnotfits ⟨_, hinstr2, htrans2, hpass2⟩).elim
      | clock hinstr2 htrans2 hpass2 _ _ =>
          exact (hnotfits ⟨_, hinstr2, htrans2, hpass2⟩).elim
      | stale idx2 hinstr2 hcond2 hbypass2 _ =>
          exact (hnotfits ⟨_, _, _, _, _, _, _, _, _, _, hinstr2, hbypass2, hcond2⟩).elim
      | redirect pc2 hcond2 _ => exact (hnotfits hcond2).elim
      | forward idx2 hinstr2 hfw2 hcond2 _ =>
          exact (hnotfits ⟨_, _, _, _, _, _, _, _, hinstr2, hfw2, hcond2⟩).elim
      | pass hinstr2 hpass2 _ => exact (hnotfits ⟨_, hinstr2, hpass2⟩).elim
      | alloc base2 hinstr2 _ =>
          exact (hnotfits (Or.inl ⟨_, _, _, _, _, _, _, hinstr2⟩)).elim
      | allocS base2 hinstr2 _ =>
          exact (hnotfits (Or.inr ⟨_, _, _, _, _, _, _, _, hinstr2⟩)).elim
      | current a2 hinstr2 hcond2 _ =>
          exact (hnotfits ⟨⟨_, _, _, _, _, _, hinstr2⟩, hcond2⟩).elim
  | current a hinstr hcond htail ih =>
      rename_i done fw n l w w' ds r k off order ty width lb sc
      intro done2 fw2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      cases h2 with
      | current a2 hinstr2 hcond2 htail2 =>
          obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
            ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · cases hi
            have hpc' : (((l.set 3 _ _).next).pc) = (((l2.set 3 _ _).next).pc) := by
              simp only [Ctl.next, Ctl.set]
              rw [hpc]
            have hreg' : ∀ r, (((l.set 3 _ _).next).reg r) =
                (((l2.set 3 _ _).next).reg r) := fun r => by
              by_cases hr : r = 3
              · subst hr
                simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
              · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
                exact hreg r
            have hlab' : ∀ r, r ≠ 3 → (((l.set 3 _ _).next).lab r) =
                (((l2.set 3 _ _).next).lab r) := fun r hr => by
              simp only [Ctl.set, Ctl.next, upd, if_neg hr]
              exact hlab r hr
            have haddr : l.addr 1 4 = l2.addr 1 4 := by
              simp only [Ctl.addr, hcap 1, hreg 4]
            have htouch : hw.touch w (.load 3 1 4 .sc 0 1)
                (touchOf l ((l.set 3 _ _).next) (.load 3 1 4 .sc 0 1)) =
                hw.touch w (.load 3 1 4 .sc 0 1)
                (touchOf l2 ((l2.set 3 _ _).next) (.load 3 1 4 .sc 0 1)) := by
              congr 1
              simp only [touchOf, Touch.mk.injEq, touchAddr, cellBases, takenPayload,
                hpc, hreg, hcap, hpc', hreg', show _ = _ from funext hreg', show l.reg = l2.reg from funext hreg,
                show l.cap = l2.cap from funext hcap, haddr]
            rw [← htouch] at htail2
            obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
            exact ⟨by rw [hn], hw2, by
              have hview : ctlView l (.load 3 1 4 .sc 0 1) =
                  ctlView l2 (.load 3 1 4 .sc 0 1) := by
                simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap, show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap, haddr]
              rw [hview, hd]⟩
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
          · simp only [reduceCtorEq] at hi
      | squash hnotfits2 =>
          exact (hnotfits2 ⟨⟨_, _, _, _, _, _, hinstr⟩, hcond⟩).elim

/-- Every step of `p_mem` shows in its pick at every level: `pickOf` never erases
    its event, since receipts carry label `0`, which flows everywhere. -/
theorem pickOf_ne_none_of_cstep_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) {e : Option CEv} {v : CSys}
    (hs : CStep (M.code txt) (M.decl txt) h u e v) (ℓ : Nat) :
    pickOf ℓ (e, v) ≠ none := by
  obtain ⟨-, hev, -⟩ := cstep_mem_class F hf hc hu hs
  rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨b, d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨b, g, d, cell, w, rfl, -, -⟩ | ⟨b, g, d, cell, w, rfl, -, -⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    intro hcontra <;>
    simp only [pickOf] at hcontra <;>
    (try split at hcontra) <;>
    cases hcontra

/-- Two choices of valid adversaries from one invariant state in `p_mem` that match
    at every level are literally the same choice. -/
theorem choice_eq_of_pickMatch_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) {u : CSys} (hu : MemInv base u) {a b : Choice}
    (ha : CStepOrWait (M.code txt) (M.decl txt) h u a.1 a.2)
    (hb : CStepOrWait (M.code txt) (M.decl txt) h u b.1 b.2)
    (hpm : PickMatch ℓ a b) : a = b := by
  obtain ⟨ea, va⟩ := a
  obtain ⟨eb, vb⟩ := b
  obtain ⟨hact1, -, hgl1, hpick1⟩ := hpm
  rcases ha with hstepa | ⟨hea, hva⟩
  · rcases hb with hstepb | ⟨heb, hvb⟩
    · cases hstepa with
      | act fa1 fo1 fs1 fe1 hinstr1 hexec1 =>
          cases hstepb with
          | act fa2 fo2 fs2 fe2 hinstr2 hexec2 =>
              simp only [actOf, Option.some.injEq, CEv.act.injEq] at hact1
              obtain ⟨rfl, hr, rfl, rfl, rfl, rfl, rfl⟩ := hact1
              have hc0 := mem_ctx_eq_zero hu fs1
              subst hc0
              obtain rfl : _ = _ := Option.some.inj (hinstr1.symm.trans hinstr2)
              obtain (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
                ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩) := F.instrCases _ _ hinstr1
              · cases hexec1 <;> cases hexec2 <;> rfl
              · cases hexec1 with
                | alloc k size label kind purpose layout exec base1 _ _ _ _ _ _ =>
                  cases hexec2 with
                  | alloc k2 size2 label2 kind2 purpose2 layout2 exec2 base2 _ _ _ _ _ _ =>
                    have hb : base1 = base2 := congrArg (fun r : Option Step => match r with
                      | some (.alloc _ b _ _ _ _ _ _ _) => b | _ => 0) hr
                    subst hb
                    rfl
                  | allocFail k2 size2 label2 kind2 purpose2 layout2 exec2 _ =>
                    simp only [Option.some.injEq, Step.alloc.injEq, Step.allocFail.injEq] at hr
                | allocFail k size label kind purpose layout exec _ =>
                  cases hexec2 with
                  | alloc k2 size2 label2 kind2 purpose2 layout2 exec2 base2 _ _ _ _ _ _ =>
                    simp only [Option.some.injEq, Step.alloc.injEq, Step.allocFail.injEq] at hr
                  | allocFail k2 size2 label2 kind2 purpose2 layout2 exec2 _ =>
                    rfl
              · cases hexec1 <;> cases hexec2 <;> rfl
              · cases hexec1 <;> cases hexec2 <;> rfl
              · cases hexec1 <;> cases hexec2 <;> rfl
              · cases hexec1 <;> cases hexec2 <;> rfl
              · cases hexec1 <;> cases hexec2 <;> rfl
              · cases hexec1 <;> cases hexec2 <;> rfl
              · cases hexec1 <;> cases hexec2 <;> rfl
          | env fa2 hout2 =>
              simp only [actOf] at hact1
              cases hact1
          | spec fa2 fo2 fs2 fe2 hpc2 hn2 htrans2 =>
              simp only [actOf] at hact1
              cases hact1
          | noise fa2 ht2 =>
              simp only [actOf] at hact1
              cases hact1
          | glitch fa2 cpu2 fo2 fs2 fe2 =>
              rw [hc] at cpu2
              cases cpu2
      | env fa1 hout1 =>
          cases hstepb with
          | act fa2 fo2 fs2 fe2 hinstr2 hexec2 =>
              simp only [actOf] at hact1
              cases hact1
          | env fa2 hout2 =>
              rcases outsideStep_mem_class F hf hu.1 hout1 with
                (⟨c1, m1, rfl, rfl, hla, -⟩ | rfl | ⟨l1, rfl⟩) <;>
              rcases outsideStep_mem_class F hf hu.1 hout2 with
                (⟨c2, m2, rfl, rfl, hlb, -⟩ | rfl | ⟨l2, rfl⟩)
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hla, hlb, Flows, Nat.zero_and, ↓reduceIte,
                  Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at hpe
                obtain ⟨-, rfl⟩ := hpe
                rfl
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hla, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
                  CEv.env.injEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hla, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
                  CEv.env.injEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hlb, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
                  CEv.env.injEq] at hpe
                cases hpe
              · rfl
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, Option.some.injEq, CEv.env.injEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hlb, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
                  CEv.env.injEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, Option.some.injEq, CEv.env.injEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, Option.some.injEq, CEv.env.injEq, Step.writeBack.injEq]
                  at hpe
                obtain rfl := hpe
                rfl
          | spec fa2 fo2 fs2 fe2 hpc2 hn2 htrans2 =>
              rcases outsideStep_mem_class F hf hu.1 hout1 with
                (⟨c1, m1, rfl, rfl, hla, -⟩ | rfl | ⟨l1, rfl⟩) <;>
              (have hpe := hpick1 rfl rfl
               simp only [pickOf] at hpe
               (try split at hpe) <;> cases hpe)
          | noise fa2 ht2 =>
              rcases outsideStep_mem_class F hf hu.1 hout1 with
                (⟨c1, m1, rfl, rfl, hla, -⟩ | rfl | ⟨l1, rfl⟩) <;>
              (have hpe := hpick1 rfl rfl
               simp only [pickOf] at hpe
               (try split at hpe) <;> cases hpe)
          | glitch fa2 cpu2 fo2 fs2 fe2 =>
              rw [hc] at cpu2
              cases cpu2
      | spec fa1 fo1 fs1 fe1 hpc1 hn1 htrans1 =>
          cases hstepb with
          | act fa2 fo2 fs2 fe2 hinstr2 hexec2 =>
              simp only [actOf] at hact1
              cases hact1
          | env fa2 hout2 =>
              rcases outsideStep_mem_class F hf hu.1 hout2 with
                (⟨c2, m2, rfl, rfl, hlb, -⟩ | rfl | ⟨l2, rfl⟩) <;>
              (have hpe := hpick1 rfl rfl
               simp only [pickOf] at hpe
               (try split at hpe) <;> cases hpe)
          | spec fa2 fo2 fs2 fe2 hpc2 hn2 htrans2 =>
              have hpe := hpick1 rfl rfl
              simp only [pickOf, Option.some.injEq, CEv.spec.injEq] at hpe
              obtain ⟨rfl, -, -, -, -, rfl, -⟩ := hpe
              rw [hpc1] at htrans1
              rw [hpc2] at htrans2
              rw [hpc1, hpc2]
              obtain ⟨hn, hw, hd⟩ := transient_det_mem F htrans1 htrans2 rfl
                (fun r => rfl) (fun r => rfl) rfl (fun r _ => rfl)
              subst hn
              subst hw
              subst hd
              rfl
          | noise fa2 ht2 =>
              have hpe := hpick1 rfl rfl
              simp only [pickOf, Option.some.injEq] at hpe
              cases hpe
          | glitch fa2 cpu2 fo2 fs2 fe2 =>
              rw [hc] at cpu2
              cases cpu2
      | noise fa1 ht1 =>
          cases hstepb with
          | act fa2 fo2 fs2 fe2 hinstr2 hexec2 =>
              simp only [actOf] at hact1
              cases hact1
          | env fa2 hout2 =>
              rcases outsideStep_mem_class F hf hu.1 hout2 with
                (⟨c2, m2, rfl, rfl, hlb, -⟩ | rfl | ⟨l2, rfl⟩) <;>
              (have hpe := hpick1 rfl rfl
               simp only [pickOf] at hpe
               (try split at hpe) <;> cases hpe)
          | spec fa2 fo2 fs2 fe2 hpc2 hn2 htrans2 =>
              have hpe := hpick1 rfl rfl
              simp only [pickOf, Option.some.injEq] at hpe
              cases hpe
          | noise fa2 ht2 =>
              have hpe := hpick1 rfl rfl
              simp only [pickOf, Option.some.injEq, CEv.noise.injEq] at hpe
              obtain ⟨rfl, rfl⟩ := hpe
              rfl
          | glitch fa2 cpu2 fo2 fs2 fe2 =>
              rw [hc] at cpu2
              cases cpu2
      | glitch fa1 cpu1 fo1 fs1 fe1 =>
          rw [hc] at cpu1
          cases cpu1
    · change eb = none at heb
      change vb = u at hvb
      have hacta : actOf ea = none := by
        rw [hact1, heb]
        rfl
      have hgl : glitchOf ea = none := by
        rw [hgl1, heb]
        rfl
      have hpe := hpick1 hacta hgl
      have hpa : pickOf ℓ (ea, va) = none := by
        rw [hpe, heb]
        rfl
      exact (pickOf_ne_none_of_cstep_mem F hf hc hu hstepa ℓ hpa).elim
  · change ea = none at hea
    change va = u at hva
    subst hea
    rcases hb with hstepb | ⟨heb, hvb⟩
    · have hpe := hpick1 rfl rfl
      exact (pickOf_ne_none_of_cstep_mem F hf hc hu hstepb ℓ hpe.symm).elim
    · change eb = none at heb
      change vb = u at hvb
      subst heb
      rw [hva, hvb]

/-- Two valid adversaries for `p_mem` that make the same choices at every level pick
    literally alike on a common reached history. -/
theorem coupling_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {ℓ : Nat} {A A' : Adversary}
    (hvalid : A.Valid (M.code txt) (M.decl txt) h (M.init txt))
    (hvalid' : A'.Valid (M.code txt) (M.decl txt) h (M.init txt))
    (hsame : A.SameLow (M.decl txt) (M.init txt) ℓ (M.lowObs txt h ℓ) A') :
    ∀ {hist : List Choice}, Reached (M.decl txt) (M.init txt) A hist →
      Reached (M.decl txt) (M.init txt) A' hist → A hist = A' hist := by
  intro hist hr hr'
  have hu : MemInv base (lastState (M.init txt) hist) :=
    reached_inv_mem F hf hc hvalid hr
  have hpm := hsame hist hist hr hr' rfl
  have hd : Drawable ((randomDraw (M.decl txt) (A hist).1).map fun r => r.2.2) 0 := by
    rw [randomDraw_mem_none F]
    intro ws hws
    cases hws
  have hd' : Drawable ((randomDraw (M.decl txt) (A' hist).1).map fun r => r.2.2) 0 := by
    rw [randomDraw_mem_none F]
    intro ws hws
    cases hws
  have hs1 := hvalid hist 0 hr hd
  have hs2 := hvalid' hist 0 hr' hd'
  rw [withDraw_mem F] at hs1 hs2
  exact choice_eq_of_pickMatch_mem F hf hc ℓ hu hs1 hs2 hpm

/-- Probabilistic noninterference over A for `p_mem`: nothing draws, and on a common
    reached history the two adversaries pick alike, so their expectations over the
    observation agree at every depth. -/
theorem k3m1_memFam_probNoninterferent {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code txt) (M.decl txt) h (M.init txt) ℓ (M.lowObs txt h ℓ) := by
  classical
  intro A A' hvalid hvalid' _ _ hsame k T
  have key : ∀ (n : Nat) (hist : List Choice),
      Reached (M.decl txt) (M.init txt) A hist → Reached (M.decl txt) (M.init txt) A' hist →
      expOfG (fun _ ch => (randomDraw (M.decl txt) ch.1).map fun r => r.2.2)
          (fun hist ch d => withDraw (M.decl txt) (lastState (M.init txt) hist) ch d) A
          (fun hh => if T (M.lowObs txt h ℓ hh) then 1 else 0) n hist =
        expOfG (fun _ ch => (randomDraw (M.decl txt) ch.1).map fun r => r.2.2)
          (fun hist ch d => withDraw (M.decl txt) (lastState (M.init txt) hist) ch d) A'
          (fun hh => if T (M.lowObs txt h ℓ hh) then 1 else 0) n hist := by
    intro n
    induction n with
    | zero =>
        intro hist _ _
        rfl
    | succ n ih =>
        intro hist hr hr'
        have hA : A hist = A' hist := coupling_mem F hf hc hvalid hvalid' hsame hr hr'
        have hrnd : (randomDraw (M.decl txt) (A hist).1).map (fun r => r.2.2) = none := by
          rw [randomDraw_mem_none F]
          rfl
        have hrnd' : (randomDraw (M.decl txt) (A' hist).1).map (fun r => r.2.2) = none := by
          rw [randomDraw_mem_none F]
          rfl
        have hstep_reach : Reached (M.decl txt) (M.init txt) A (hist ++ [A hist]) := by
          have h1 : (hist ++ [match (randomDraw (M.decl txt) (A hist).1).map
                (fun r => r.2.2) with
              | some _ => withDraw (M.decl txt) (lastState (M.init txt) hist) (A hist) 0
              | none => A hist]) = hist ++ [A hist] := by
            rw [hrnd]
          rw [← h1]
          exact ReachedG.step 0 (by
            show Drawable ((randomDraw (M.decl txt) (A hist).1).map fun r => r.2.2) 0
            rw [hrnd]
            intro ws hws
            cases hws) hr
        have hstep_reach' : Reached (M.decl txt) (M.init txt) A' (hist ++ [A' hist]) := by
          have h1 : (hist ++ [match (randomDraw (M.decl txt) (A' hist).1).map
                (fun r => r.2.2) with
              | some _ => withDraw (M.decl txt) (lastState (M.init txt) hist) (A' hist) 0
              | none => A' hist]) = hist ++ [A' hist] := by
            rw [hrnd']
          rw [← h1]
          exact ReachedG.step 0 (by
            show Drawable ((randomDraw (M.decl txt) (A' hist).1).map fun r => r.2.2) 0
            rw [hrnd']
            intro ws hws
            cases hws) hr'
        simp only [expOfG, hrnd, hrnd', hA]
        apply ih
        · rwa [hA] at hstep_reach
        · exact hstep_reach'
  exact key k [] ReachedG.nil ReachedG.nil

/-- Probabilistic noninterference over A at `p_mem`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_mem_probNoninterferent {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_mem h → h.faults = false → h.cpuFaults = false → ∀ ℓ,
    ProbNoninterferent (M.code p_mem) (M.decl p_mem) h (M.init p_mem) ℓ
      (M.lowObs p_mem h ℓ) :=
  fun h _ hf hc ℓ => k3m1_memFam_probNoninterferent (memFacts_p_mem hE) hf hc ℓ

end Gabbro.Core.Goal.M1.Inout
