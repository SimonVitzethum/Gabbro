module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.RunsBTerm
public import Core.Trusted.Axiomatic.Sites

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Controls that agree except for the branch-label state (assignment K3-W8, continuation
  r5): `Thread` steps from the join-filtered control, `Visits` from the control itself,
  so a thread is followed by visits from any control agreeing on the program counter,
  registers, handles, messages, handle labels, releases and the owed instruction.
  The view and touch an instruction shows depend only on those fields, and a silent
  step from one such control is a silent step from the other, except for a pick, whose
  handle label reads the branch-label state.
-/

/-- Two controls agree on every field but the labels-as-values, the message labels and
    the branch-label list. -/
def CtlEqCore (a b : TCtl) : Prop :=
  a.pc = b.pc ∧ a.reg = b.reg ∧ a.cap = b.cap ∧ a.msg = b.msg ∧
    a.capLab = b.capLab ∧ a.rel = b.rel ∧ a.owed = b.owed

theorem ctlEqCore_refl (a : TCtl) : CtlEqCore a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ctlEqCore_symm {a b : TCtl} (h : CtlEqCore a b) : CtlEqCore b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm,
    h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.symm⟩

theorem ctlEqCore_atJoin {a t : TCtl} {j : Nat → Option Nat} (h : CtlEqCore a t) :
    CtlEqCore a (t.atJoin j) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem view_eq_of_ctlEqCore {a b : TCtl} (h : CtlEqCore a b) (ins : Instr) :
    a.view ins = b.view ins := by
  obtain ⟨hpc, hreg, hcap, -, -, -, -⟩ := h
  cases ins <;> simp only [TCtl.view, TCtl.touchAddr, TCtl.cellBases, TCtl.addr, hpc, hreg,
    hcap]

theorem touchOf_eq_of_ctlEqCore {a b a' b' : TCtl} (h : CtlEqCore a a')
    (h' : CtlEqCore b b') (ins : Instr) : a.touchOf b ins = a'.touchOf b' ins := by
  obtain ⟨hpc, hreg, hcap, hmsg, -, -, -⟩ := h
  obtain ⟨hpc', hreg', -, hmsg', -, -, -⟩ := h'
  cases ins <;> simp only [TCtl.touchOf, TCtl.touchAddr, TCtl.cellBases, TCtl.addr,
    TCtl.takenPayload, hpc, hreg, hcap, hpc', hreg', hmsg, hmsg']

theorem fitsB_ctlEqCore {x : Execution} {code : Code} {hw : Hw} {c i : Nat}
    {fw : List (Nat × Nat)} {ch : TChoice} {a b : TCtl} (h : CtlEqCore a b) :
    ch.FitsB x code hw c i fw a ↔ ch.FitsB x code hw c i fw b := by
  obtain ⟨hpc, hreg, hcap, -, -, -, -⟩ := h
  have haddr : ∀ k off : Reg, a.addr k off = b.addr k off := by
    intro k off
    simp only [TCtl.addr, hcap, hreg]
  cases ch <;> simp only [TChoice.FitsB, hpc, haddr]

/-- A silent step from a control is a silent step from any control agreeing on the
    fields of `CtlEqCore`, except for the pick, whose successor handle label reads the
    branch-label state. -/
theorem silent_ctlEqCore {x : Execution} {f : Nat → Nat → Nat} {c n : Nat} {t t0 : TCtl}
    {ins : Instr} {t' : TCtl} (heq : CtlEqCore t0 t)
    (hnotpick : ∀ k i, ins ≠ .pick k i) (hs : Silent x f c n t ins t') :
    ∃ t'', Silent x f c n t0 ins t'' ∧ CtlEqCore t'' t' := by
  obtain ⟨hpc, hreg, hcap, hmsg, hcapLab, hrel, howned⟩ := heq
  cases hs with
  | const r v =>
    refine ⟨(t0.put r v t0.ctlLab).next, Silent.const r v, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [TCtl.put, TCtl.next, hpc, hreg, hcap, hmsg, hcapLab, hrel, howned]
  | arith o r a b =>
    refine ⟨(t0.put r (o.eval (t0.reg a) (t0.reg b))
      (joinLabel (joinLabel (t0.lab a) (t0.lab b)) t0.ctlLab)).next, Silent.arith o r a b, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [TCtl.put, TCtl.next, hpc, hreg, hcap, hmsg, hcapLab, hrel, howned]
  | jump k =>
    refine ⟨{ t0 with pc := k }, Silent.jump k, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hpc, hreg, hcap, hmsg, hcapLab, hrel, howned]
  | branchTaken r k hr =>
    refine ⟨t0.branched r k, Silent.branchTaken r k (by rw [hreg]; exact hr), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [TCtl.branched, hpc, hreg, hcap, hmsg, hcapLab, hrel, howned]
  | branchNext r k hr =>
    refine ⟨t0.branched r (t0.pc + 1),
      Silent.branchNext r k (by rw [hreg]; exact hr), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [TCtl.branched, hpc, hreg, hcap, hmsg, hcapLab, hrel, howned]
  | take m q j msg hEv hqid hHb hCrash hMax =>
    refine ⟨{ t0 with
        msg := fun r => if r = m then some (j, msg) else t0.msg r,
        msgLab := fun r => if r = m then joinLabel (t0.lab q) t0.ctlLab else t0.msgLab r,
        pc := t0.pc + 1 },
      Silent.take m q j msg hEv (by rw [hreg]; exact hqid) hHb hCrash
        (fun j' msg' h1 h2 h3 h4 => hMax j' msg' h1 (by rw [hreg] at h2; exact h2) h3 h4), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hpc, hreg, hcap, hmsg, hcapLab, hrel, howned]
  | takeNone m q hMaxNone =>
    refine ⟨{ t0 with
        msg := fun r => if r = m then none else t0.msg r,
        msgLab := fun r => if r = m then joinLabel (t0.lab q) t0.ctlLab else t0.msgLab r,
        pc := t0.pc + 1 },
      Silent.takeNone m q
        (fun j msg h1 h2 h3 => hMaxNone j msg h1 (by rw [hreg] at h2; exact h2) h3), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hpc, hreg, hcap, hmsg, hcapLab, hrel, howned]
  | hash r a b =>
    refine ⟨(t0.put r (f (t0.reg a) (t0.reg b))
      (joinLabel (joinLabel (t0.lab a) (t0.lab b)) t0.ctlLab)).next, Silent.hash r a b, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [TCtl.put, TCtl.next, hpc, hreg, hcap, hmsg, hcapLab, hrel, howned]
  | msgPresent r m =>
    refine ⟨(t0.put r (if (t0.msg m).isSome then 1 else 0)
      (joinLabel (t0.msgLab m) t0.ctlLab)).next, Silent.msgPresent r m, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [TCtl.put, TCtl.next, hpc, hreg, hcap, hmsg, hcapLab, hrel, howned]
  | msgPayload r m =>
    refine ⟨(t0.put r ((t0.msg m).elim 0 fun p => p.2.payload)
      (joinLabel (joinLabel ((t0.msg m).elim 0 fun p => p.2.label) (t0.msgLab m))
        t0.ctlLab)).next,
      Silent.msgPayload r m, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [TCtl.put, TCtl.next, hpc, hreg, hcap, hmsg, hcapLab, hrel, howned]
  | pick k i =>
    exact (hnotpick k i rfl).elim
  | flushTiming =>
    refine ⟨t0.next, Silent.flushTiming, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [TCtl.next, hpc, hreg, hcap, hmsg, hcapLab, hrel, howned]

end Gabbro.Core.Goal.M1.ProbB
