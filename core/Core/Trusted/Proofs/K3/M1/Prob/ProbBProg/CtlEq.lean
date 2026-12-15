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

theorem ctlLab_eq_zero {t : TCtl} (h : ∀ e ∈ t.ctl, e.1 = 0) : t.ctlLab = 0 := by
  have hstep : ∀ (acc : Nat) (m : List (Nat × Nat)), (∀ e ∈ m, e.1 = 0) →
      m.foldl (fun acc e => acc ||| e.1) acc = acc := by
    intro acc m hm
    induction m with
    | nil => rfl
    | cons e m ihm =>
      have he : e.1 = 0 := hm e List.mem_cons_self
      rw [List.foldl_cons, he]
      simp only [Nat.or_zero]
      exact ihm (fun e' he' => hm e' (List.mem_cons_of_mem _ he'))
  exact hstep 0 t.ctl h

/-- Two controls agree on `CtlEqCore`, on labels and message labels, and their
    branch-label lists share a common head list over zero-labelled tails: the
    relation a transient run preserves. -/
def CtlRelT (a b : TCtl) : Prop :=
  CtlEqCore a b ∧ a.lab = b.lab ∧ a.msgLab = b.msgLab ∧
    ∃ l la lb, a.ctl = l ++ la ∧ b.ctl = l ++ lb ∧ (∀ e ∈ la, e.1 = 0) ∧
      (∀ e ∈ lb, e.1 = 0)

theorem ctlLab_eq_of_ctlRelT {a b : TCtl} (h : CtlRelT a b) : a.ctlLab = b.ctlLab := by
  obtain ⟨-, -, -, l, la, lb, ha, hb, hla, hlb⟩ := h
  have hstep : ∀ (acc : Nat) (m : List (Nat × Nat)), (∀ e ∈ m, e.1 = 0) →
      m.foldl (fun acc e => acc ||| e.1) acc = acc := by
    intro acc m hm
    induction m with
    | nil => rfl
    | cons e m ihm =>
      have he : e.1 = 0 := hm e List.mem_cons_self
      rw [List.foldl_cons, he]
      simp only [Nat.or_zero]
      exact ihm (fun e' he' => hm e' (List.mem_cons_of_mem _ he'))
  show a.ctl.foldl (fun acc e => acc ||| e.1) 0 = b.ctl.foldl (fun acc e => acc ||| e.1) 0
  rw [ha, hb, List.foldl_append, List.foldl_append, hstep _ _ hla, hstep _ _ hlb]

theorem ctlRelT_symm {a b : TCtl} (h : CtlRelT a b) : CtlRelT b a := by
  obtain ⟨hcore, hlab, hmsgLab, l, la, lb, ha, hb, hla, hlb⟩ := h
  exact ⟨ctlEqCore_symm hcore, hlab.symm, hmsgLab.symm, l, lb, la, hb, ha, hlb, hla⟩

/-- The label a branch search reads over a common head list with zero-labelled tails
    does not depend on the tail. -/
theorem findLabel_append_eq {l la lb : List (Nat × Nat)}
    (hla : ∀ e ∈ la, e.1 = 0) (hlb : ∀ e ∈ lb, e.1 = 0) (p : Nat × Nat → Bool) :
    (((l ++ la).find? p).map Prod.fst).getD 0 =
      (((l ++ lb).find? p).map Prod.fst).getD 0 := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    cases h1 : la.find? p with
    | none =>
      cases h2 : lb.find? p with
      | none => rfl
      | some e' =>
        have he' : e'.1 = 0 := hlb e' (List.mem_of_find?_eq_some h2)
        simp only [h1, h2, Option.map_some, Option.getD_some, Option.map_none,
          Option.getD_none, he']
    | some e =>
      have he : e.1 = 0 := hla e (List.mem_of_find?_eq_some h1)
      cases h2 : lb.find? p with
      | none =>
        simp only [h1, h2, Option.map_some, Option.getD_some, Option.map_none,
          Option.getD_none, he]
      | some e' =>
        have he' : e'.1 = 0 := hlb e' (List.mem_of_find?_eq_some h2)
        simp only [h1, h2, Option.map_some, Option.getD_some, Option.map_none,
          Option.getD_none, he, he']
  | cons a l ih =>
    by_cases ha : p a = true
    · simp only [List.cons_append, List.find?_cons, ha, ↓reduceIte, Option.map_some,
        Option.getD_some]
    · have hpa : p a = false := by
        cases h : p a with
        | false => rfl
        | true => exact absurd h ha
      simp only [List.cons_append, List.find?_cons, hpa, ↓reduceIte]
      exact ih

/-- A silent step from a control is a silent step from any `CtlRelT`-related control,
    to a `CtlRelT`-related successor, except for a pick. -/
theorem silent_ctlRelT {x : Execution} {f : Nat → Nat → Nat} {c n : Nat} {t t0 : TCtl}
    {ins : Instr} {t' : TCtl} (heq : CtlRelT t0 t)
    (hnotpick : ∀ k i, ins ≠ .pick k i) (hs : Silent x f c n t ins t') :
    ∃ t'', Silent x f c n t0 ins t'' ∧ CtlRelT t'' t' := by
  have hctlLabEq : t0.ctlLab = t.ctlLab := ctlLab_eq_of_ctlRelT heq
  obtain ⟨hcore, hlabEq, hmsgLabEq, l, la, lb, hctlA, hctlB, hla0, hlb0⟩ := heq
  obtain ⟨hpc, hreg, hcap, hmsg, hcapLab, hrel, howned⟩ := hcore
  have hfindEq : ((t0.ctl.find? fun e => e.2 == t0.pc).map Prod.fst).getD 0 =
      ((t.ctl.find? fun e => e.2 == t.pc).map Prod.fst).getD 0 := by
    rw [hctlA, hctlB]
    have hpred : (fun e : Nat × Nat => e.2 == t0.pc) = (fun e => e.2 == t.pc) := by
      funext e
      simp only [hpc]
    rw [hpred]
    exact findLabel_append_eq hla0 hlb0 _
  cases hs with
  | const r v =>
    refine ⟨(t0.put r v t0.ctlLab).next, Silent.const r v, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [TCtl.put, TCtl.next, hpc]
    · simp only [TCtl.put, TCtl.next, hreg, hmsg]
    · simp only [TCtl.put, TCtl.next, hcap]
    · simp only [TCtl.put, TCtl.next, hmsg]
    · simp only [TCtl.put, TCtl.next, hcapLab]
    · simp only [TCtl.put, TCtl.next, hrel]
    · simp only [TCtl.put, TCtl.next, howned]
    · funext q
      by_cases hq : q = r <;> simp only [TCtl.put, TCtl.next, hq, hlabEq, hctlLabEq,
        ↓reduceIte]
    · funext q
      simp only [TCtl.put, TCtl.next, hmsgLabEq]
    · exact ⟨l, la, lb, hctlA, hctlB, hla0, hlb0⟩
  | arith o r a b =>
    refine ⟨(t0.put r (o.eval (t0.reg a) (t0.reg b))
      (joinLabel (joinLabel (t0.lab a) (t0.lab b)) t0.ctlLab)).next, Silent.arith o r a b, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [TCtl.put, TCtl.next, hpc]
    · simp only [TCtl.put, TCtl.next, hreg, hmsg]
    · simp only [TCtl.put, TCtl.next, hcap]
    · simp only [TCtl.put, TCtl.next, hmsg]
    · simp only [TCtl.put, TCtl.next, hcapLab]
    · simp only [TCtl.put, TCtl.next, hrel]
    · simp only [TCtl.put, TCtl.next, howned]
    · funext q
      by_cases hq : q = r <;> simp only [TCtl.put, TCtl.next, hq, hlabEq, hctlLabEq,
        joinLabel, ↓reduceIte]
    · funext q
      simp only [TCtl.put, TCtl.next, hmsgLabEq]
    · exact ⟨l, la, lb, hctlA, hctlB, hla0, hlb0⟩
  | jump k =>
    refine ⟨{ t0 with pc := k }, Silent.jump k, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rfl
    · simp only [hreg]
    · simp only [hcap]
    · simp only [hmsg]
    · simp only [hcapLab]
    · simp only [hrel]
    · simp only [howned]
    · exact hlabEq
    · exact hmsgLabEq
    · exact ⟨l, la, lb, hctlA, hctlB, hla0, hlb0⟩
  | branchTaken r k hr =>
    have hentry : (t0.lab r ||| ((t0.ctl.find? fun e => e.2 == t0.pc).map Prod.fst).getD 0,
        t0.pc) =
        (t.lab r ||| ((t.ctl.find? fun e => e.2 == t.pc).map Prod.fst).getD 0, t.pc) := by
      simp only [Prod.mk.injEq]
      exact ⟨by rw [congrFun hlabEq r, hfindEq], hpc⟩
    refine ⟨t0.branched r k, Silent.branchTaken r k (by rw [hreg]; exact hr), ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [TCtl.branched, hpc]
    · simp only [TCtl.branched, hreg]
    · simp only [TCtl.branched, hcap]
    · simp only [TCtl.branched, hmsg]
    · simp only [TCtl.branched, hcapLab]
    · simp only [TCtl.branched, hrel]
    · simp only [TCtl.branched, howned]
    · simp only [TCtl.branched, hlabEq]
    · simp only [TCtl.branched, hmsgLabEq]
    · refine ⟨(t0.lab r ||| ((t0.ctl.find? fun e => e.2 == t0.pc).map Prod.fst).getD 0,
        t0.pc) :: l.filter (fun e => e.2 != t.pc),
        la.filter (fun e => e.2 != t.pc), lb.filter (fun e => e.2 != t.pc), ?_, ?_,
        fun e he => hla0 e (List.mem_filter.mp he).1,
        fun e he => hlb0 e (List.mem_filter.mp he).1⟩
      · have hpred : (fun e : Nat × Nat => e.2 != t0.pc) = (fun e => e.2 != t.pc) := by
          funext e
          simp only [hpc]
        show (t0.branched r k).ctl = _
        simp only [TCtl.branched, hctlA, List.filter_append, hpred, List.cons_append]
      · show (t.branched r k).ctl = _
        have hctl1 : (t.branched r k).ctl =
            (t.lab r ||| ((t.ctl.find? fun e => e.2 == t.pc).map Prod.fst).getD 0, t.pc) ::
              t.ctl.filter (fun e => e.2 != t.pc) := rfl
        rw [hctl1, ← hentry, hctlB, List.filter_append, List.cons_append]
  | branchNext r k hr =>
    have hentry : (t0.lab r ||| ((t0.ctl.find? fun e => e.2 == t0.pc).map Prod.fst).getD 0,
        t0.pc) =
        (t.lab r ||| ((t.ctl.find? fun e => e.2 == t.pc).map Prod.fst).getD 0, t.pc) := by
      simp only [Prod.mk.injEq]
      exact ⟨by rw [congrFun hlabEq r, hfindEq], hpc⟩
    refine ⟨t0.branched r (t0.pc + 1),
      Silent.branchNext r k (by rw [hreg]; exact hr), ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [TCtl.branched, hpc]
    · simp only [TCtl.branched, hreg]
    · simp only [TCtl.branched, hcap]
    · simp only [TCtl.branched, hmsg]
    · simp only [TCtl.branched, hcapLab]
    · simp only [TCtl.branched, hrel]
    · simp only [TCtl.branched, howned]
    · simp only [TCtl.branched, hlabEq]
    · simp only [TCtl.branched, hmsgLabEq]
    · refine ⟨(t0.lab r ||| ((t0.ctl.find? fun e => e.2 == t0.pc).map Prod.fst).getD 0,
        t0.pc) :: l.filter (fun e => e.2 != t.pc),
        la.filter (fun e => e.2 != t.pc), lb.filter (fun e => e.2 != t.pc), ?_, ?_,
        fun e he => hla0 e (List.mem_filter.mp he).1,
        fun e he => hlb0 e (List.mem_filter.mp he).1⟩
      · have hpred : (fun e : Nat × Nat => e.2 != t0.pc) = (fun e => e.2 != t.pc) := by
          funext e
          simp only [hpc]
        show (t0.branched r (t0.pc + 1)).ctl = _
        simp only [TCtl.branched, hctlA, List.filter_append, hpred, List.cons_append]
      · show (t.branched r (t.pc + 1)).ctl = _
        have hctl1 : (t.branched r (t.pc + 1)).ctl =
            (t.lab r ||| ((t.ctl.find? fun e => e.2 == t.pc).map Prod.fst).getD 0, t.pc) ::
              t.ctl.filter (fun e => e.2 != t.pc) := rfl
        rw [hctl1, ← hentry, hctlB, List.filter_append, List.cons_append]
  | take m q j msg hEv hqid hHb hCrash hMax =>
    refine ⟨{ t0 with
        msg := fun r => if r = m then some (j, msg) else t0.msg r,
        msgLab := fun r => if r = m then joinLabel (t0.lab q) t0.ctlLab else t0.msgLab r,
        pc := t0.pc + 1 },
      Silent.take m q j msg hEv (by rw [hreg]; exact hqid) hHb hCrash
        (fun j' msg' h1 h2 h3 h4 => hMax j' msg' h1 (by rw [hreg] at h2; exact h2) h3 h4), ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [hpc]
    · simp only [hreg]
    · simp only [hcap]
    · funext q'
      by_cases hq : q' = m <;> simp only [hq, hmsg, ↓reduceIte]
    · simp only [hcapLab]
    · simp only [hrel]
    · simp only [howned]
    · exact hlabEq
    · funext q'
      by_cases hq : q' = m <;> simp only [hq, hlabEq, hctlLabEq, hmsgLabEq, joinLabel,
        ↓reduceIte]
    · exact ⟨l, la, lb, hctlA, hctlB, hla0, hlb0⟩
  | takeNone m q hMaxNone =>
    refine ⟨{ t0 with
        msg := fun r => if r = m then none else t0.msg r,
        msgLab := fun r => if r = m then joinLabel (t0.lab q) t0.ctlLab else t0.msgLab r,
        pc := t0.pc + 1 },
      Silent.takeNone m q
        (fun j msg h1 h2 h3 => hMaxNone j msg h1 (by rw [hreg] at h2; exact h2) h3), ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [hpc]
    · simp only [hreg]
    · simp only [hcap]
    · funext q'
      by_cases hq : q' = m <;> simp only [hq, hmsg, ↓reduceIte]
    · simp only [hcapLab]
    · simp only [hrel]
    · simp only [howned]
    · exact hlabEq
    · funext q'
      by_cases hq : q' = m <;> simp only [hq, hlabEq, hctlLabEq, hmsgLabEq, joinLabel,
        ↓reduceIte]
    · exact ⟨l, la, lb, hctlA, hctlB, hla0, hlb0⟩
  | hash r a b =>
    refine ⟨(t0.put r (f (t0.reg a) (t0.reg b))
      (joinLabel (joinLabel (t0.lab a) (t0.lab b)) t0.ctlLab)).next, Silent.hash r a b, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [TCtl.put, TCtl.next, hpc]
    · simp only [TCtl.put, TCtl.next, hreg, hmsg]
    · simp only [TCtl.put, TCtl.next, hcap]
    · simp only [TCtl.put, TCtl.next, hmsg]
    · simp only [TCtl.put, TCtl.next, hcapLab]
    · simp only [TCtl.put, TCtl.next, hrel]
    · simp only [TCtl.put, TCtl.next, howned]
    · funext q
      by_cases hq : q = r <;> simp only [TCtl.put, TCtl.next, hq, hlabEq, hctlLabEq,
        joinLabel, ↓reduceIte]
    · funext q
      simp only [TCtl.put, TCtl.next, hmsgLabEq]
    · exact ⟨l, la, lb, hctlA, hctlB, hla0, hlb0⟩
  | msgPresent r m =>
    refine ⟨(t0.put r (if (t0.msg m).isSome then 1 else 0)
      (joinLabel (t0.msgLab m) t0.ctlLab)).next, Silent.msgPresent r m, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [TCtl.put, TCtl.next, hpc]
    · simp only [TCtl.put, TCtl.next, hreg, hmsg]
    · simp only [TCtl.put, TCtl.next, hcap]
    · simp only [TCtl.put, TCtl.next, hmsg]
    · simp only [TCtl.put, TCtl.next, hcapLab]
    · simp only [TCtl.put, TCtl.next, hrel]
    · simp only [TCtl.put, TCtl.next, howned]
    · funext q
      by_cases hq : q = r <;> simp only [TCtl.put, TCtl.next, hq, hlabEq, hctlLabEq,
        hmsgLabEq, joinLabel, ↓reduceIte]
    · funext q
      simp only [TCtl.put, TCtl.next, hmsgLabEq]
    · exact ⟨l, la, lb, hctlA, hctlB, hla0, hlb0⟩
  | msgPayload r m =>
    refine ⟨(t0.put r ((t0.msg m).elim 0 fun p => p.2.payload)
      (joinLabel (joinLabel ((t0.msg m).elim 0 fun p => p.2.label) (t0.msgLab m))
        t0.ctlLab)).next,
      Silent.msgPayload r m, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [TCtl.put, TCtl.next, hpc]
    · simp only [TCtl.put, TCtl.next, hreg, hmsg]
    · simp only [TCtl.put, TCtl.next, hcap]
    · simp only [TCtl.put, TCtl.next, hmsg]
    · simp only [TCtl.put, TCtl.next, hcapLab]
    · simp only [TCtl.put, TCtl.next, hrel]
    · simp only [TCtl.put, TCtl.next, howned]
    · funext q
      by_cases hq : q = r <;> simp only [TCtl.put, TCtl.next, hq, hlabEq, hctlLabEq,
        hmsgLabEq, hmsg, joinLabel, ↓reduceIte]
    · funext q
      simp only [TCtl.put, TCtl.next, hmsgLabEq]
    · exact ⟨l, la, lb, hctlA, hctlB, hla0, hlb0⟩
  | pick k i =>
    exact (hnotpick k i rfl).elim
  | flushTiming =>
    refine ⟨t0.next, Silent.flushTiming, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [TCtl.next, hpc]
    · simp only [TCtl.next, hreg]
    · simp only [TCtl.next, hcap]
    · simp only [TCtl.next, hmsg]
    · simp only [TCtl.next, hcapLab]
    · simp only [TCtl.next, hrel]
    · simp only [TCtl.next, howned]
    · exact hlabEq
    · exact hmsgLabEq
    · exact ⟨l, la, lb, hctlA, hctlB, hla0, hlb0⟩

theorem ctlRelT_atJoin {a t : TCtl} {j : Nat → Option Nat} (h : CtlRelT a t) :
    CtlRelT a (t.atJoin j) := by
  obtain ⟨hcore, hlabEq, hmsgLabEq, l, la, lb, hctlA, hctlB, hla0, hlb0⟩ := h
  refine ⟨ctlEqCore_atJoin hcore, hlabEq, hmsgLabEq,
    l.filter (fun e => j e.2 != some t.pc), la, lb.filter (fun e => j e.2 != some t.pc),
    hctlA, ?_, hla0, fun e he => hlb0 e (List.mem_filter.mp he).1⟩
  simp only [TCtl.atJoin, hctlB, List.filter_append]

theorem ctlRelT_init {code : Code} : CtlRelT (TCtl.init code 0) (TCtl.init code 0) :=
  ⟨ctlEqCore_refl _, rfl, rfl, [], [], [], rfl, rfl,
    fun e he => (List.not_mem_nil e he).elim, fun e he => (List.not_mem_nil e he).elim⟩

end Gabbro.Core.Goal.M1.ProbB
