module

public import Core.Trusted.Proofs.AB.Sim.Base
public import Core.Trusted.Proofs.Shown

/-
  A step of a context of A that records nothing is a silent step of B with agreeing controls, given what B's
  `take` and `pick` need at the context's next event: the newest answer A finds is the newest receipt that
  happens before that event, a question is open on A exactly where it is open on B, and the handles A holds,
  in A's order, are B's list of held handles there.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- What B's `take` needs at the next event `n` of `c`, from the newest answers A finds. -/
def TakeFacts (evs : List Ev) (domB : Ctx → Nat) (dR : Option (Nat × Nat)) (ua : Nat → Nat) (c : Ctx) (τ n : Nat) (newest : Nat → Option Msg) : Prop :=
  ∀ q, (∀ m, newest q = some m → ∃ j, j < τ ∧ evs[j]? = some (.recv c (toMessage m)) ∧ m.qid = q ∧
      (∀ k, j < k → k < τ → evs[k]? ≠ some .crash) ∧
      Hb (Execution.ofList evs domB dR (ua0 := ua)) j n ∧ ¬ (Execution.ofList evs domB dR (ua0 := ua)).CrashBetween j n ∧
      ∀ j' msg', (Execution.ofList evs domB dR (ua0 := ua)).event j' = some (.recv c msg') → msg'.qid = q →
        Hb (Execution.ofList evs domB dR (ua0 := ua)) j' n → ¬ (Execution.ofList evs domB dR (ua0 := ua)).CrashBetween j' n →
        j' = j ∨ Hb (Execution.ofList evs domB dR (ua0 := ua)) j' j) ∧
    (newest q = none → ∀ j msg, (Execution.ofList evs domB dR (ua0 := ua)).event j = some (.recv c msg) → msg.qid = q →
      Hb (Execution.ofList evs domB dR (ua0 := ua)) j n → (Execution.ofList evs domB dR (ua0 := ua)).CrashBetween j n)

theorem sim_silent {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {l' : Ctl}
    {evs : List Ev} {domB : Ctx → Nat} {τ n : Nat} {t : TCtl}
    (hx : Exec hw s c l d tl i none l') (hrel : CtlRel evs c τ l t)
    (htake : TakeFacts evs domB dR ua c τ n (newestReceived s c))
    (hopen : ∀ q, (Execution.ofList evs domB dR (ua0 := ua)).OpenAsk n c q ↔ openAsk s c q)
    (hpick : (Execution.ofList evs domB dR (ua0 := ua)).heldList c n = (s.held c).map toHandle)
    (hshape : s.shapeLab = (Execution.ofList evs domB dR (ua0 := ua)).shapeAt n)
    (hat : AtTick (Execution.ofList evs domB dR (ua0 := ua)) c n) :
    ∃ t', Silent (Execution.ofList evs domB dR (ua0 := ua)) hw.hash c n t i t' ∧ CtlRel evs c τ l' t' := by
  have hctl : l.ctlLab = t.ctlLab := hrel.ctlLab
  cases hx with
  | const r v =>
    refine ⟨_, Silent.const r v, ?_⟩
    rw [← hctl]
    exact (hrel.set r v l.ctlLab).next
  | arith o r a b =>
    refine ⟨_, Silent.arith o r a b, ?_⟩
    rw [← hrel.reg, ← hrel.lab, ← hctl]
    exact (hrel.set _ _ _).next
  | jump k => exact ⟨_, Silent.jump k, hrel.jump k⟩
  | branchTaken r k h => exact ⟨_, Silent.branchTaken r k (by rw [← hrel.reg]; exact h), hrel.branched r k⟩
  | branchNext r k h =>
    refine ⟨_, Silent.branchNext r k (by rw [← hrel.reg]; exact h), ?_⟩
    rw [← hrel.pc]
    exact hrel.branched r (l.pc + 1)
  | take m q =>
    obtain ⟨hsome, hnone⟩ := htake (l.reg q)
    have hq : (Execution.ofList evs domB dR (ua0 := ua)).OpenAsk n c (t.reg q) ↔ openAsk s c (l.reg q) := by
      rw [← hrel.reg]
      exact hopen _
    by_cases ho : openAsk s c (l.reg q)
    · refine ⟨_, Silent.takeNone m q (.inl (hq.mpr ho)) hat, ?_⟩
      have h := hrel.take (n := s.received.length) m q none none (Or.inl ⟨rfl, rfl⟩)
      rw [← shown_open ho] at h
      exact h
    replace hq := fun h => ho (hq.mp h)
    have hs := shown_closed ho
    cases hn : newestReceived s c (l.reg q) with
    | none =>
      refine ⟨_, Silent.takeNone m q (.inr fun j msg he hq hb => hnone hn j msg he
        (by rw [hrel.reg]; exact hq) hb) hat, ?_⟩
      have h := hrel.take (n := s.received.length) m q none none (Or.inl ⟨rfl, rfl⟩)
      rw [← hs.trans hn] at h
      exact h
    | some m0 =>
      obtain ⟨j, hj, hev, hqid, hnc, hb, hncb, hmax⟩ := hsome m0 hn
      refine ⟨_, Silent.take m q j (toMessage m0) hev (by rw [← hrel.reg]; exact hqid) hb hncb
        (fun j' msg' he hq' hb' hnc' => hmax j' msg' he (by rw [hrel.reg]; exact hq') hb' hnc') hq hat, ?_⟩
      have h := hrel.take (n := s.received.length) m q (some m0) (some (j, toMessage m0))
        (Or.inr ⟨m0, j, rfl, rfl, hj, hev, hnc⟩)
      rw [← hs.trans hn] at h
      exact h
  | pick k i =>
    refine ⟨_, Silent.pick k i hat, ?_⟩
    have hh : ((Execution.ofList evs domB dR (ua0 := ua)).heldList c n)[t.reg i]?.getD noHandle =
        toHandle (((s.held c)[l.reg i]?).getD noCap) := by
      rw [hpick, ← hrel.reg, List.getElem?_map]
      cases (s.held c)[l.reg i]? <;> rfl
    rw [hh]
    refine ⟨by show l.pc + 1 = t.pc + 1; rw [hrel.pc], hrel.reg, hrel.lab, ?_, hrel.msgLab, hrel.ctl,
      fun r => ?_, hrel.msg, hrel.rel⟩
    · funext r
      show (if r = k then joinLabel (joinLabel (l.lab i) l.ctlLab) s.shapeLab else l.capLab r) =
        (if r = k then joinLabel (joinLabel (t.lab i) t.ctlLab)
          ((Execution.ofList evs domB dR (ua0 := ua)).shapeAt n) else t.capLab r)
      by_cases hr : r = k
      · rw [if_pos hr, if_pos hr, hrel.lab, hrel.ctlLab, hshape]
      · rw [if_neg hr, if_neg hr, hrel.capLab]
    · show toHandle (if r = k then ((s.held c)[l.reg i]?).getD noCap else l.cap r) =
        (if r = k then toHandle (((s.held c)[l.reg i]?).getD noCap) else t.cap r)
      split
      · rfl
      · exact hrel.cap r
  | hash r a b =>
    refine ⟨_, Silent.hash r a b, ?_⟩
    rw [← hrel.reg, ← hrel.lab, ← hctl]
    exact (hrel.set _ _ _).next
  | msgPayload r m =>
    refine ⟨_, Silent.msgPayload r m, ?_⟩
    have hv : (t.msg m).elim 0 (fun p => p.2.payload) = (l.msg m).elim 0 Msg.payload ∧
        (t.msg m).elim 0 (fun p => p.2.label) = (l.msg m).elim 0 Msg.label := by
      rcases hrel.msg m with ⟨h1, h2⟩ | ⟨msg, j, h1, h2, _, _⟩
      · rw [h1, h2]
        exact ⟨rfl, rfl⟩
      · rw [h1, h2]
        exact ⟨rfl, rfl⟩
    rw [hv.1, hv.2, ← hrel.msgLab, ← hctl]
    exact (hrel.set _ _ _).next
  | msgPresent r m =>
    refine ⟨_, Silent.msgPresent r m, ?_⟩
    have hv : (t.msg m).isSome = (l.msg m).isSome := by
      rcases hrel.msg m with ⟨h1, h2⟩ | ⟨msg, j, h1, h2, _, _⟩
      · rw [h1, h2]
        rfl
      · rw [h1, h2]
        rfl
    rw [hv, ← hrel.msgLab, ← hctl]
    exact (hrel.set _ _ _).next
  | flushTiming => exact ⟨_, Silent.flushTiming, hrel.next⟩

end Gabbro.Core.AB
