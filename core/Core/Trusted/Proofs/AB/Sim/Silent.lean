module

public import Core.Trusted.Proofs.AB.Sim.Base

/-
  A step of a context of A that records nothing is a silent step of B with agreeing controls, given what B's
  `take` and `pick` need at the context's next event: the newest answer A finds is the newest receipt that
  happens before that event, and the handles A holds, in A's order, are B's list of held handles there.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- What B's `take` needs at the next event `n` of `c`, from the newest answers A finds. -/
def TakeFacts (evs : List Ev) (domB : Ctx → Nat) (dR : Option (Nat × Nat)) (c : Ctx) (τ n : Nat) (newest : Nat → Option Msg) : Prop :=
  ∀ q, (∀ m, newest q = some m → ∃ j, j < τ ∧ evs[j]? = some (.recv c (toMessage m)) ∧ m.qid = q ∧
      (∀ k, j < k → k < τ → evs[k]? ≠ some .crash) ∧
      Hb (Execution.ofList evs domB dR) j n ∧ ¬ (Execution.ofList evs domB dR).CrashBetween j n ∧
      ∀ j' msg', (Execution.ofList evs domB dR).event j' = some (.recv c msg') → msg'.qid = q →
        Hb (Execution.ofList evs domB dR) j' n → ¬ (Execution.ofList evs domB dR).CrashBetween j' n →
        j' = j ∨ Hb (Execution.ofList evs domB dR) j' j) ∧
    (newest q = none → ∀ j msg, (Execution.ofList evs domB dR).event j = some (.recv c msg) → msg.qid = q →
      Hb (Execution.ofList evs domB dR) j n → (Execution.ofList evs domB dR).CrashBetween j n)

theorem sim_silent {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {l' : Ctl}
    {evs : List Ev} {domB : Ctx → Nat} {τ n : Nat} {t : TCtl}
    (hx : Exec hw s c l d tl i none l') (hrel : CtlRel evs c τ l t)
    (htake : TakeFacts evs domB dR c τ n (newestReceived s c))
    (hpick : (Execution.ofList evs domB dR).heldList c n = (s.held c).map toHandle) :
    ∃ t', Silent (Execution.ofList evs domB dR) hw.hash c n t i t' ∧ CtlRel evs c τ l' t' := by
  cases hx with
  | const r v => exact ⟨_, Silent.const r v, (hrel.set r v 0).next⟩
  | arith o r a b =>
    refine ⟨_, Silent.arith o r a b, ?_⟩
    rw [← hrel.reg, ← hrel.lab]
    exact (hrel.set _ _ _).next
  | jump k => exact ⟨_, Silent.jump k, hrel.jump k⟩
  | branchTaken r k h => exact ⟨_, Silent.branchTaken r k (by rw [← hrel.reg]; exact h), hrel.jump k⟩
  | branchNext r k h => exact ⟨_, Silent.branchNext r k (by rw [← hrel.reg]; exact h), hrel.next⟩
  | take m q =>
    obtain ⟨hsome, hnone⟩ := htake (l.reg q)
    cases hn : newestReceived s c (l.reg q) with
    | none =>
      refine ⟨_, Silent.takeNone m q (fun j msg he hq hb => hnone hn j msg he (by rw [hrel.reg]; exact hq) hb), ?_⟩
      exact hrel.take m none none (Or.inl ⟨rfl, rfl⟩)
    | some m0 =>
      obtain ⟨j, hj, hev, hq, hnc, hb, hncb, hmax⟩ := hsome m0 hn
      refine ⟨_, Silent.take m q j (toMessage m0) hev (by rw [← hrel.reg]; exact hq) hb hncb
        (fun j' msg' he hq' hb' hnc' => hmax j' msg' he (by rw [hrel.reg]; exact hq') hb' hnc'), ?_⟩
      exact hrel.take m (some m0) (some (j, toMessage m0)) (Or.inr ⟨m0, j, rfl, rfl, hj, hev, hnc⟩)
  | pick k i =>
    refine ⟨_, Silent.pick k i, ?_⟩
    have hh : ((Execution.ofList evs domB dR).heldList c n)[t.reg i]?.getD noHandle =
        toHandle (((s.held c)[l.reg i]?).getD noCap) := by
      rw [hpick, ← hrel.reg, List.getElem?_map]
      cases (s.held c)[l.reg i]? <;> rfl
    rw [hh]
    exact hrel.withCap k _
  | hash r a b =>
    refine ⟨_, Silent.hash r a b, ?_⟩
    rw [← hrel.reg, ← hrel.lab]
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
    rw [hv.1, hv.2]
    exact (hrel.set _ _ _).next
  | msgPresent r m =>
    refine ⟨_, Silent.msgPresent r m, ?_⟩
    have hv : (t.msg m).isSome = (l.msg m).isSome := by
      rcases hrel.msg m with ⟨h1, h2⟩ | ⟨msg, j, h1, h2, _, _⟩
      · rw [h1, h2]
        rfl
      · rw [h1, h2]
        rfl
    rw [hv]
    exact (hrel.set _ _ _).next
  | flushTiming => exact ⟨_, Silent.flushTiming, hrel.next⟩

end Gabbro.Core.AB
