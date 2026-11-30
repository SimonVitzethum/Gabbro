/-
  File:      Core/Ast/Aggregate/Protocol/Duality.lean
  Subject:   Duality of connected endpoints under one send/receive pair, and the absence of
             type mismatches on a receive (`dokumente/PLAN-COMPILER-READY.md` B34).
-/
module

public import Core.Ast.Aggregate.Protocol.Step

@[expose] public section

namespace Gabbro.Core.Ast.Protocol

/-- From a dual pair with an empty queue, any single emission leaves one message in flight; the
    peer can consume it so that both endpoints are again at dual protocols with an empty queue. -/
def ChanStepPreservesDualityAussage : Prop :=
  ∀ (c c' : ChanConfig),
    c.right = c.left.dual → c.queue = [] → ChanStep c c' → c'.queue.length = 1 →
      ∃ c'' : ChanConfig, ChanStep c' c'' ∧ c''.queue = [] ∧ c''.right = c''.left.dual

theorem chanStep_preservesDuality : ChanStepPreservesDualityAussage := by
  rintro ⟨p, pR, q⟩ c' hdual hq hstep hlen
  change pR = p.dual at hdual
  change q = [] at hq
  subst pR
  subst q
  cases p with
  | send t k =>
      simp only [Protocol.dual] at hstep
      cases hstep with
      | sendL t' k' pR' q' v =>
          exact ⟨⟨k, k.dual, []⟩, ChanStep.recvR t k.dual k [] v, rfl, rfl⟩
  | recv t k =>
      simp only [Protocol.dual] at hstep
      cases hstep with
      | sendR t' k' pL' q' v =>
          exact ⟨⟨k, k.dual, []⟩, ChanStep.recvL t k k.dual [] v, rfl, rfl⟩
  | choose arms =>
      simp only [Protocol.dual] at hstep
      cases hstep with
      | chooseL arms' idx l k pR' q' hget =>
          have hget' : (arms.map (fun e => (e.1, e.2.dual)))[idx]? = some (l, k.dual) := by
            rw [List.getElem?_map, hget]
            rfl
          exact ⟨⟨k, k.dual, []⟩,
            ChanStep.offerR (arms.map (fun e => (e.1, e.2.dual))) idx l k.dual k [] hget', rfl, rfl⟩
  | offer arms =>
      simp only [Protocol.dual] at hstep
      cases hstep with
      | chooseR arms' idx l k' pL' q' hget =>
          rw [List.getElem?_map] at hget
          obtain ⟨e, he, heq⟩ := Option.map_eq_some_iff.mp hget
          cases e with
          | mk l0 p0 =>
              have hl0 : l0 = l := congrArg Prod.fst heq
              have hp0 : p0.dual = k' := congrArg Prod.snd heq
              subst l0
              refine ⟨⟨p0, p0.dual, []⟩, ?_, rfl, rfl⟩
              rw [hp0]
              exact ChanStep.offerL arms idx l p0 k' [] he
  | mu n body =>
      simp only [Protocol.dual] at hstep
      cases hstep with
      | tauL n' body' pR' q' =>
          simp at hlen
      | tauR n' body' pL' q' =>
          simp at hlen
  | var n =>
      simp only [Protocol.dual] at hstep
      cases hstep
  | done =>
      simp only [Protocol.dual] at hstep
      cases hstep

/-- A receive step can only take a data message whose type is the one the endpoint expects. -/
def ChanStepNoTypeMismatchAussage : Prop :=
  ∀ (t t' : Ty .value) (k : Protocol) (q : List Message) (v : Nat) (next : ChanConfig),
    ChanStep ⟨.recv t k, .done, .data t' v :: q⟩ next → t' = t

theorem chanStep_noTypeMismatch : ChanStepNoTypeMismatchAussage := by
  intro t t' k q v next h
  cases h with
  | recvL t'' k'' pR'' q'' v'' =>
      rfl

end Gabbro.Core.Ast.Protocol
