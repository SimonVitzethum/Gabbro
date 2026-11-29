/-
  File:      Core/Ast/Protocol/Satisfiable.lean
  Subject:   A concrete protocol and a complete run of both endpoints, establishing that the
             premise bundle of the channel theorems is jointly satisfiable without witnesses
             (`dokumente/PLAN-COMPILER-READY.md` B34).
-/
module

public import Core.Ast.Protocol.Progress

@[expose] public section

namespace Gabbro.Core.Ast.Protocol

/-- The arms of the example: `ok` carries a boolean back, `err` closes immediately. -/
def sampleArms : List (Label × Protocol) :=
  [("ok", .recv .bool .done), ("err", .done)]

/-- `send integer; offer { ok: recv bool; done, err: done }`. -/
def sampleProtocol : Protocol := .send (.int 0 100) (.offer sampleArms)

theorem sampleProtocol_wellFormed : sampleProtocol.wellFormed := by
  simp only [sampleProtocol, Protocol.wellFormed, Protocol.wfAux]
  refine ⟨?_, ?_⟩
  · intro h
    cases h
  · intro e he
    simp only [sampleArms, List.mem_cons, List.mem_singleton] at he
    rcases he with rfl | rfl <;> simp only [Protocol.wfAux]

/-- The well-formedness premise is not vacuous: a closed, guarded protocol exists. -/
def ProtocolWellFormedErfuellbarAussage : Prop := ∃ p : Protocol, p.wellFormed

theorem protocolWellFormed_erfuellbar : ProtocolWellFormedErfuellbarAussage :=
  ⟨sampleProtocol, sampleProtocol_wellFormed⟩

/-- A full two-endpoint run from a dual pair to `done` on both sides with an empty queue. -/
def ProtocolRunSatisfiableAussage : Prop :=
  ∃ p : Protocol, p.wellFormed ∧ ChanRun ⟨p, p.dual, []⟩ ⟨.done, .done, []⟩

theorem protocolRun_satisfiable : ProtocolRunSatisfiableAussage := by
  refine ⟨sampleProtocol, sampleProtocol_wellFormed, ?_⟩
  exact ChanRun.cons
    (ChanStep.sendL (.int 0 100) (.offer sampleArms) sampleProtocol.dual [] 0)
    (ChanRun.cons
      (ChanStep.recvR (.int 0 100) (.offer sampleArms).dual (.offer sampleArms) [] 0)
      (ChanRun.cons
        (ChanStep.chooseR (sampleArms.map (fun e => (e.1, e.2.dual))) 1 "err" .done
          (.offer sampleArms) [] (by rfl))
        (ChanRun.cons
          (ChanStep.offerL sampleArms 1 "err" .done .done [] (by rfl))
          (ChanRun.nil ⟨.done, .done, []⟩))))

end Gabbro.Core.Ast.Protocol
