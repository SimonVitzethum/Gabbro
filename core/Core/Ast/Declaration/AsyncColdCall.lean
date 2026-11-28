module

public import Core.Ast.Declaration.AsyncFrameTransfer
import Core.Ast.Semantik.Runtime.ValueCoercion

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine

/-- Entry layout for a body with no suspension points. The payload contains
the already evaluated arguments, if any. -/
structure AsyncColdCall where
  name : Identifier
  arguments : Option (Ty .value)

def AsyncColdCall.layout (call : AsyncColdCall) : AsyncFrameLayout :=
  ⟨call.name, [⟨call.name, call.arguments, 1⟩]⟩

def AsyncColdCall.initial (call : AsyncColdCall) : Fin call.layout.cases.length :=
  ⟨0, Nat.zero_lt_succ _⟩

/-- The caller creates a cold frame with the existing private variant instruction. -/
def AsyncColdCall.create (call : AsyncColdCall) (slot : Nat) : Befehl :=
  call.layout.save slot call.initial

/-- The poll entry transfers the saved arguments to the body, then invalidates
the private dispatch temporary before entering the body. -/
def AsyncColdCall.pollCode (call : AsyncColdCall) (slot : Nat) (body : List Befehl) :
    List Befehl :=
  call.layout.resume slot :: AsyncFrameLayout.clearDispatch slot :: body

def AsyncColdCallAussage : Prop :=
  ∀ (call : AsyncColdCall) (slot : Nat) (body : List Befehl) (caller : Rahmen)
    (arguments : Wert (call.arguments.getD .productEnd)),
    variantActual call.arguments (caller.temp slot) = some arguments →
      let cold := (call.create slot).auswerten caller
      cold = caller.schreibe slot (some ⟨call.layout.type,
        variantInject call.layout.cases call.initial arguments⟩) ∧
      (call.pollCode slot body)[0]? = some (call.layout.resume slot) ∧
      (call.pollCode slot body)[1]? = some (AsyncFrameLayout.clearDispatch slot) ∧
      (call.pollCode slot body).drop 2 = body ∧
      ∀ poll : Rahmen, poll.temp slot = cold.temp slot →
        let dispatched := (call.layout.resume slot).auswerten poll
        let entered := (AsyncFrameLayout.clearDispatch slot).auswerten dispatched
        entered.pc = poll.pc + 2 ∧
        entered.lokale = (if call.arguments.isSome then variantPayload call.arguments arguments ::
          poll.lokale else poll.lokale) ∧
        (entered.temp slot).bind (wertAls call.layout.type) = none ∧
        ∀ other, other ≠ slot → entered.temp other = poll.temp other

theorem asyncColdCall : AsyncColdCallAussage := by
  intro call slot body caller arguments captured
  obtain ⟨created, _⟩ := asyncFrameResume call.layout slot call.initial arguments caller captured
  refine ⟨created, rfl, rfl, rfl, ?_⟩
  intro poll same
  obtain ⟨offset, branch, transferred⟩ :=
    asyncFrameTransfer call.layout slot call.initial arguments caller poll captured same
  change some (1, call.arguments.isSome) = some (offset, call.arguments.isSome) at branch
  have offsetOne : offset = 1 := (congrArg Prod.fst (Option.some.inj branch)).symm
  subst offset
  exact transferred

/-- The caller's only step has the same ideal and implementation transition
and records no outside effects. -/
def AsyncColdCallMachineAussage : Prop :=
  ∀ (call : AsyncColdCall) (slot : Nat)
    (env : Einrichtung Nat Zelle Int Nat Rahmen PUnit PUnit) (tick : Nat) (context : Kontext)
    (s : Zustand),
    let b := call.create slot
    let plan := b.plan (s.lokal context) 0
    let next := b.nach context s
    (∀ plans u, b.ideal context s () plans u ↔ plans = [plan] ∧ u = next) ∧
    (∀ plans u, b.impl context s () plans u ↔ plans = [plan] ∧ u = next) ∧
    FuehrtSchrittAus env tick context s next plan ⟨[], []⟩ next

theorem asyncColdCallMachine : AsyncColdCallMachineAussage := by
  intro call slot env tick context s
  exact asyncFrameMachine call.layout slot call.initial env tick context s (call.create slot)
    (List.mem_cons_self ..)

/-- A captured Boolean survives construction and is available at the first
body instruction after the two poll-entry instructions. -/
def AsyncColdCallErfuellbarAussage : Prop :=
  ∃ (call : AsyncColdCall) (caller : Rahmen)
    (arguments : Wert (call.arguments.getD .productEnd)),
    call.arguments = some .bool ∧
    variantActual call.arguments (caller.temp 0) = some arguments ∧
    let cold := (call.create 0).auswerten caller
    let entered := (AsyncFrameLayout.clearDispatch 0).auswerten ((call.layout.resume 0).auswerten cold)
    (call.pollCode 0 [.rueckVoid])[entered.pc - cold.pc]? = some .rueckVoid ∧
    entered.lokale = some ⟨.bool, true⟩ :: cold.lokale

theorem asyncColdCall_erfuellbar : AsyncColdCallErfuellbarAussage := by
  let call : AsyncColdCall := ⟨indexSomeName, some .bool⟩
  let caller := (Rahmen.start []).schreibe 0 (some ⟨.bool, true⟩)
  have captured : variantActual call.arguments (caller.temp 0) = some true := by
    change ((Function.update (Rahmen.start []).temp 0 (some ⟨.bool, true⟩)) 0).bind
      (wertAls .bool) = some true
    simp only [Function.update_self, Option.bind_some]
    exact wertAls_selbst (type := .bool) true
  refine ⟨call, caller, true, rfl, captured, ?_⟩
  let cold := (call.create 0).auswerten caller
  obtain ⟨pc, locals, _⟩ := (asyncColdCall call 0 [.rueckVoid] caller true captured).2.2.2.2 cold rfl
  dsimp only
  rw [pc, Nat.add_sub_cancel_left]
  exact ⟨rfl, locals⟩

end Gabbro.Core.Ast.Semantik
