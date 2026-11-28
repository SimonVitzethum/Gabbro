module

public import Core.Ast.Declaration.AsyncColdCall
public import Core.Ast.Declaration.CallTyping
public import Core.Ast.Semantik.Runtime.ExpressionCode
import Core.Ast.Semantik.Runtime.ValueCoercion

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

/-- Capture at the declared argument types, including the ordinary call's
    widening conversions. The generated product retains their order. -/
def _root_.Gabbro.Core.Ast.TypedCall.coldLayout
    (typed : TypedCall signatures call (.future slot)) : AsyncColdCall :=
  AsyncColdCall.ofParameters typed.signature.name typed.signature.parameters

def _root_.Gabbro.Core.Ast.TypedCall.coldCode (typed : TypedCall signatures call (.future slot))
    (scratch : Nat) : Fragment :=
  ((argsCode scratch call.args).anhaengen
    (.einzel (.baueTupel scratch typed.signature.parameters))).anhaengen
    (.einzel (typed.coldLayout.create scratch))

/-- Unpack the consumed entry product into the usual parameter locals before
    the body starts. The dispatch and unpack temporaries are cleared. -/
def _root_.Gabbro.Core.Ast.TypedCall.coldPollCode
    (typed : TypedCall signatures call (.future slot)) (scratch : Nat) (body : List Befehl) :
    List Befehl :=
  asyncPollPrologue typed.signature.name typed.signature.parameters scratch ++ body

/-- Decoding the product yields the same ordered arguments as direct-call
    argument conversion. Capture itself only writes the cold frame. -/
def TypedAsyncColdCaptureAussage : Prop :=
  ∀ (scope : Scope) (signatures : List CallSignature) (call : DirectCall scope) (slot : Nat)
    (typed : TypedCall signatures call (.future slot)) (scratch : Nat) (caller : Rahmen)
    (arguments : List (Option Dynamisch)),
    caller.rufArgumente scratch (call.args.map Sigma.fst) typed.signature.parameters = some arguments →
      ∃ payload : Wert (tupleType typed.signature.parameters),
        tupleLocals typed.signature.parameters payload (typed.signature.parameters.map fun _ => true) =
          arguments ∧
        (typed.coldCode scratch).code.drop (argsCode scratch call.args).code.length =
          [.baueTupel scratch typed.signature.parameters, typed.coldLayout.create scratch] ∧
        let packed := (Befehl.baueTupel scratch typed.signature.parameters).auswerten caller
        let cold := (typed.coldLayout.create scratch).auswerten packed
        (cold = packed.schreibe scratch (some ⟨typed.coldLayout.layout.type,
          variantInject typed.coldLayout.layout.cases typed.coldLayout.initial payload⟩)) ∧
        ∀ (poll : Rahmen) (body : List Befehl), poll.temp scratch = cold.temp scratch →
          let code := typed.coldPollCode scratch body
          let entered := (code.take 6).foldl (fun frame b => b.auswerten frame) poll
          code.drop 6 = body ∧ entered.pc = poll.pc + 6 ∧
            entered.lokale = arguments.reverse ++ poll.lokale ∧
            entered.temp scratch = some ⟨.bool, false⟩

private theorem packCallArguments (caller : Rahmen) (scratch : Nat)
    (sources targets : List (Ty .value)) (arguments : List (Option Dynamisch))
    (converted : caller.rufArgumente scratch sources targets = some arguments) :
    ∃ payload : Wert (tupleType targets),
      liesTupel caller.temp scratch targets = some payload ∧
      tupleLocals targets payload (targets.map fun _ => true) = arguments := by
  induction sources generalizing scratch targets arguments with
  | nil =>
    cases targets with
    | nil =>
      cases converted
      exact ⟨PUnit.unit, rfl, rfl⟩
    | cons => cases converted
  | cons source sources ih =>
    cases targets with
    | nil => cases converted
    | cons target targets =>
      have dynamic : (caller.temp scratch).bind (wertIn target) =
          ((caller.temp scratch).bind (wertAls target)).map
            (fun value => (⟨target, value⟩ : Dynamisch)) := by
        cases caller.temp scratch <;> rfl
      cases compatible : tyFits source target with
      | false =>
        simp only [Rahmen.rufArgumente, compatible, Bool.not_false, if_true,
          reduceCtorEq] at converted
      | true =>
        simp only [Rahmen.rufArgumente, compatible, Bool.not_true, if_false, dynamic]
          at converted
        cases head : (caller.temp scratch).bind (wertAls target) with
        | none =>
          rw [head] at converted
          change none = some arguments at converted
          cases converted
        | some value =>
          cases tail : caller.rufArgumente (scratch + 1) sources targets with
          | none =>
            rw [head, tail] at converted
            change none = some arguments at converted
            cases converted
          | some rest =>
            rw [head, tail] at converted
            change some (some ⟨target, value⟩ :: rest) = some arguments at converted
            have same := Option.some.inj converted
            obtain ⟨more, packed, decoded⟩ := ih (scratch + 1) targets rest tail
            exact ⟨(value, more),
              by simp only [liesTupel, head, packed, Option.bind_some] <;> rfl,
              by simp only [List.map_cons, tupleLocals, if_true, decoded, same]⟩

theorem typedAsyncColdCapture : TypedAsyncColdCaptureAussage := by
  intro scope signatures call slot typed scratch caller arguments converted
  obtain ⟨payload, packed, decoded⟩ :=
    packCallArguments caller scratch _ _ arguments converted
  let prepared := (Befehl.baueTupel scratch typed.signature.parameters).auswerten caller
  have captured : variantActual typed.coldLayout.arguments (prepared.temp scratch) =
      some payload := by
    change (((Befehl.baueTupel scratch typed.signature.parameters).auswerten caller).temp scratch).bind
      (wertAls (tupleType typed.signature.parameters)) = some payload
    simp only [Befehl.auswerten, packed, Option.map_some, Rahmen.schreibe,
      Function.update_self, Option.bind_some]
    exact wertAls_selbst payload
  have coldCall := asyncColdCall typed.coldLayout scratch [] prepared payload captured
  refine ⟨payload, decoded, ?_, coldCall.1, ?_⟩
  · simp only [TypedCall.coldCode, Fragment.anhaengen, Fragment.einzel, List.append_assoc,
      List.cons_append, List.nil_append, List.drop_left]
  · intro poll body invariant
    have dispatched := coldCall.2.2.2.2 poll invariant
    let resumed := (AsyncFrameLayout.clearDispatch scratch).auswerten
      ((typed.coldLayout.layout.resume scratch).auswerten poll)
    have pc : resumed.pc = poll.pc + 2 := dispatched.1
    have locals : resumed.lokale =
        some ⟨tupleType typed.signature.parameters, payload⟩ :: poll.lokale := dispatched.2.1
    let read := (Befehl.lesen scratch 0).auswerten resumed
    let dropped := (Befehl.blockEnde 1).auswerten read
    have value : dropped.temp scratch = some ⟨tupleType typed.signature.parameters, payload⟩ := by
      change (resumed.schreibe scratch (resumed.lokale[0]?.join)).temp scratch = _
      simp only [Rahmen.schreibe, Function.update_self, locals, List.getElem?_cons_zero,
        Option.join_some]
    have remaining : dropped.lokale = poll.lokale := by
      change resumed.lokale.drop 1 = _
      rw [locals]
      rfl
    let bound := (Befehl.bindeTupel scratch typed.signature.parameters
      (typed.signature.parameters.map fun _ => true)).auswerten dropped
    have boundLocals : bound.lokale = arguments.reverse ++ poll.lokale := by
      change ((((dropped.temp scratch).bind (wertAls (tupleType typed.signature.parameters))).map
        (fun product => tupleLocals typed.signature.parameters product
          (typed.signature.parameters.map fun _ => true))).getD []).reverse ++ dropped.lokale = _
      simp only [value, Option.bind_some, wertAls_selbst, Option.map_some, Option.getD_some,
        decoded, remaining]
    change body = body ∧
      ((AsyncFrameLayout.clearDispatch scratch).auswerten bound).pc = poll.pc + 6 ∧
      ((AsyncFrameLayout.clearDispatch scratch).auswerten bound).lokale =
        arguments.reverse ++ poll.lokale ∧
      ((AsyncFrameLayout.clearDispatch scratch).auswerten bound).temp scratch = some ⟨.bool, false⟩
    refine ⟨rfl, ?_, boundLocals, ?_⟩
    · change ((resumed.pc + 1) + 1) + 1 + 1 = poll.pc + 6
      rw [pc]
    · exact Function.update_self _ _ _

def TypedAsyncColdCaptureErfuellbarAussage : Prop :=
  ∃ (call : DirectCall []) (signature : CallSignature)
    (typed : TypedCall [signature] call (.future 0)) (start : Rahmen),
    (argsCode 0 call.args).code = [.wahrheitswert 0 true] ∧
    ((Befehl.wahrheitswert 0 true).auswerten start).rufArgumente 0 (call.args.map Sigma.fst)
      typed.signature.parameters = some [some ⟨.bool, true⟩]

theorem typedAsyncColdCapture_erfuellbar : TypedAsyncColdCaptureErfuellbarAussage := by
  let name : Identifier := keywordName 'f' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let call : DirectCall [] := ⟨name, directName_of_singleton rfl, [⟨.bool, .trueLit⟩]⟩
  let signature : CallSignature := ⟨name, [.bool], some .bool, true⟩
  let typed : TypedCall [signature] call (.future 0) := ⟨signature, rfl, rfl, rfl⟩
  exact ⟨call, signature, typed, Rahmen.start [], rfl, rfl⟩

/-- The poll function receives the private variant as one argument local.
    Restoring the body parameters consumes that local and clears the dispatch
    temporary before the body can run. -/
def AsyncFunctionPollEntryAussage : Prop :=
  ∀ (scope : Scope) (signatures : List CallSignature) (call : DirectCall scope) (slot : Nat)
    (typed : TypedCall signatures call (.future slot)) (caller : Rahmen)
    (arguments : List (Option Dynamisch)),
    caller.rufArgumente 0 (call.args.map Sigma.fst) typed.signature.parameters = some arguments →
    let packed := (Befehl.baueTupel 0 typed.signature.parameters).auswerten caller
    let cold := (typed.coldLayout.create 0).auswerten packed
    ∀ (poll : Rahmen) (globals : List (Option Dynamisch)) (body : Fragment),
      poll.lokale = cold.temp 0 :: globals →
      let code := (asyncPollBody typed.signature.name typed.signature.parameters body).code
      let entered := (code.take 8).foldl (fun frame b => b.auswerten frame) poll
      code.drop 8 = body.code ∧ entered.pc = poll.pc + 8 ∧
        entered.lokale = arguments.reverse ++ globals ∧ entered.temp 0 = some ⟨.bool, false⟩

theorem asyncFunctionPollEntry : AsyncFunctionPollEntryAussage := by
  intro scope signatures call slot typed caller arguments converted
  dsimp only
  intro poll globals body input
  obtain ⟨_, _, _, _, entered⟩ := typedAsyncColdCapture scope signatures call slot typed 0 caller arguments converted
  let loaded := (Befehl.blockEnde 1).auswerten ((Befehl.lesen 0 0).auswerten poll)
  have temporary : loaded.temp 0 =
      ((typed.coldLayout.create 0).auswerten ((Befehl.baueTupel 0 typed.signature.parameters).auswerten caller)).temp 0 := by
    change (poll.schreibe 0 (poll.lokale[0]?.join)).temp 0 = _
    simp only [Rahmen.schreibe, Function.update_self, input, List.getElem?_cons_zero, Option.join_some]
  have locals : loaded.lokale = globals := by
    change poll.lokale.drop 1 = _
    rw [input]
    rfl
  obtain ⟨_, pc, restored, dispatch⟩ := entered loaded body.code temporary
  refine ⟨rfl, ?_, ?_, dispatch⟩
  · exact pc
  · rw [locals] at restored
    exact restored

theorem asyncFunctionPollEntry_erfuellbar :
    ∃ (call : DirectCall []) (signature : CallSignature)
      (typed : TypedCall [signature] call (.future 0)) (caller poll : Rahmen)
      (arguments : List (Option Dynamisch)),
      caller.rufArgumente 0 (call.args.map Sigma.fst) typed.signature.parameters = some arguments ∧
      poll.lokale = ((typed.coldLayout.create 0).auswerten
        ((Befehl.baueTupel 0 typed.signature.parameters).auswerten caller)).temp 0 :: [] := by
  obtain ⟨call, signature, typed, start, _, converted⟩ := typedAsyncColdCapture_erfuellbar
  let caller := (Befehl.wahrheitswert 0 true).auswerten start
  let cold := (typed.coldLayout.create 0).auswerten
    ((Befehl.baueTupel 0 typed.signature.parameters).auswerten caller)
  exact ⟨call, signature, typed, caller, { start with lokale := [cold.temp 0] }, _, converted, rfl⟩

end Gabbro.Core.Ast.Semantik
