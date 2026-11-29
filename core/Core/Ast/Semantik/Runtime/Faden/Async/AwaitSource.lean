module

public import Core.Ast.Declaration.AsyncCallLowering
public import Core.Ast.Declaration.FutureOwnershipSource
public import Core.Ast.Declaration.UnitCalls
public import Core.Ast.Semantik.Runtime.Faden.Async.Claim
public import Core.Ast.Semantik.Runtime.Faden.Async.Publication

@[expose] public section

namespace Gabbro.Core.Ast

open FutureOwnership

/-- Look up the ownership flow of an async declaration by its position in
    the unit. A synchronous declaration cannot supply such a flow. -/
def UnitBody.asyncFlowAt : UnitBody before after → Nat → Option (Identifier × Flow)
  | .done, _ => none
  | .step (.asyncFunction args) _, 0 => some (args.1.name, args.1.body.futureFlow)
  | .step _ _, 0 => none
  | .step _ rest, n + 1 => rest.asyncFlowAt n

theorem UnitBody.asyncFlowAt_mem (unit : UnitBody before after) {n name flow}
    (found : unit.asyncFlowAt n = some (name, flow)) : flow ∈ unit.futureFlows := by
  induction unit generalizing n with
  | done => cases found
  | step decl rest ih =>
    cases n with
    | zero =>
      cases decl <;> cases found
      exact List.mem_cons_self ..
    | succ n =>
      have member := ih (n := n) (by cases decl <;> exact found)
      cases decl
      · exact member
      · exact List.mem_cons_of_mem _ member
      · exact member
      · exact member
      · exact member
      · exact member
      · exact member
      · exact List.mem_cons_of_mem _ member

theorem UnitBody.asyncFlowAt_sound (unit : UnitBody before after) {n name flow}
    (found : unit.asyncFlowAt n = some (name, flow)) (checked : unit.checkFutureOwnership = true)
    {events continues} (path : Path flow events continues) :
    Trace ∅ events ∅ ∧ ∀ slot, Paired (eventsAt slot events) :=
  futureOwnershipSound flow (List.all_eq_true.mp checked flow (unit.asyncFlowAt_mem found)) events continues path

theorem UnitBody.asyncFlowAt_await (unit : UnitBody before after) {n name flow key continues prior later}
    (found : unit.asyncFlowAt n = some (name, flow)) (checked : unit.checkFutureOwnership = true)
    (path : Path flow (prior ++ Event.consume key .awaited :: later) continues) :
    ∃ live, Trace ∅ prior live ∧ Move live (.consume key .awaited) (live.erase key) := by
  have cut {initial : Live} (used : List Event)
      (trace : Trace initial (used ++ Event.consume key .awaited :: later) ∅) :
      ∃ live, Trace initial used live ∧ Move live (.consume key .awaited) (live.erase key) := by
    induction used generalizing initial with
    | nil =>
      cases trace with
      | step move _ =>
        cases move with
        | consume held => exact ⟨initial, .done, .consume held⟩
    | cons event used ih =>
      cases trace with
      | step move rest =>
        obtain ⟨live, left, awaits⟩ := ih rest
        exact ⟨live, .step move left, awaits⟩
  exact cut prior (unit.asyncFlowAt_sound found checked path).1

namespace Semantik

open Maschine

/-- Static lowering coordinates of a result-binding await. The ownership
    key stays fixed while the physical slot follows lexical scope. -/
structure AsyncAwaitSite where
  declaration : Nat
  function : Identifier
  scope : Scope
  call : DirectCall scope
  key : Nat
  localSlot : Nat
  scratch : Nat
  claimPc : Nat
  resumePc : Nat
  taskSlot : Nat
  resultSlot : Nat
  resultType : Ty .value

abbrev AsyncAwaitSite.typed (site : AsyncAwaitSite) (source : Ast.Unit) :=
  TypedCall source.2.callSignatures site.call (.future site.key)

/-- An admitted occurrence belongs to an actual async declaration and has
    a checked creation and consumption of the same source binding. -/
def AsyncAwaitSite.InSource (site : AsyncAwaitSite) (source : Ast.Unit) : Prop :=
  source.2.checkCalls = true ∧ source.2.checkFutureOwnership = true ∧
    ⟨site.scope, site.call, .future site.key⟩ ∈ source.2.callSites ∧
    (∃ flow events continues, source.2.asyncFlowAt site.declaration = some (site.function, flow) ∧
      Path flow events continues ∧ Event.consume site.key .awaited ∈ events) ∧
    ∃ typed : site.typed source, ∃ result,
      TypedCall.resolve source.2.callSignatures site.call (.future site.key) = some typed ∧
        typed.signature.result = some result ∧ Fits result site.resultType

/-- All projections refer to the same elaborated unit. Task input is the
    actually published frame stored by the executor. -/
structure AsyncAwaitProgram (u : AsyncExecutorUnit capacity) where
  source : Ast.Unit
  sites : List AsyncAwaitSite
  code : u.program = fragment .unit source
  calls : source.2.checkCalls = true
  ownership : source.2.checkFutureOwnership = true
  input : Zustand → Nat → Option Dynamisch

def AsyncAwaitProgram.publication {u : AsyncExecutorUnit capacity} (p : AsyncAwaitProgram u) :
    AsyncPollPublicationBinding u :=
  ⟨p.source, p.code, p.calls, p.ownership⟩

/-- Source-side lowering installs the whole claim at the selected source
    position. Each checked async consumption is covered by the site table. -/
def AsyncAwaitSourceLayoutAussage (u : AsyncExecutorUnit capacity) (p : AsyncAwaitProgram u) : Prop :=
  u.program = fragment .unit p.source ∧
    (∀ site ∈ p.sites, site.InSource p.source ∧ site.taskSlot ≠ site.resultSlot ∧
      ∀ typed : site.typed p.source,
      let claim := asyncAwaitClaimCode typed.coldLayout.layout.type site.localSlot site.scratch
      (u.program.code.drop site.claimPc).take claim.length = claim ∧
        u.program.code[site.resumePc]? = some (.bindeWert site.resultSlot site.resultType false)) ∧
    ∀ decl name flow events continues key,
      p.source.2.asyncFlowAt decl = some (name, flow) → Path flow events continues →
      Event.consume key .awaited ∈ events →
        ∃ site ∈ p.sites, site.declaration = decl ∧ site.function = name ∧ site.key = key

/-- Execution of the three private instructions at one source occurrence.
    Ticks may be separated by other contexts' steps. The ownership move
    names the same lexical key even when the runtime slot has shifted. -/
def AsyncAwaitClaimAt (u : AsyncExecutorUnit capacity) (p : AsyncAwaitProgram u)
    (site : AsyncAwaitSite) (typed : site.typed p.source)
    (ideal : I.Lauf u.sourceMachine) (concrete : Maschine.Lauf u.sourceMachine)
    (caller : Kontext) (ticks : Fin 3 → Nat)
    (record : Wert typed.coldLayout.layout.type) : Prop :=
  StrictMono ticks ∧
    let first := ideal.zeit.zustand (ticks 0)
    let last := ideal.zeit.zustand (ticks 2 + 1)
    let frame := first.lokal caller
    frame.funktion = some site.function ∧ frame.pc = site.claimPc ∧
    (∀ lock, (first.sperren lock).besitzer ≠ some caller) ∧
    (frame.lokale[site.localSlot]?.join.bind (wertAls typed.coldLayout.layout.type)) = some record ∧
    (∃ flow prior later continues, p.source.2.asyncFlowAt site.declaration =
      some (site.function, flow) ∧ Path flow (prior ++ Event.consume site.key .awaited :: later) continues) ∧
    (∀ i : Fin 3, ∃ b,
      (asyncAwaitClaimCode typed.coldLayout.layout.type site.localSlot site.scratch)[i.val]? = some b ∧
      u.sourceMachine.system.kopf (ideal.zeit.zustand (ticks i)) caller = some b ∧
      ideal.zeit.spur (ticks i) = some (.kontext caller (), ⟨[], []⟩) ∧
      concrete.zeit.spur (ticks i) = some (.kontext caller (), ⟨[], []⟩)) ∧
    (last.lokal caller).lokale = frame.lokale.set site.localSlot none ∧
    ((last.lokal caller).temp site.scratch).bind (wertAls typed.coldLayout.layout.type) = some record

/-- The admitted task carries the frame moved by the source claim. A worker
    starts the registered poll entry with that frame as its private argument. -/
def AsyncAwaitFirstPollAt (u : AsyncExecutorUnit capacity) (p : AsyncAwaitProgram u)
    (site : AsyncAwaitSite) (typed : site.typed p.source)
    (ideal : I.Lauf u.sourceMachine) (caller : Kontext)
    (record : Wert typed.coldLayout.layout.type) (child spawn take enter : Nat)
    (task worker : Nat) : Prop :=
  spawn < take ∧ take < enter ∧
    u.commits ideal.zeit.spur spawn = some (.spawn task, .accepted) ∧
    u.commits ideal.zeit.spur take = some (.take worker, .task task) ∧
  ((ideal.zeit.zustand spawn).lokal caller).fadennr site.taskSlot = some task ∧
  (((ideal.zeit.zustand spawn).lokal caller).temp site.scratch).bind
      (wertAls typed.coldLayout.layout.type) = some record ∧
    p.input (ideal.zeit.zustand spawn) task = none ∧
    p.input (ideal.zeit.zustand (spawn + 1)) task = some ⟨typed.coldLayout.layout.type, record⟩ ∧
    p.input (ideal.zeit.zustand take) task = some ⟨typed.coldLayout.layout.type, record⟩ ∧
  (((ideal.zeit.zustand (spawn + 1)).lokal caller).temp site.scratch).bind
      (wertAls typed.coldLayout.layout.type) = none ∧
  caller ≠ .faden child ∧
  u.sourceMachine.system.kopf (ideal.zeit.zustand enter) (.faden child) = some (.lesen 0 0) ∧
  ideal.zeit.spur enter = some (.kontext (.faden child) (), ⟨[], []⟩) ∧
    ∃ entry ∈ ((ideal.zeit.zustand spawn).lokal caller).funktionen,
      entry.name = typed.signature.name ∧ entry.parameter = [typed.coldLayout.layout.type] ∧
      entry.result = typed.signature.result ∧
      let frame := (ideal.zeit.zustand enter).lokal (.faden child)
      frame.pc = entry.adresse ∧ frame.funktion = some site.call.name ∧
        frame.lokale.head?.join = some ⟨typed.coldLayout.layout.type, record⟩

/-- The source resumes at its compiled continuation with the Ready value
    bound at the declared result type. Pending publications of the same task
    preserve the suspended call and precede any second poll. -/
def AsyncAwaitResumesAt (u : AsyncExecutorUnit capacity) (p : AsyncAwaitProgram u)
    (site : AsyncAwaitSite) (ideal : I.Lauf u.sourceMachine) (concrete : Maschine.Lauf u.sourceMachine)
    (caller : Kontext) (resume : Nat) : Prop :=
  ∃ (typed : site.typed p.source) (record : Wert typed.coldLayout.layout.type)
    (claim : Fin 3 → Nat) (child spawn firstTake firstWorker enter take join ready : Nat)
    (finish : AsyncPollReturnSite) (value : Dynamisch),
    AsyncAwaitClaimAt u p site typed ideal concrete caller claim record ∧
    claim 2 < spawn ∧ enter < ready ∧ firstTake ≤ take ∧ ready < resume ∧
    (ideal.zeit.zustand (claim 0)).epoche = (ideal.zeit.zustand (resume + 1)).epoche ∧
    AsyncAwaitFirstPollAt u p site typed ideal caller record child spawn firstTake enter finish.task firstWorker ∧
    (take = firstTake → finish.child = child ∧ finish.worker = firstWorker ∧ enter < join) ∧
    (firstTake < take → ∃ park parkJoin pending continuation mask,
      enter < parkJoin ∧ pending < take ∧ park.child = child ∧ park.task = finish.task ∧
        park.worker = firstWorker ∧
        park.output = .pending continuation mask ∧
        AsyncPollReturnCommitAt u ideal pending park ∧
        AsyncPollPublicationAt u p.publication ideal concrete firstTake parkJoin pending park) ∧
    finish.owner = caller ∧ finish.output.result = .ready ∧
    AsyncPollReturnCommitAt u ideal ready finish ∧
    AsyncPollPublicationAt u p.publication ideal concrete take join ready finish ∧
    finish.publication (ideal.zeit.zustand join) = .ready (some value) ∧
    ((ideal.zeit.zustand resume).lokal caller).fadennr site.taskSlot = some finish.task ∧
    ((ideal.zeit.zustand resume).lokal caller).temp site.resultSlot = some value ∧
    (∀ g ∈ (finish.handoff (ideal.zeit.zustand join)).handles
        ((ideal.zeit.zustand join).lokal (.faden finish.child)),
      (ideal.zeit.zustand resume).rechte.Gueltig g ∧
        (ideal.zeit.zustand resume).buchung.haelt caller g .freigeben) ∧
    ∃ bound, wertIn site.resultType value = some bound ∧
      ((ideal.zeit.zustand (resume + 1)).lokal caller).lokale.head?.join = some bound ∧
      ∃ after, concrete.zeit.zustand (resume + 1) = some after ∧
        (after.lokal caller).lokale.head?.join = some bound

/-- The compiled result binding actually takes a step in the source
    function. This predicate also identifies the cut of the concrete step. -/
def AsyncAwaitResuming (u : AsyncExecutorUnit capacity) (site : AsyncAwaitSite)
    (ideal : I.Lauf u.sourceMachine) (concrete : Maschine.Lauf u.sourceMachine)
    (caller : Kontext) (tick : Nat) : Prop :=
  let state := ideal.zeit.zustand tick
  (state.lokal caller).funktion = some site.function ∧ (state.lokal caller).pc = site.resumePc ∧
    u.sourceMachine.system.kopf state caller = some (.bindeWert site.resultSlot site.resultType false) ∧
    ideal.zeit.spur tick = some (.kontext caller (), ⟨[], []⟩) ∧
    concrete.zeit.spur tick = some (.kontext caller (), ⟨[], []⟩)

/-- Compose the checked source occurrence with its actual poll execution.
    A blocked await owes no resumption. Every execution of its binding
    must instead be backed by the original claim and the same task's Ready. -/
def AsyncAwaitSourceResumeAussage (u : AsyncExecutorUnit capacity) (p : AsyncAwaitProgram u) : Prop :=
  ∀ (ideal : I.Lauf u.sourceMachine) (concrete : Maschine.Lauf u.sourceMachine),
    I.Laeufe u.sourceMachine ideal → Maschine.Laeufe u.sourceMachine ideal.umgebung concrete →
    I.Laufabgleich concrete ideal → ∀ site ∈ p.sites, ∀ caller tick,
      AsyncAwaitResuming u site ideal concrete caller tick →
        AsyncAwaitResumesAt u p site ideal concrete caller tick

/-- A single executor discharges the B20 and publication duties and executes
    a parsed async function whose ownership path creates and awaits the same
    binding before the concrete result-binding step. -/
def AsyncAwaitSourceErfuellbarAussage : Prop :=
  ∃ (u : AsyncExecutorUnit 0) (p : AsyncAwaitProgram u) (sourceText : Text.RawText),
    Ast.Parse (category := .unit) sourceText p.source ∧
    (∃ pieces prior later, Text.Lexed sourceText pieces ∧
      Text.canonicalTokens pieces = prior ++ .punctuation ['.'] :: .word "await".toList :: later) ∧
    AsyncExecutorLibraryAussage u ∧
    AsyncExecutorPollPublicationAussage u p.publication ∧
    AsyncExecutorPollPublicationErfuellbarAussage u p.publication ∧
    AsyncAwaitSourceLayoutAussage u p ∧ AsyncAwaitSourceResumeAussage u p ∧
    ∃ site ∈ p.sites, ∃ flow continues,
      p.source.2.asyncFlowAt site.declaration = some (site.function, flow) ∧
      Path flow [.create site.key, .consume site.key .awaited] continues ∧
      ∃ (ideal : I.Lauf u.sourceMachine) (concrete : Maschine.Lauf u.sourceMachine) (caller : Kontext) (tick : Nat),
        I.Laeufe u.sourceMachine ideal ∧ Maschine.Laeufe u.sourceMachine ideal.umgebung concrete ∧
        I.Laufabgleich concrete ideal ∧ AsyncAwaitResuming u site ideal concrete caller tick

end Semantik
end Gabbro.Core.Ast
