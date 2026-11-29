module

public import Core.Ast.Declaration.FutureOwnershipSource
public import Core.Ast.Declaration.UnitCalls
public import Core.Ast.Semantik.Runtime.Faden.Async.Return
public import Core.Verfeinerung.Abnahme.Beweise.AsyncExecutorAssembly

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine I

/-- The data made available by a poll publication. The Pending payload
    carries its resume address and packed locals in lexical order. -/
inductive AsyncPublishedPoll where
  | pending (continuation : Nat) (mask : List Bool) (locals : List (Option Dynamisch))
  | ready (value : Option Dynamisch)

def AsyncPollReturnSite.publication (site : AsyncPollReturnSite) (s : Zustand) : AsyncPublishedPoll :=
  let frame := s.lokal (.faden site.child)
  match site.output with
  | .pending continuation mask => .pending continuation mask (saveLiveLocals mask frame.lokale)
  | .ready resultSlot => .ready (resultSlot.bind frame.temp)

/-- Publication is bound to the same elaboration as the machine. Call and
    ownership checking certify this source before its return sites are used. -/
structure AsyncPollPublicationBinding (u : AsyncExecutorUnit capacity) where
  source : Ast.Unit
  code : u.program = fragment .unit source
  calls : source.2.checkCalls = true
  ownership : source.2.checkFutureOwnership = true

/-- A return site is read at the owner's actual program counter, and the child
    identity is read through the source operand of that instruction. -/
def AsyncPollPublicationBinding.atJoin {u : AsyncExecutorUnit capacity}
    (binding : AsyncPollPublicationBinding u) (site : AsyncPollReturnSite) (s : Zustand) : Prop :=
  let frame := s.lokal site.owner
  (fragment .unit binding.source).code[frame.pc]? = some site.instruction ∧
    frame.fadennr site.childSlot = some site.child ∧
    s.erzeuger (.faden site.child) = some site.owner

/-- A joined child's real frame is available once its return has been committed.
    Pending data is visible during the waiting and notified phases. -/
noncomputable def AsyncPollReturnSite.published (site : AsyncPollReturnSite) (u : AsyncExecutorUnit capacity)
    (s : Zustand) : Option AsyncPublishedPoll :=
  match s.erzeuger (.faden site.child), site.output.result,
      (u.localState s).scheduler.phase site.task with
  | none, .pending, .waiting | none, .pending, .notified | none, .ready, .finished =>
    some (site.publication s)
  | _, _, _ => none

theorem AsyncPollReturnSite.published_while_polling (site : AsyncPollReturnSite)
    (u : AsyncExecutorUnit capacity) (s : Zustand) {notified : Bool}
    (polling : (u.localState s).scheduler.phase site.task = .polling notified) :
    site.published u s = none := by
  cases creator : s.erzeuger (.faden site.child) <;> cases output : site.output <;>
    simp only [AsyncPollReturnSite.published, creator, output, AsyncPollOutput.result, polling]

theorem AsyncPollReturnSite.published_matches (site : AsyncPollReturnSite)
    (u : AsyncExecutorUnit capacity)
    {ideal : I.Lauf u.sourceMachine} {concrete : Maschine.Lauf u.sourceMachine}
    (matched : Laufabgleich concrete ideal) (tick : Nat) :
    (concrete.zeit.zustand tick).bind (site.published u) = site.published u (ideal.zeit.zustand tick) := by
  simp only [u.sourceStateMatches matched tick, Option.bind_some]

/-- The actual atomic update identifies the successful return, including its
    scheduler worker, task and result. -/
def AsyncPollReturnCommitAt (u : AsyncExecutorUnit capacity)
    (ideal : I.Lauf u.sourceMachine) (commit : Nat) (site : AsyncPollReturnSite) : Prop :=
  ∃ serial, u.readCommit (ideal.zeit.spur commit) =
    some (serial, .returnPoll site.worker site.output.result, .task site.task)

/-- Every decoded poll return comes from a site of the checked fragment,
    selected by its actual worker and joined child in the same epoch. -/
def AsyncPollPublicationSitesAussage (u : AsyncExecutorUnit capacity)
    (binding : AsyncPollPublicationBinding u) : Prop :=
  ∀ (ideal : I.Lauf u.sourceMachine), I.Laeufe u.sourceMachine ideal → ∀ tick id worker result task,
    u.readCommit (ideal.zeit.spur tick) = some (id, .returnPoll worker result, .task task) →
    ∃ (site : AsyncPollReturnSite) (join : Nat), join < tick ∧
      (ideal.zeit.zustand join).epoche = (ideal.zeit.zustand tick).epoche ∧
      binding.atJoin site (ideal.zeit.zustand join) ∧
      site.worker = worker ∧ site.task = task ∧ site.output.result = result ∧
      (u.localState (ideal.zeit.zustand join)).scheduler.worker worker = some task

/-- The matching worker claim, actual join and atomic publication belong to
    one epoch. Both executions take the join. The child frame supplies the
    payload, while the join transfers the associated rights to its creator. -/
def AsyncPollPublicationAt (u : AsyncExecutorUnit capacity) (binding : AsyncPollPublicationBinding u)
    (ideal : I.Lauf u.sourceMachine) (concrete : Maschine.Lauf u.sourceMachine)
    (take join commit : Nat) (site : AsyncPollReturnSite) : Prop :=
  take < join ∧ join < commit ∧
    (ideal.zeit.zustand take).epoche = (ideal.zeit.zustand (commit + 1)).epoche ∧
    u.commits ideal.zeit.spur take = some (.take site.worker, .task site.task) ∧
    let before := ideal.zeit.zustand join
    let after := ideal.zeit.zustand (join + 1)
    binding.atJoin site before ∧
    ∃ enabled : site.Enabled (u.localState before).scheduler before,
      u.sourceMachine.system.kopf before site.owner = some site.instruction ∧
      ideal.zeit.spur join = some (.kontext site.owner (), ⟨[], []⟩) ∧
      concrete.zeit.spur join = some (.kontext site.owner (), ⟨[], []⟩) ∧
      after.buchung = ((site.handoff before).move before (.faden site.child) enabled.joins.authorized).buchung ∧
      after.erzeuger (.faden site.child) = none ∧
      (∀ cut, take < cut → cut ≤ commit →
        let scheduler := (u.localState (ideal.zeit.zustand cut)).scheduler
        scheduler.worker site.worker = some site.task ∧ ∃ notified, scheduler.phase site.task = .polling notified) ∧
      (ideal.zeit.zustand (commit + 1)).lokal (.faden site.child) = before.lokal (.faden site.child) ∧
      site.published u (ideal.zeit.zustand (commit + 1)) = some (site.publication before)

/-- Relate every successful canonical return to its concrete publication. -/
def AsyncExecutorPollPublicationAussage (u : AsyncExecutorUnit capacity)
    (binding : AsyncPollPublicationBinding u) : Prop :=
  AsyncExecutorCommitRulesAussage u → AsyncExecutorEpochStepsAussage u →
  AsyncPollPublicationSitesAussage u binding →
  ∀ (ideal : I.Lauf u.sourceMachine) (concrete : Maschine.Lauf u.sourceMachine),
    I.Laeufe u.sourceMachine ideal → Maschine.Laeufe u.sourceMachine ideal.umgebung concrete →
    Laufabgleich concrete ideal →
    ∀ tick id worker result task,
      u.readCommit (ideal.zeit.spur tick) = some (id, .returnPoll worker result, .task task) →
      ∃ (site : AsyncPollReturnSite) (take join : Nat),
        site.worker = worker ∧ site.task = task ∧ site.output.result = result ∧
        AsyncPollPublicationAt u binding ideal concrete take join tick site

/-- One checked binding parks and completes the same task in one epoch,
    with a real authority transfer at each join. -/
def AsyncExecutorPollPublicationErfuellbarAussage (u : AsyncExecutorUnit capacity)
    (binding : AsyncPollPublicationBinding u) : Prop :=
  AsyncExecutorCommitRulesAussage u ∧ AsyncExecutorEpochStepsAussage u ∧
  AsyncPollPublicationSitesAussage u binding ∧
  ∃ (ideal : I.Lauf u.sourceMachine) (concrete : Maschine.Lauf u.sourceMachine)
    (pending ready : Nat) (park finish : AsyncPollReturnSite),
    I.Laeufe u.sourceMachine ideal ∧ Maschine.Laeufe u.sourceMachine ideal.umgebung concrete ∧
    Laufabgleich concrete ideal ∧ pending < ready ∧
    (ideal.zeit.zustand pending).epoche = (ideal.zeit.zustand ready).epoche ∧
    park.task = finish.task ∧ park.output.result = .pending ∧ finish.output.result = .ready ∧
    ∀ (tick : Nat) (site : AsyncPollReturnSite), (tick = pending ∧ site = park) ∨
        (tick = ready ∧ site = finish) → ∃ take join,
      AsyncPollReturnCommitAt u ideal tick site ∧
      AsyncPollPublicationAt u binding ideal concrete take join tick site ∧
      let before := ideal.zeit.zustand join
      ∃ g ∈ (site.handoff before).handles (before.lokal (.faden site.child)),
        before.buchung.haelt (.faden site.child) g .freigeben

end Gabbro.Core.Ast.Semantik
