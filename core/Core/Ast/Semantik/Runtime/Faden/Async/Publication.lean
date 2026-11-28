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

/-- The binding supplies the source and its return table. The return lookup
    reads the commit's actual executor frame, since an ordinal can refer to
    different workers in different executions. Commit decoding belongs to
    the executor unit. -/
structure AsyncPollPublicationBinding (u : AsyncExecutorUnit capacity) where
  source : Ast.Unit
  owner : Nat → Kontext
  returnSite : Rahmen → Nat → Option AsyncPollReturnSite
  published : Rahmen → Nat → Option AsyncPublishedPoll

def AsyncPollPublicationBinding.siteAt {u : AsyncExecutorUnit capacity}
    (binding : AsyncPollPublicationBinding u) (s : Zustand) (id : Nat) : Option AsyncPollReturnSite :=
  binding.returnSite (s.lokal u.executor) id

def AsyncPollPublicationBinding.payloadAt {u : AsyncExecutorUnit capacity}
    (binding : AsyncPollPublicationBinding u) (s : Zustand) (task : Nat) : Option AsyncPublishedPoll :=
  binding.published (s.lokal u.executor) task

/-- The elaborated source passes call and ownership checking. Every successful
    return commit selects a declared join instruction for its actual task,
    worker and outcome. The same instruction must later be shown to execute. -/
def AsyncPollPublicationSitesAussage (u : AsyncExecutorUnit capacity)
    (binding : AsyncPollPublicationBinding u) : Prop :=
  u.program = fragment .unit binding.source ∧
    binding.source.2.checkCalls = true ∧ binding.source.2.checkFutureOwnership = true ∧
    ∀ (ideal : I.Lauf u.machine), I.Laeufe u.machine ideal → ∀ tick id worker result task,
      u.readCommit (ideal.zeit.spur tick) = some (id, .returnPoll worker result, .task task) →
      ∃ site, binding.siteAt (ideal.zeit.zustand tick) id = some site ∧
        site.instruction ∈ u.program.code ∧ site.owner = binding.owner task ∧
        site.worker = worker ∧ site.task = task ∧ site.output.result = result

/-- The site lookup and the actual atomic update identify the same return. -/
def AsyncPollReturnCommitAt (u : AsyncExecutorUnit capacity) (binding : AsyncPollPublicationBinding u)
    (ideal : I.Lauf u.machine) (commit : Nat) (site : AsyncPollReturnSite) : Prop :=
  ∃ id, u.readCommit (ideal.zeit.spur commit) =
      some (id, .returnPoll site.worker site.output.result, .task site.task) ∧
    binding.siteAt (ideal.zeit.zustand commit) id = some site

/-- A successful publication is preceded by the matching worker claim and
    the owner's real join. Authority and payload agree with the child at
    that cut, and the implementation executes the same join. -/
def AsyncPollPublicationAt (u : AsyncExecutorUnit capacity) (binding : AsyncPollPublicationBinding u)
    (ideal : I.Lauf u.machine) (concrete : Maschine.Lauf u.machine)
    (take join commit : Nat) (site : AsyncPollReturnSite) : Prop :=
  take < join ∧ join < commit ∧
    site.owner = binding.owner site.task ∧
    u.commits ideal.zeit.spur take = some (.take site.worker, .task site.task) ∧
    let before := ideal.zeit.zustand join
    let after := ideal.zeit.zustand (join + 1)
    ∃ enabled : site.Enabled (u.localState before).scheduler before,
      u.machine.system.kopf before site.owner = some site.instruction ∧
      ideal.zeit.spur join = some (.kontext site.owner (), ⟨[], []⟩) ∧
      concrete.zeit.spur join = some (.kontext site.owner (), ⟨[], []⟩) ∧
      after.buchung = ((site.handoff before).move before (.faden site.child) enabled.joins.authorized).buchung ∧
      after.erzeuger (.faden site.child) = none ∧
      (∀ cut, take < cut → cut ≤ commit → binding.payloadAt (ideal.zeit.zustand cut) site.task = none) ∧
      binding.payloadAt (ideal.zeit.zustand (commit + 1)) site.task = some (site.publication before)

theorem AsyncExecutorUnit.crash_not_commit (u : AsyncExecutorUnit capacity) :
    u.readCommit (some (.absturz, absturzSpur)) = none := rfl

theorem AsyncExecutorUnit.noCrash (u : AsyncExecutorUnit capacity) (hw : Katalog.HwLauf)
    (tick : Nat) : ¬ AbsturzAngeboten u.machine.katalog hw tick :=
  fun crash => u.catalogue.2 crash.1

theorem AsyncExecutorUnit.returnEffectMatches (u : AsyncExecutorUnit capacity)
    {ideal : I.Lauf u.machine} {concrete : Maschine.Lauf u.machine}
    (matched : Laufabgleich concrete ideal) (tick : Nat) :
    u.readCommit (concrete.zeit.spur tick) = u.readCommit (ideal.zeit.spur tick) := by
  rw [← u.decodedPoint, ← u.decodedPoint, matched.effekte u.sight tick]

/-- Each successful return of the certified executor publishes the payload
    of the same ended child whose authority its owner acquired at the join.
    Runs use the selected volatile catalogue and the family commit rules. -/
def AsyncExecutorPollPublicationAussage (u : AsyncExecutorUnit capacity)
    (binding : AsyncPollPublicationBinding u) : Prop :=
  AsyncExecutorCommitRulesAussage u → AsyncExecutorCommitStepsAussage u →
  AsyncPollPublicationSitesAussage u binding →
  ∀ (ideal : I.Lauf u.machine) (concrete : Maschine.Lauf u.machine),
    I.Laeufe u.machine ideal → Maschine.Laeufe u.machine ideal.umgebung concrete →
    Laufabgleich concrete ideal →
    ∀ tick id worker result task,
      u.readCommit (ideal.zeit.spur tick) = some (id, .returnPoll worker result, .task task) →
      ∃ site take join, binding.siteAt (ideal.zeit.zustand tick) id = some site ∧
        site.worker = worker ∧ site.task = task ∧ site.output.result = result ∧
        AsyncPollPublicationAt u binding ideal concrete take join tick site

/-- The same certified binding parks and finishes one task in a matched
    execution, transferring real authority at both publications. -/
def AsyncExecutorPollPublicationErfuellbarAussage (u : AsyncExecutorUnit capacity)
    (binding : AsyncPollPublicationBinding u) : Prop :=
  AsyncExecutorCommitRulesAussage u ∧ AsyncExecutorCommitStepsAussage u ∧
  AsyncPollPublicationSitesAussage u binding ∧
  ∃ (ideal : I.Lauf u.machine) (concrete : Maschine.Lauf u.machine) (pending ready : Nat)
    (park finish : AsyncPollReturnSite),
    I.Laeufe u.machine ideal ∧ Maschine.Laeufe u.machine ideal.umgebung concrete ∧
    Laufabgleich concrete ideal ∧ pending < ready ∧ park.task = finish.task ∧
    park.output.result = .pending ∧ finish.output.result = .ready ∧
    ∀ (tick : Nat) (site : AsyncPollReturnSite), (tick = pending ∧ site = park) ∨
        (tick = ready ∧ site = finish) → ∃ take join,
      AsyncPollReturnCommitAt u binding ideal tick site ∧
      AsyncPollPublicationAt u binding ideal concrete take join tick site ∧
        let before := ideal.zeit.zustand join
        ∃ g ∈ (site.handoff before).handles (before.lokal (.faden site.child)),
          before.buchung.haelt (.faden site.child) g .freigeben

end Gabbro.Core.Ast.Semantik
