module

public import Core.Ast.Semantik.Runtime.Faden.Async.Return
public import Core.Ast.Declaration.AsyncExecutorLibrary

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

abbrev AsyncPollLibrary := LockFreeEinheit Nat Zelle Int Nat Rahmen PUnit PUnit PUnit Befehl

/-- The decoders supplied by a concrete ownership-bearing executor binding. -/
structure AsyncPollPublicationBinding (U : AsyncPollLibrary) (capacity : Nat) where
  scheduler : U.S → AsyncExecutorState capacity
  operation : U.Arg → AsyncExecutorOp
  reply : U.Ergebnis → AsyncExecutorReply
  owner : Nat → Kontext
  returnSite : U.Id → Option AsyncPollReturnSite
  published : Zustand → Nat → Option AsyncPublishedPoll

/-- A successful publication is preceded by the matching worker claim and
    the owner's real join. Authority and payload agree with the child at
    that cut, and the implementation executes the same join. -/
def AsyncPollPublicationAt (U : AsyncPollLibrary) (binding : AsyncPollPublicationBinding U capacity)
    (ideal : I.Lauf U.einheit) (concrete : Maschine.Lauf U.einheit)
    (take join commit : Nat) (site : AsyncPollReturnSite) : Prop :=
    take < join ∧ join < commit ∧
    site.owner = binding.owner site.task ∧
    asyncExecutorCommitTrace U binding.operation binding.reply ideal take =
      some (.take site.worker, .task site.task) ∧
    let before := ideal.zeit.zustand join
    let after := ideal.zeit.zustand (join + 1)
    ∃ enabled : site.Enabled (binding.scheduler (U.abs before)) before,
      U.einheit.system.kopf before site.owner = some site.instruction ∧
      ideal.zeit.spur join = some (.kontext site.owner (), ⟨[], []⟩) ∧
      concrete.zeit.spur join = some (.kontext site.owner (), ⟨[], []⟩) ∧
      after.buchung = ((site.handoff before).move before (.faden site.child) enabled.joins.authorized).buchung ∧
      after.erzeuger (.faden site.child) = none ∧
      (∀ cut, take < cut → cut ≤ commit → binding.published (ideal.zeit.zustand cut) site.task = none) ∧
      binding.published (ideal.zeit.zustand (commit + 1)) site.task = some (site.publication before)

/-- Each successful B20 poll return publishes the payload of the same
    ended child whose authority its owner acquired at the join. -/
def AsyncExecutorPollPublicationAussage (U : AsyncPollLibrary)
    (binding : AsyncPollPublicationBinding U capacity) : Prop :=
  ∀ (ideal : I.Lauf U.einheit) (concrete : Maschine.Lauf U.einheit),
    I.Laeufe U.einheit ideal → Maschine.Laeufe U.einheit ideal.umgebung concrete →
    Laufabgleich concrete ideal →
    ∀ tick id argument reply worker result task,
      (U.sicht.lesen (ideal.zeit.spur tick)).bind LockFreeTakt.punkt = some (id, argument, reply) →
      binding.operation argument = .returnPoll worker result →
      binding.reply reply = .task task →
      ∃ site take join, binding.returnSite id = some site ∧ site.worker = worker ∧ site.task = task ∧
        site.output.result = result ∧ AsyncPollPublicationAt U binding ideal concrete take join tick site

/-- The binding must exhibit a matched run that parks and finishes the
    same task, transferring real authority at both publications. -/
def AsyncExecutorPollPublicationErfuellbarAussage (U : AsyncPollLibrary)
    (binding : AsyncPollPublicationBinding U capacity) : Prop :=
  ∃ (ideal : I.Lauf U.einheit) (concrete : Maschine.Lauf U.einheit) (pending ready : Nat)
    (park finish : AsyncPollReturnSite),
    I.Laeufe U.einheit ideal ∧ Maschine.Laeufe U.einheit ideal.umgebung concrete ∧
    Laufabgleich concrete ideal ∧ pending < ready ∧ park.task = finish.task ∧
    park.output.result = .pending ∧ finish.output.result = .ready ∧
    ∀ (tick : Nat) (site : AsyncPollReturnSite), (tick = pending ∧ site = park) ∨
        (tick = ready ∧ site = finish) → ∃ take join,
      (∃ id argument reply,
        (U.sicht.lesen (ideal.zeit.spur tick)).bind LockFreeTakt.punkt = some (id, argument, reply) ∧
          binding.returnSite id = some site ∧ binding.operation argument = .returnPoll site.worker site.output.result ∧
          binding.reply reply = .task site.task) ∧
      AsyncPollPublicationAt U binding ideal concrete take join tick site ∧
        let before := ideal.zeit.zustand join
        ∃ g ∈ (site.handoff before).handles (before.lokal (.faden site.child)),
          before.buchung.haelt (.faden site.child) g .freigeben

end Gabbro.Core.Ast.Semantik
