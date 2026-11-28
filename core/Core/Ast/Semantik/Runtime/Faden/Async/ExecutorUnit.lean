module

public import Core.Ast.Semantik.Runtime.Faden.Async.Publication

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine I Katalog

/-- The executor frame represents the ring, notifications, worker slots and
    the serial number reserved for the next commit. -/
structure AsyncExecutorLocal (capacity : Nat) where
  scheduler : AsyncExecutorState capacity
  nextCommit : Nat

/-- Interpret the executor's ordinary Gabbro instructions. The owner frame
    provides the object abstraction. An atomic update of the declared commit
    cell publishes a word encoding the serial number, operation and reply.
    The commit instructions belong to the same code. -/
structure AsyncExecutorUnit (capacity : Nat) where
  program : Fragment
  platform : Plattform
  executor : Kontext
  commitRegion : Nat
  commitOffset : Nat
  commitInstructions : List Befehl
  readLocal : Rahmen → AsyncExecutorLocal capacity
  decode : Int → Option (Nat × AsyncExecutorOp × AsyncExecutorReply)

def AsyncExecutorUnit.localState (u : AsyncExecutorUnit capacity) (s : Zustand) :
    AsyncExecutorLocal capacity :=
  u.readLocal (s.lokal u.executor)

/-- A volatile executor uses the approved platform rows without persistence.
    A persistent implementation would have to retain the object and its
    history across recovery to satisfy the same abstraction duty. -/
def AsyncExecutorUnit.machine (u : AsyncExecutorUnit capacity) : Einheit :=
  let E := u.program.einheit u.platform
  { E with katalog := { E.katalog with zeilen := E.katalog.zeilen.filter (· != .persistence) } }

def AsyncExecutorUnit.decodeEvent (u : AsyncExecutorUnit capacity) (context : Kontext)
    (event : SpeicherAkteur Zelle × Speicher.Etikett Zelle Int) :
    Option (Nat × AsyncExecutorOp × AsyncExecutorReply) :=
  match event with
  | (.kontext actor, label) =>
    if actor = context ∧ label.ort = .region u.commitRegion u.commitOffset ∧
        label.art = .rmw ∧ label.modus ≠ .na ∧ label.gelesen ≠ label.geschrieben then
      u.decode label.geschrieben
    else none
  | (.initial _, _) | (.aussen, _) => none

def AsyncExecutorUnit.readCommit (u : AsyncExecutorUnit capacity)
    (event : Option (SchrittWahl PUnit × SchrittSpur Zelle Int)) :
    Option (Nat × AsyncExecutorOp × AsyncExecutorReply) :=
  match event with
  | some (.kontext context _, spur) =>
    match spur.speicher.filterMap (u.decodeEvent context) with
    | [commit] => some commit
    | [] | _ :: _ :: _ => none
  | _ => none

/-- Each decoded point is a complete one-cut operation. The view ignores
    effects without a unique commit update, including private transitions. -/
def AsyncExecutorUnit.sight (u : AsyncExecutorUnit capacity) :
    EffektSicht Zelle Int PUnit (LockFreeTakt Nat AsyncExecutorOp AsyncExecutorReply) where
  lesen event := (u.readCommit event).map fun (id, op, reply) =>
    ⟨some (id, op), some (id, op, reply), some (id, reply)⟩
  leer := rfl
  privat := fun _ _ => rfl

def AsyncExecutorUnit.library (u : AsyncExecutorUnit capacity) : AsyncPollLibrary where
  einheit := u.machine
  Id := Nat
  Arg := AsyncExecutorOp
  Ergebnis := AsyncExecutorReply
  S := AsyncExecutorState capacity
  mitglied b := b ∈ u.commitInstructions
  sicht := u.sight
  abs s := (u.localState s).scheduler
  start := AsyncExecutorState.start capacity
  spezifikation before op reply after := before.step op = (reply, after)

def AsyncExecutorUnit.commits (u : AsyncExecutorUnit capacity)
    (trace : Nat → Option (SchrittWahl PUnit × SchrittSpur Zelle Int)) : AsyncExecutorTrace :=
  fun tick => (u.readCommit (trace tick)).map fun (_, op, reply) => (op, reply)

end Gabbro.Core.Ast.Semantik
