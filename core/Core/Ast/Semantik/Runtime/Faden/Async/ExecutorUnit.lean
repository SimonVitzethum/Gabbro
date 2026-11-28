module

public import Core.Ast.Declaration.AsyncExecutorLibrary
public import Core.Ast.Semantik.Elaborierung
public import Core.Ast.Semantik.Runtime.Klasse.Pflichten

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

theorem AsyncExecutorUnit.catalogue (u : AsyncExecutorUnit capacity) :
    KatalogWohlgeformt u.machine.katalog ∧ ¬ u.machine.katalog.enthaelt .persistence := by
  obtain ⟨unique, required, allowed, rows⟩ := u.platform.katalog_wohlgeformt
  refine ⟨⟨List.filter_sublist.nodup unique, ?_, ?_, rows⟩, ?_⟩
  · intro row base
    have volatile : row ≠ .persistence := by
      intro equal
      subst row
      simp only [ZielZeilen, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false] at base
    exact List.mem_filter.mpr ⟨required base, bne_iff_ne.mpr volatile⟩
  · intro row selected
    exact allowed (List.mem_filter.mp selected).1
  · intro selected
    exact (bne_iff_ne.mp (List.mem_filter.mp selected).2) rfl

theorem AsyncExecutorUnit.regelSimulation (u : AsyncExecutorUnit capacity) (b : Befehl) :
    RegelSimulation u.machine b :=
  ⟨RegelSimSchritt.aus_gleicher_regel rfl (fun _ _ _ _ _ same => same),
    RegelStotterSchranke.null rfl⟩

theorem AsyncExecutorUnit.simulation (u : AsyncExecutorUnit capacity) :
    SimPflichten u.machine := by
  refine SimBasisPflichten.mit_formen ?_ u.regelSimulation
  apply SimBasisPflichten.aus_gleichen_regeln rfl
  · intro h start hardware admitted
    have image : bild.gueltig h.ziel := hardware.ziel.symm ▸ admitted.1
    have loaded := hardware.lader bild image
    have entry : (h.lade bild).starts 0 = some 0 := lader_start loaded 0
    have byte : (h.lade bild).bytes 0 = some 0 := (loaded.2.1 0 0 rfl).2
    change laden u.program.eingang u.program.eintritte u.program.speicher u.platform start
      (h.lade bild) = _
    rw [laden_offen, ite_eq_left ⟨entry, byte⟩]
    rfl
  · exact fun _ _ _ _ _ _ same => same
  · intro b c s w p next step
    exact (klassenSim b.klasse Befehl u.machine b
      (b.form.mitStapelgrenze none) rfl ⟨rfl, rfl, rfl⟩ rfl rfl).2 c s next w p step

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

def AsyncExecutorUnit.library (u : AsyncExecutorUnit capacity) :
    LockFreeEinheit Nat Zelle Int Nat Rahmen PUnit PUnit PUnit Befehl where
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
