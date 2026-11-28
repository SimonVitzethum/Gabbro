module

public import Core.Ast.LowLevel.Mem.Execution

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher

/-- Resolve the booked byte and require a current local region covering it. The handle must
    occur in that region's backing, including after a split or merge. -/
def guestByteHandle (grants : List Strecke) (s : MemState) (c : Kontext) (byte : Nat) :
    Option Griff := do
  let id := (Nat.unpair byte).1
  let offset := (Nat.unpair byte).2
  let grant ← grants[id]?
  if offset < grant.bis - grant.von ∧ (s.buchung.umfang id)[offset]? = some byte then
    let physical := grant.von + offset
    (s.lokal c).regions.findSome? fun slot => do
      let region ← slot
      if region.extent.enthaelt ⟨physical, physical + 1⟩ ∧ region.live s then
        region.backing.find? (fun handle => handle.objekt == id)
      else none
  else none

/-- The memory graph and the machine's authority check use the same byte identity. -/
def guestMemSetup (grants : List Strecke) : Einrichtung PUnit Nat UInt8 PUnit MemFrame PUnit PUnit :=
  { memSetup with
    speicherObjekt := fun byte => (Nat.unpair byte).1
    speicherGriff := guestByteHandle grants }

/-- Authorization is resolved in the state of the memory action, using the translation and
    the location of the byte within its loader grant. -/
def GuestByteBinding (grants : List Strecke) (s : MemState) (c : Kontext)
    (physical byte : Nat) : Prop :=
  ∃ grant, grants[(Nat.unpair byte).1]? = some grant ∧
    physical = grant.von + (Nat.unpair byte).2 ∧ (guestMemSetup grants).Zugriff s c byte ∧
    grants = (s.lokal c).arrivalRegions

theorem GuestByteBinding.booked {grants s c physical byte}
    (binding : GuestByteBinding grants s c physical byte) :
    (s.buchung.umfang (Nat.unpair byte).1)[(Nat.unpair byte).2]? = some byte := by
  obtain ⟨_, found, _, ⟨_, held, _, _, _⟩, _⟩ := binding
  change guestByteHandle grants s c byte = some _ at held
  simp only [guestByteHandle, found, Option.bind_eq_bind, Option.bind_some] at held
  split at held
  · rename_i ready
    exact ready.2
  · cases held

/-- Fetches and data reads record the value supplied by the RC11 graph. Stores record only
    their write. The address of all three operations comes exclusively from stage two. -/
inductive GuestByteAccess where
  | read (value : UInt8)
  | write (value : UInt8)
  | execute (value : UInt8)

def GuestByteAccess.right : GuestByteAccess → Speicherdienst
  | .read _ => .read
  | .write _ => .write
  | .execute _ => .execute

def GuestByteAccess.label (access : GuestByteAccess) (byte : Nat) : Etikett Nat UInt8 :=
  match access with
  | .read value | .execute value => ⟨.lesen, byte, .na, value, 0⟩
  | .write value => ⟨.schreiben, byte, .na, value, value⟩

def GuestByteAccess.plan (access : GuestByteAccess) (byte : Nat) : Plan :=
  match access with
  | .read _ | .execute _ => { LowLevel.plan with lesen := [access.label byte] }
  | .write value =>
    { LowLevel.plan with fuss := [byte], schreibt := fun _ => true, wert := fun _ => value }

/-- A translated load, store or instruction fetch is a real machine step. The unit cannot
    supply graph locations, larger footprints, or an update of the host frame. -/
def GuestMemoryStep (h : Katalog.Umgebung) (u : VirtUnit) (grants : List Strecke)
    (t : Nat) (s : MemState) (c : Kontext) (core slot : Nat) (config : VirtConfig)
    (address : Nat) (access : GuestByteAccess) (trace : SchrittSpur Nat UInt8)
    (next : MemState) : Prop :=
  ∃ physical generation byte,
    BoundVirtStep h u s c core slot config (.memory address access.right)
      (.translated physical generation) ∧
    GuestByteBinding grants s c physical byte ∧
    FuehrtSchrittAus (guestMemSetup grants) t c s s (access.plan byte) trace next

theorem GuestByteAccess.labels (access : GuestByteAccess) (byte : Nat) :
    let plan := access.plan byte
    plan.lesen ++ schreibEreignisse plan.fuss plan.schreibt plan.modus plan.wert =
      [access.label byte] := by
  cases access <;> rfl

theorem GuestByteAccess.reads (access : GuestByteAccess) (byte : Nat) :
    ∀ label ∈ (access.plan byte).lesen, label.art.liest := by
  cases access <;> simp only [GuestByteAccess.plan, LowLevel.plan, List.mem_singleton,
    List.not_mem_nil, GuestByteAccess.label]
  · rintro label rfl
    trivial
  · intro _ h
    exact False.elim h
  · rintro label rfl
    trivial

theorem GuestByteAccess.executeWith_iff
    {setup : Einrichtung PUnit Nat UInt8 PUnit MemFrame PUnit PUnit} {t s u c}
    {access : GuestByteAccess} {byte trace next} :
    FuehrtSchrittAus setup t c s u (access.plan byte) trace next ↔
      Zustandsrahmen s u ∧ trace.aussen = [] ∧ next = { u with graph := next.graph } ∧
        Speicherfolge s.initial (.kontext c) s.graph [access.label byte] trace.speicher next.graph := by
  have internal : (access.plan byte).aktion = .intern := by cases access <;> rfl
  constructor
  · rintro ⟨frame, _, _, state, action, graph, nextEq⟩
    rw [internal] at action graph
    generalize trace.aussen = events at action graph
    cases action with
    | intern =>
      refine ⟨frame, rfl, nextEq, ?_⟩
      simpa only [Aktion.graphEreignisse, List.nil_append, List.map_nil, List.append_nil,
        GuestByteAccess.labels] using graph
  · rintro ⟨frame, ext, nextEq, graph⟩
    refine ⟨frame, access.reads byte, [], u, ?_, ?_, nextEq⟩
    · rw [internal, ext]
      exact .intern
    · simpa only [internal, ext, Aktion.graphEreignisse, List.nil_append, List.map_nil,
        List.append_nil, GuestByteAccess.labels] using graph

theorem GuestByteAccess.execute_iff {grants t s c} {access : GuestByteAccess} {byte trace next} :
    FuehrtSchrittAus (guestMemSetup grants) t c s s (access.plan byte) trace next ↔
      trace.aussen = [] ∧ next = { s with graph := next.graph } ∧
        Speicherfolge s.initial (.kontext c) s.graph [access.label byte] trace.speicher next.graph := by
  rw [GuestByteAccess.executeWith_iff]
  exact ⟨And.right, fun tail =>
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, tail⟩⟩

theorem guestMemoryStep_exists {h u grants t s c core slot config address generation physical byte}
    (translated : BoundVirtStep h u s c core slot config (.memory address .read)
      (.translated physical generation))
    (binding : GuestByteBinding grants s c physical byte)
    (consistent : s.graph.graph.Konsistent) (complete : s.graph.graph.Vollstaendig) :
    ∃ value trace next, GuestMemoryStep h u grants t s c core slot config address (.read value) trace next := by
  obtain ⟨value, events, graph, memory⟩ := speicherzug_existiert s.initial (.kontext c)
    consistent complete .lesen byte .na 0 (fun h => by cases h)
  refine ⟨value, ⟨events, []⟩, { s with graph := graph }, physical, generation, byte,
    translated, binding, GuestByteAccess.execute_iff.mpr ⟨rfl, rfl, memory⟩⟩

end Gabbro.Core.Ast.LowLevel
