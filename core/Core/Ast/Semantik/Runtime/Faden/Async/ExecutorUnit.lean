module

public import Core.Ast.Declaration.AsyncExecutorProgress
public import Core.Verfeinerung.Abnahme.LockFree
public import Core.Ast.Semantik.Elaborierung
public import Core.Speicher.MoLetzte

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine I Katalog

/-- The executor frame represents the ring, notifications, worker slots and
    the serial number reserved for the next commit. -/
structure AsyncExecutorLocal (capacity : Nat) where
  scheduler : AsyncExecutorState capacity
  nextCommit : Nat

/-- The stored operation tag and argument. The reply and serial use the same
    word written at the commit cell, whose zero value precedes every commit. -/
def AsyncExecutorOp.wordFields : AsyncExecutorOp → Nat × Nat
  | .spawn task => (0, task)
  | .wake task => (1, task)
  | .schedule task => (2, task)
  | .take worker => (3, worker)
  | .returnPoll worker .pending => (4, worker)
  | .returnPoll worker .ready => (5, worker)

def AsyncExecutorOp.ofWordFields : Nat × Nat → Option AsyncExecutorOp
  | (0, task) => some (.spawn task)
  | (1, task) => some (.wake task)
  | (2, task) => some (.schedule task)
  | (3, worker) => some (.take worker)
  | (4, worker) => some (.returnPoll worker .pending)
  | (5, worker) => some (.returnPoll worker .ready)
  | (_, _) => none

def AsyncExecutorReply.wordField : AsyncExecutorReply → Nat
  | .accepted => 0
  | .refused => 1
  | .task taskId => taskId + 2

def AsyncExecutorReply.ofWordField : Nat → AsyncExecutorReply
  | 0 => .accepted
  | 1 => .refused
  | taskId + 2 => .task taskId

def asyncCommitWord (serial : Nat) (op : AsyncExecutorOp) (reply : AsyncExecutorReply) : Nat :=
  let (tag, argument) := op.wordFields
  Nat.pair serial (Nat.pair (Nat.pair tag argument) reply.wordField) + 1

def asyncDecodeCommitWord (word : Int) : Option (Nat × AsyncExecutorOp × AsyncExecutorReply) :=
  match word.toNat with
  | 0 => none
  | payload + 1 => do
    let (serial, fields) := Nat.unpair payload
    let (operation, reply) := Nat.unpair fields
    let op ← AsyncExecutorOp.ofWordFields (Nat.unpair operation)
    return (serial, op, AsyncExecutorReply.ofWordField reply)

theorem asyncDecodeCommitWord_roundtrip (serial : Nat) (op : AsyncExecutorOp) (reply : AsyncExecutorReply) :
    asyncDecodeCommitWord (asyncCommitWord serial op reply) = some (serial, op, reply) := by
  have opRoundtrip : AsyncExecutorOp.ofWordFields op.wordFields = some op := by
    cases op with
    | spawn | wake | schedule | take => rfl
    | returnPoll worker outcome => cases outcome <;> rfl
  have replyRoundtrip : AsyncExecutorReply.ofWordField reply.wordField = reply := by
    cases reply <;> rfl
  rcases fields : op.wordFields with ⟨tag, argument⟩
  have decodedTag : AsyncExecutorOp.ofWordFields (tag, argument) = some op := fields ▸ opRoundtrip
  have natCast (n : Nat) : (n : Int).toNat = n := rfl
  simp only [asyncCommitWord, fields, asyncDecodeCommitWord, natCast, Nat.unpair_pair,
    Prod.fst, Prod.snd, decodedTag, replyRoundtrip, Option.bind_some]
  rfl

def Befehl.isAsyncExecutorUpdate (b : Befehl) : Bool :=
  match b.klasse with
  | .rmw _ => true
  | _ => false

/-- The entry context can also commit from a called function. Collect the
    update forms from the whole elaborated executor source, including callees.
    The commit trace additionally identifies the entry actor and commit cell. -/
def asyncExecutorCommitInstructions (source : Ast.Unit) : List Befehl :=
  (fragment .unit source).code.filter Befehl.isAsyncExecutorUpdate

/-- The source installs the executor at the canonical entry and uses its
    first granted region for the commit and the scheduler storage. -/
structure AsyncExecutorUnit (capacity : Nat) where
  source : Ast.Unit
  platform : Plattform
  hasCommitCode : asyncExecutorCommitInstructions source ≠ []

def AsyncExecutorUnit.program (u : AsyncExecutorUnit capacity) : Fragment :=
  fragment .unit u.source

def AsyncExecutorUnit.executor (_u : AsyncExecutorUnit capacity) : Kontext := eintritt

def AsyncExecutorUnit.commitRegion (_u : AsyncExecutorUnit capacity) : Nat := 0

def AsyncExecutorUnit.commitOffset (_u : AsyncExecutorUnit capacity) : Nat := 0

def AsyncExecutorUnit.commitInstructions (u : AsyncExecutorUnit capacity) : List Befehl :=
  asyncExecutorCommitInstructions u.source

theorem AsyncExecutorUnit.commitInstructions_mem (u : AsyncExecutorUnit capacity) {b : Befehl}
    (h : b ∈ u.commitInstructions) : b ∈ u.program.code :=
  (List.mem_filter.mp h).1

def AsyncExecutorUnit.decode (_u : AsyncExecutorUnit capacity) :=
  asyncDecodeCommitWord

def asyncTaskPhaseOfCell : Nat → AsyncTaskPhase
  | 1 => .waiting
  | 2 => .notified
  | 3 => .queued
  | 4 => .polling false
  | 5 => .polling true
  | 6 => .finished
  | _ => .absent

def asyncExecutorBankSlot (serial offset : Nat) : Nat := 1 + 2 * offset + serial % 2

theorem asyncExecutorBankSlot_ne {left right : Nat} (differentBank : left % 2 ≠ right % 2)
    (l r : Nat) : asyncExecutorBankSlot left l ≠ asyncExecutorBankSlot right r := by
  intro same
  have parity (serial offset : Nat) :
      asyncExecutorBankSlot serial offset % 2 = (1 + serial % 2) % 2 := by
    unfold asyncExecutorBankSlot
    rw [Nat.add_right_comm 1 (2 * offset) (serial % 2), Nat.add_mod (1 + serial % 2) (2 * offset) 2,
      Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  have residue := congrArg (fun n => n % 2) same
  rw [parity left l, parity right r] at residue
  rcases Nat.mod_two_eq_zero_or_one left with l₀ | l₁
  · rcases Nat.mod_two_eq_zero_or_one right with r₀ | r₁
    · exact differentBank (l₀.trans r₀.symm)
    · rw [l₀, r₁] at residue
      change 1 = 0 at residue
      cases residue
  · rcases Nat.mod_two_eq_zero_or_one right with r₀ | r₁
    · rw [l₁, r₀] at residue
      change 0 = 1 at residue
      cases residue
    · exact differentBank (l₁.trans r₁.symm)

def asyncExecutorSnapshot (capacity serial : Nat) (cell : Nat → Nat) : AsyncExecutorLocal capacity :=
  let head := cell 0
  let count := cell 1
  if inRing : head < capacity + 1 then
    if bounded : count ≤ capacity + 1 then
      let ring : AsyncReadyQueue capacity := ⟨⟨head, inRing⟩, count, bounded, fun i => cell (2 + i.val)⟩
      let phase := fun task => asyncTaskPhaseOfCell (cell (capacity + 3 + 2 * task))
      let worker := fun index =>
        match cell (capacity + 4 + 2 * index) with
        | 0 => none
        | task + 1 => some task
      ⟨⟨ring, phase, worker⟩, serial⟩
    else ⟨AsyncExecutorState.start capacity, serial⟩
  else ⟨AsyncExecutorState.start capacity, serial⟩

def AsyncExecutorUnit.nextSerial (u : AsyncExecutorUnit capacity) (word : Int) : Nat :=
  ((u.decode word).map fun (number, _, _) => number + 1).getD 0

noncomputable def AsyncExecutorUnit.memoryCell (u : AsyncExecutorUnit capacity) (s : Zustand)
    (offset : Nat) : Int :=
  s.graph.graph.wertInMo s.initial (.region u.commitRegion offset)

/-- The commit word selects the published bank. Preparation writes in the
    other bank do not change the represented worker, ring or task state. -/
noncomputable def AsyncExecutorUnit.localState (u : AsyncExecutorUnit capacity) (s : Zustand) :
    AsyncExecutorLocal capacity :=
  let serial := u.nextSerial (u.memoryCell s u.commitOffset)
  asyncExecutorSnapshot capacity serial (fun offset => (u.memoryCell s (asyncExecutorBankSlot serial offset)).toNat)

theorem AsyncExecutorUnit.localState_eq_of_published_cells (u : AsyncExecutorUnit capacity)
    (before after : Zustand)
    (word : u.memoryCell before u.commitOffset = u.memoryCell after u.commitOffset)
    (published : ∀ offset,
      let serial := u.nextSerial (u.memoryCell before u.commitOffset)
      u.memoryCell before (asyncExecutorBankSlot serial offset) =
        u.memoryCell after (asyncExecutorBankSlot serial offset)) :
    u.localState before = u.localState after := by
  unfold localState
  let serial := u.nextSerial (u.memoryCell before u.commitOffset)
  have serialEq : u.nextSerial (u.memoryCell after u.commitOffset) = serial := congrArg u.nextSerial word.symm
  rw [serialEq]
  apply congrArg (asyncExecutorSnapshot capacity serial)
  funext offset
  exact congrArg Int.toNat (published offset)

theorem AsyncExecutorUnit.localState_empty (u : AsyncExecutorUnit capacity) (s : Zustand)
    (graph : s.graph = Speicher.Zustand.leer) (initial : ∀ x, s.initial x = 0) :
    u.localState s = ⟨AsyncExecutorState.start capacity, 0⟩ := by
  have zero (x : Zelle) : s.graph.graph.wertInMo s.initial x = 0 := by
    rw [graph, Speicher.Graph.wertInMo_ohneSchreiben, initial]
    intro w _ _
    exact Nat.not_lt_zero _ w.isLt
  simp only [localState, nextSerial, memoryCell, asyncExecutorSnapshot, zero, decode, asyncDecodeCommitWord,
    (show (0 : Int).toNat = 0 from rfl), Option.map_none,
    Option.getD_none, Nat.zero_lt_succ, Nat.zero_le, dif_pos] <;> rfl

def AsyncExecutorUnit.decodeEvent (u : AsyncExecutorUnit capacity) (context : Kontext)
    (event : SpeicherAkteur Zelle × Speicher.Etikett Zelle Int) :
    Option (Nat × AsyncExecutorOp × AsyncExecutorReply) :=
  match event with
  | (.kontext actor, label) =>
    if actor = context ∧ context = u.executor ∧ label.ort = .region u.commitRegion u.commitOffset ∧
        label.art = .rmw ∧ label.modus ≠ .na ∧ label.gelesen ≠ label.geschrieben then
      u.decode label.geschrieben
    else none
  | (.initial _, _) | (.aussen, _) | (.iommu _ _ _, _) => none

def AsyncExecutorUnit.readCommit (u : AsyncExecutorUnit capacity)
    (event : Option (SchrittWahl PUnit × SchrittSpur Zelle Int)) :
    Option (Nat × AsyncExecutorOp × AsyncExecutorReply) :=
  match event with
  | some (.kontext context _, spur) =>
    match spur.speicher.filterMap (u.decodeEvent context) with
    | [commit] => some commit
    | [] | _ :: _ :: _ => none
  | _ => none

theorem AsyncExecutorUnit.readCommit_rmw_label (u : AsyncExecutorUnit capacity) {context choice spur entry}
    (decoded : u.readCommit (some (.kontext context choice, spur)) = some entry) :
    ∃ label, (.kontext context, label) ∈ spur.speicher ∧ label.art = .rmw := by
  have hit : entry ∈ spur.speicher.filterMap (u.decodeEvent context) := by
    change (match spur.speicher.filterMap (u.decodeEvent context) with
      | [commit] => some commit
      | [] | _ :: _ :: _ => none) = some entry at decoded
    generalize selected : spur.speicher.filterMap (u.decodeEvent context) = values at decoded ⊢
    cases values with
    | nil => cases decoded
    | cons first rest =>
      cases rest with
      | nil => cases decoded; exact List.mem_cons_self ..
      | cons second tail => cases decoded
  obtain ⟨⟨actor, label⟩, inSpur, found⟩ := List.mem_filterMap.mp hit
  cases actor with
  | initial | aussen | iommu _ _ _ => cases found
  | kontext actor =>
    by_cases h : actor = context ∧ context = u.executor ∧ label.ort = .region u.commitRegion u.commitOffset ∧
        label.art = .rmw ∧ label.modus ≠ .na ∧ label.gelesen ≠ label.geschrieben
    · rcases h with ⟨rfl, _, _, kind, _⟩
      exact ⟨label, inSpur, kind⟩
    · simp only [decodeEvent, h, if_false] at found <;> cases found

/-- Each decoded point is a complete one-cut operation. The view ignores
    effects without a unique commit update, including private transitions. -/
def AsyncExecutorUnit.sight (u : AsyncExecutorUnit capacity) :
    EffektSicht Zelle Int PUnit (LockFreeTakt Nat AsyncExecutorOp AsyncExecutorReply) where
  lesen event := (u.readCommit event).map fun (id, op, reply) =>
    ⟨some (id, op), some (id, op, reply), some (id, reply)⟩
  leer := rfl
  privat := fun _ _ => rfl

theorem AsyncExecutorUnit.decodedPoint (u : AsyncExecutorUnit capacity) (event) :
    ((u.sight.lesen event).bind LockFreeTakt.punkt) = u.readCommit event := by
  cases cut : u.readCommit event with
  | none => simp only [sight, cut, Option.map_none, Option.bind_none]
  | some commit =>
    obtain ⟨id, op, reply⟩ := commit
    simp only [sight, cut, Option.map_some, Option.bind_some]

theorem AsyncExecutorUnit.crash_not_commit (u : AsyncExecutorUnit capacity) :
    u.readCommit (some (.absturz, absturzSpur)) = none := rfl

def AsyncExecutorUnit.commits (u : AsyncExecutorUnit capacity)
    (trace : Nat → Option (SchrittWahl PUnit × SchrittSpur Zelle Int)) : AsyncExecutorTrace :=
  fun tick => (u.readCommit (trace tick)).map fun (_, op, reply) => (op, reply)

end Gabbro.Core.Ast.Semantik
