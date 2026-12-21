module

public import Core.Trusted.Machine
public import Core.Trusted.Code

/-
  Catalogue-conformant starts (PERFECT-MODEL §8 step M2): no cell allocated, no context ended, no event
  recorded, no nonce/key used, no lock held, no answer received/asked; every context runs in its declared
  domain, context 0 started and others not; tickets/ranks initial. Durable-region contents are free
  (previous deployment, foreign disk, loader data); words outside the region are zero — a program may not
  read its durable cell at a start as fresh (first allocation zeroes it; recovery must hold for every
  starting contents). Starting register contents are free at the top label (`AdmissibleCtl`/`Ctl`:
  entry address, any word/handle in registers at top label, `taken`/`owed` initial). -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A catalogue-conformant start: a start state at its declared domains and durable region, with
    the durable contents free there and zero elsewhere (`State.at` of its own durable contents). -/
def AdmissibleStart (s : State) : Prop :=
  s.cells = (fun _ => none) ∧
  s.word = (fun l => if s.inDurable l then s.durable l else 0) ∧ s.held = (fun _ => []) ∧
  s.ended = (fun _ => false) ∧ s.events = [] ∧ s.elapsed = (fun _ => 0) ∧
  s.noncesSeen = [] ∧ s.keysUsed = [] ∧ s.keysOnce = [] ∧ s.locks = (fun _ => none) ∧
  s.asked = [] ∧ s.marked = [] ∧
  s.durable = (fun l => if s.inDurable l then s.durable l else 0) ∧ s.dirty = [] ∧ s.received = [] ∧
  s.prompted = [] ∧ s.askedBy = [] ∧ s.lockRank = (fun _ => none) ∧ s.secretWrites = [] ∧
  s.written = [] ∧ s.started = (fun c => decide (c = 0)) ∧ s.acquiredAt = (fun _ => 0) ∧
  s.acquiredDom = (fun _ => 0) ∧ s.sharedCells = [] ∧ s.startDom = s.dom ∧
  s.nextTicket = (fun _ => 0) ∧ s.serving = (fun _ => 0) ∧ s.ticket = (fun _ _ => none) ∧
  s.bypass = [] ∧ s.sinceStart = [] ∧ s.revoked = [] ∧ s.creator = (fun _ _ => 0) ∧
  s.spawner = (fun _ => none) ∧ s.forced = [] ∧ s.shapeLab = 0 ∧ s.archElapsed = (fun _ => 0) ∧
  s.devCache = [] ∧ s.devPending = [] ∧ s.copies = [] ∧ s.physSeen = [] ∧ s.capCtxs = [] ∧
    s.freshFree = [] ∧ s.aliases = [] ∧ s.regOf = (fun _ _ => (0, 0))

def State.at (dom : Ctx → Domain) (dur : Option (Nat × Nat)) (img : Loc → Nat) : State :=
  { State.empty dom dur with
    durable := fun l => if (State.empty dom dur).inDurable l then img l else 0,
    word := fun l => if (State.empty dom dur).inDurable l then img l else 0 }

/-- The free loader row: a loading function from a boot input (the declared domains, the declared
    durable region and the durable contents found there) to a start, or failure, that drops no
    legal boot input — every such input is delivered as the start at exactly its declared domains
    and region with exactly its contents. The canonical such loader rewrites nothing. -/
def LoaderOkFree (load : (Ctx → Domain) → Option (Nat × Nat) → (Loc → Nat) → Option State) : Prop :=
  ∀ dom dur img, load dom dur img = some (State.at dom dur img)

/-- The loader that hands every declared start over with its durable contents unchanged. -/
def canonicalLoaderFree (dom : Ctx → Domain) (dur : Option (Nat × Nat)) (img : Loc → Nat) :
    Option State :=
  some (State.at dom dur img)

/-- The free loader row for state and controls together: a loading function from a code and a boot
    input (the declared domains, the declared durable region and the durable contents found there)
    to a start state and entry controls, or failure, that drops no legal boot input — every such
    input is delivered as the start at exactly its declared domains and region with exactly its
    contents, and the controls `Ctl.freeInit` of that code (entry address, top labels). -/
def LoaderOkFreeCtl (load : Code → (Ctx → Domain) → Option (Nat × Nat) → (Loc → Nat) →
    Option (State × (Ctx → Ctl))) : Prop :=
  ∀ code dom dur img, load code dom dur img = some (State.at dom dur img, Ctl.freeInit code)

/-- The loader that hands every declared start over with its contents unchanged and the free entry
    controls of its code. -/
def canonicalLoaderFreeCtl (code : Code) (dom : Ctx → Domain) (dur : Option (Nat × Nat))
    (img : Loc → Nat) : Option (State × (Ctx → Ctl)) :=
  some (State.at dom dur img, Ctl.freeInit code)

end Gabbro.Core.Ref
