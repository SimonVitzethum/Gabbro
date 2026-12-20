module

public import Core.Trusted.Machine

/-
  Catalogue-conformant starts (PERFECT-MODEL §8 step M2): a start the hardware and the loader
  may hand to a program has no cell allocated, no context ended, no event recorded, no nonce or key
  used, no lock held, no answer received or asked, every context running in the domain the start
  declares for it (`dom`, with `startDom` the same), context 0 started and every other context not,
  tickets and lock ranks at their initial values — and the durable region holds whatever a previous
  deployment, a disk from another system or a loader's boot data left there: the contents of the
  declared durable region are free (`durable` there is any function, and `word` there is those
  contents), and every word outside the region is zero. A program therefore may not read its
  durable cell at a start as if it were fresh: it must sanitise, or its declared recovery invariant
  must hold for every such starting contents (`crashConsistentAt` at the first crash quantifies over
  The register contents a context starts with are likewise free in value (`AdmissibleCtl`;
  see there).
  region with durable contents `img`; `AdmissibleStart s` is exactly `s = State.at s.dom
  s.durRegion s.durable` (`admissibleStart_iff` in the proofs), and the empty start `State.empty`
  is the one with zero contents, so the predicate is satisfiable at every declaration and not
  The model's own starts are admissible (`CodeModel.start` in `Goal.Legs2` is the empty start;
  `GabbroGoal` quantifies over every admissible start, see `Goal.Statement`).
  That the image a start runs is intact is not part of this predicate (row 18, `Goal.Legs`). A loader is
  judged independently of its own success: `LoaderOkFree` (every
  declared start, durable contents and all, delivered as `State.at` of exactly those contents)
  states what a loading function owes; `canonicalLoaderFree` delivers it (the empty-start loader
  `LoaderOk`/`canonicalLoader` stand with their proofs in `Proofs.Platform.Start`), and `GabbroGoal`
  names the free loader, so admissibility
  A loader that rewrites the durable contents or drops a declared region is caught by `LoaderOkFree`.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A catalogue-conformant start: the empty start at its declared domains and durable region. -/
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
  s.devCache = [] ∧ s.devPending = [] ∧ s.capCtxs = []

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

end Gabbro.Core.Ref
