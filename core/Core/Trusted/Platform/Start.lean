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
  exactly those contents). The register contents a context starts with are likewise free in value
  (`AdmissibleCtl`: at its entry address, number and handle registers holding any word or handle,
  the label bookkeeping canonical, no answer taken); a program that reads a register before writing
  it reads loader-chosen contents. `State.at dom dur img` is the start at the declared domains and
  region with durable contents `img`; `AdmissibleStart s` is exactly `s = State.at s.dom
  s.durRegion s.durable` (`admissibleStart_iff` in the proofs), and the empty start `State.empty`
  is the one with zero contents, so the predicate is satisfiable at every declaration and not
  stronger than any declared start. The model's own starts are admissible: `CodeModel.start` is
  `State.empty` of the text's declared domains and durable region by definition (`Goal.Legs2`), and
  the goal quantifies its A legs over every admissible start at the text's declared domains and
  region (`GabbroGoal`), so the empty start is one legal start among them, not the only one. That
  the image a start runs is intact is not part of this predicate: it is the platform assumption the
  goal makes (`Hw.imageIntact` in `Platform.Hardware`, row 18), listed with the named assumptions
  in `Goal.Legs`. A loader is judged independently of its own success: `LoaderOk` (the empty start
  at zero contents) and `LoaderOkFree` (every declared start, durable contents and all, delivered
  as `State.at` of exactly those contents) state what a loading function owes; `canonicalLoader`
  and `canonicalLoaderFree` deliver it, and `GabbroGoal` names the free loader, so admissibility
  of a start never rests on the model's own `M.start` alone. A loader that rewrites the durable
  contents, drops a declared region or hands over a register file that is not at the context's
  entry is caught by these predicates, and a loader failure at an admissible start stays in scope.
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
  s.devCache = [] ∧ s.devPending = []

def State.at (dom : Ctx → Domain) (dur : Option (Nat × Nat)) (img : Loc → Nat) : State :=
  { State.empty dom dur with
    durable := fun l => if (State.empty dom dur).inDurable l then img l else 0,
    word := fun l => if (State.empty dom dur).inDurable l then img l else 0 }

/-- The controls a loader may hand over at a start: every context at its entry address, its number
    and handle registers holding any word or handle a loader or firmware may have left there, and
    the label and message bookkeeping canonical (no answer taken yet, no branch label open, no
    release value held): a label is tracked by the program's own instructions, never invented by a
    loader, while a register value is exactly what boot code leaves behind. -/
def AdmissibleCtl (code : Code) (ctl : Ctx → Ctl) : Prop :=
  ∀ c, (ctl c).pc = code.entry c ∧ (∀ r, (ctl c).lab r = 0 ∧ (ctl c).capLab r = 0 ∧
    (ctl c).msgLab r = 0 ∧ (ctl c).rel r = false ∧ (ctl c).msg r = none ∧ (ctl c).taken r = 0) ∧
    (ctl c).ctl = []

/-- The loader row of the catalogue: a loading function from a boot input (the declared
    domains and durable region) to a start, or failure, that drops no legal boot input —
    every declared start is delivered as the empty start at exactly its declared domains and
    durable region. The quantification is over all typed boot inputs; the text-declared ones
    (the `Decl.TextWords` readers) are among them. The skeleton's boot input is only
    (domains, durable region): start assignment and initial outside state (PERFECT-MODEL §2)
    enter with the `E`/`H` parameters. -/
def LoaderOk (load : (Ctx → Domain) → Option (Nat × Nat) → Option State) : Prop :=
  ∀ dom dur, load dom dur = some (State.empty dom dur)

/-- The loader that hands the declared start over unchanged. -/
def canonicalLoader (dom : Ctx → Domain) (dur : Option (Nat × Nat)) : Option State :=
  some (State.empty dom dur)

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
