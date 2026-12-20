module

public import Core.Trusted.Machine
public import Core.Trusted.Code

/-
  Catalogue-conformant starts (PERFECT-MODEL §8 step M2): a start the hardware and the loader
  may hand to a program has no cell allocated, no context ended, no event recorded, no nonce or key
  used, no lock held, no answer received or asked, every context running in the domain the start
  declares for it (`dom`, with `startDom` the same), context 0 started and every other context not,
  tickets and lock ranks at their initial values — and the durable region holds whatever a previous
  deployment, a disk from another system or a loader's boot data left there: the contents of the
  declared durable region are free (`durable` there is any function, and `word` there is those
  contents), and every word outside the region is zero. A program therefore may not read its
  durable cell at a start as if it were fresh: a first allocation of the region zeroes its words
  (no earlier cell there keeps them, `State.keeps`), and its declared recovery invariant must hold
  for every such starting contents (`crashConsistentAt` at the first crash quantifies over exactly
  those contents, sanitising in code cannot precede a crash at the first step). The register
  contents a context starts with are likewise free in value at the top label
  (`AdmissibleCtl`: at its entry address, number and handle registers holding any word or handle
  below `2 ^ 64`, no answer taken); a program that reads a register before writing it reads
  loader-chosen contents at that label. No register is handed over at a declared public label:
  there is no text form or catalogue row for a public entry parameter, so a boot argument must
  arrive by a declared answer or by memory under declared labels. `State.at dom dur img` is the start at the declared domains and
  region with durable contents `img`; `AdmissibleStart s` is exactly `s = State.at s.dom
  s.durRegion s.durable` (`admissibleStart_iff` in the proofs), and the empty start `State.empty`
  is the one with zero contents, so the predicate is satisfiable at every declaration and not
  stronger than any declared start. The model's own starts are admissible: `CodeModel.start` is
  `State.empty` of the text's declared domains and durable region by definition (`Goal.Legs2`), and
  the goal quantifies its A legs over every admissible start at the text's declared domains and
  region (`GabbroGoal`), so the empty start is one legal start among them, not the only one. That
  the image a start runs is the elaborated image, delivered exactly and kept intact afterwards, is not
  part of this predicate and is not bound by `LoaderOkFree` (which judges only the state handed over):
  it is the platform duty the goal names (`Hw.imageIntact` in `Platform.Hardware`, row 18 — RX/W^X
  pages, IOMMU protection of the image region, ECC over code and metadata, the loader delivering exactly
  the elaborated image), selected by every accepted text and listed with the named assumptions in
  `Goal.Legs`; the machines fetch from the code table, separate from the data memory, in every run. A
  loader is judged independently of its own success: `LoaderOk` (the empty start
  at zero contents) and `LoaderOkFree` (every declared start, durable contents and all, delivered
  as `State.at` of exactly those contents) state what a loading function owes for the reference
  state; `LoaderOkFreeCtl` judges a loader handing over state and entry controls together, and
  `canonicalLoaderFreeCtl` delivers it. The loader is a field of the model (`CodeModel.loadFree`),
  and `GabbroGoal` judges that field, so a model whose loader rewrites the durable contents, drops
  a declared region or hands over registers with any label but the top one fails its own loader
  conjunct; admissibility of a start in the legs is a hypothesis on every handover, named there,
  not a consequence of the canonical loader. A loader failure at an admissible start stays in scope.
-/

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
  s.devCache = [] ∧ s.devPending = [] ∧ s.capCtxs = []

def State.at (dom : Ctx → Domain) (dur : Option (Nat × Nat)) (img : Loc → Nat) : State :=
  { State.empty dom dur with
    durable := fun l => if (State.empty dom dur).inDurable l then img l else 0,
    word := fun l => if (State.empty dom dur).inDurable l then img l else 0 }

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
