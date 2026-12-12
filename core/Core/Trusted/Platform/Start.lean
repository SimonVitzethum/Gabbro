module

public import Core.Trusted.Machine
public import Core.Trusted.Goal.Legs2

/-
  Catalogue-conformant starts (PERFECT-MODEL §8 step M2): a start the hardware and the loader
  may hand to a program is the empty start — no cell allocated, no word written, no context
  ended, no event recorded, no nonce or key used, no lock held, no answer received or asked,
  every context running in the domain the start declares for it (`dom`, with `startDom` the
  same), context 0 started and every other context not, tickets and lock ranks at their
  initial values, and the durable region exactly the one declared — with the declared domains
  and the declared durable region themselves free. `AdmissibleStart` states this field by
  field over `State`; `admissibleStart_iff` proves it is exactly `State.empty s.dom
  s.durRegion`, and `admissibleStart_empty` that every declared start is admissible, so the
  predicate is neither vacuous nor stronger than the empty start. The model's own starts are
  admissible: `CodeModel.start` is `State.empty` of the text's declared domains and durable
  region by definition (`Goal.Legs2`). That the image a start runs is intact is not part of
  this predicate: it is the platform assumption the goal makes (`Hw.faults` in
  `Platform.Hardware`), listed with the named assumptions in `Goal.Legs`. The skeleton's
  `AdmissibleStart` takes no program or environment argument: a start is the empty start at
  its declared domains and durable region whatever runs from it; the `E`/`H` parameters of the
  goal statement's starts enter with the model `M₀`. It is defined independently of loader
  success, and the loader row of the catalogue states the other half: a loading function that
  drops no legal boot input — every declared start is delivered as the empty start at exactly
  its declared domains and durable region. A loader that drops one is caught by the row, and a
  loader failure at an admissible start stays in scope (`LoaderOk.delivers`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A catalogue-conformant start: the empty start at its declared domains and durable region. -/
def AdmissibleStart (s : State) : Prop :=
  s.cells = (fun _ => none) ∧ s.word = (fun _ => 0) ∧ s.held = (fun _ => []) ∧
  s.ended = (fun _ => false) ∧ s.events = [] ∧ s.answered = [] ∧ s.elapsed = (fun _ => 0) ∧
  s.noncesSeen = [] ∧ s.keysUsed = [] ∧ s.keysOnce = [] ∧ s.locks = (fun _ => none) ∧
  s.asked = [] ∧ s.marked = [] ∧ s.durable = (fun _ => 0) ∧ s.dirty = [] ∧ s.received = [] ∧
  s.prompted = [] ∧ s.askedBy = [] ∧ s.lockRank = (fun _ => none) ∧ s.secretWrites = [] ∧
  s.written = [] ∧ s.started = (fun c => decide (c = 0)) ∧ s.acquiredAt = (fun _ => 0) ∧
  s.acquiredDom = (fun _ => 0) ∧ s.sharedCells = [] ∧ s.startDom = s.dom ∧
  s.nextTicket = (fun _ => 0) ∧ s.serving = (fun _ => 0) ∧ s.ticket = (fun _ _ => none) ∧
  s.bypass = [] ∧ s.sinceStart = [] ∧ s.revoked = [] ∧ s.creator = (fun _ _ => 0) ∧
  s.spawner = (fun _ => none) ∧ s.forced = []

/-- A start is catalogue-conformant exactly when it is the empty start at its declared domains
    and durable region. -/
theorem admissibleStart_iff (s : State) :
    AdmissibleStart s ↔ s = State.empty s.dom s.durRegion := by
  constructor
  · intro h
    obtain ⟨hcells, hword, hheld, hended, hevents, hanswered, helapsed, hnonces, hkeysUsed,
      hkeysOnce, hlocks, hasked, hmarked, hdurable, hdirty, hreceived, hprompted, haskedBy,
      hlockRank, hsecret, hwritten, hstarted, hacquiredAt, hacquiredDom, hshared, hstartDom,
      hnextTicket, hserving, hticket, hbypass, hsince, hrevoked, hcreator, hspawner,
      hforced⟩ := h
    cases s
    simp only [State.empty, State.mk.injEq]
    exact ⟨hcells, hword, hheld, trivial, hended, hevents, hanswered, helapsed, hnonces, hkeysUsed,
      hkeysOnce, hlocks, hasked, hmarked, hdurable, hdirty, hreceived, hprompted, haskedBy,
      hlockRank, hsecret, hwritten, hstarted, hacquiredAt, hacquiredDom, hshared, hstartDom,
      hnextTicket, hserving, hticket, hbypass, hsince, hrevoked, hcreator, hspawner, hforced,
      trivial⟩
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every declared empty start is catalogue-conformant. -/
theorem admissibleStart_empty (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    AdmissibleStart (State.empty dom dur) :=
  (admissibleStart_iff _).mpr rfl

/-- A catalogue-conformant start exists (for every declaration of domains and durable region). -/
theorem admissibleStart_satisfiable (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    ∃ s : State, AdmissibleStart s :=
  ⟨State.empty dom dur, admissibleStart_empty dom dur⟩

/-- The loader row of the catalogue: a loading function from a boot input (the declared
    domains and durable region) to a start, or failure, that drops no legal boot input —
    every declared start is delivered as the empty start at exactly its declared domains and
    durable region. The quantification is over all typed boot inputs; the text-declared ones
    (the `Decl.TextWords` readers) are among them. -/
def LoaderOk (load : (Ctx → Domain) → Option (Nat × Nat) → Option State) : Prop :=
  ∀ dom dur, load dom dur = some (State.empty dom dur)

/-- The loader that hands the declared start over unchanged. -/
def canonicalLoader (dom : Ctx → Domain) (dur : Option (Nat × Nat)) : Option State :=
  some (State.empty dom dur)

/-- Every declared start is delivered by a loader that drops nothing, as an admissible start. -/
theorem LoaderOk.delivers {load : (Ctx → Domain) → Option (Nat × Nat) → Option State}
    (h : LoaderOk load) (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    ∃ s, load dom dur = some s ∧ AdmissibleStart s :=
  ⟨State.empty dom dur, h dom dur, admissibleStart_empty dom dur⟩

/-- The loader row holds: the canonical loader drops no declared start. -/
theorem canonicalLoader_ok : LoaderOk canonicalLoader :=
  fun dom dur => rfl

/-- The model's own start of every program is catalogue-conformant: `CodeModel.start` is
    `State.empty` of the text's declared domains and durable region by definition. -/
theorem admissibleStart_codeModel_start (M : Gabbro.Core.Goal.CodeModel) (p : String) :
    AdmissibleStart (Gabbro.Core.Goal.CodeModel.start M p) :=
  admissibleStart_empty _ _

end Gabbro.Core.Ref
