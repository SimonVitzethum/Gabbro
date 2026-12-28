module

public import Core.Trusted.Properties
public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmptyStatement

/- Standard textbook formulations of the guarantees of `Ref` (PERFECT-MODEL §2.7) and the proved implications from the
pinned definitions in `Properties`. Each
   formulation below is written over the run itself, independently of `memorySafeAt`; `textbook_satisfiable` (module
   `Proofs/Ref/TextbookSatisfiable`) shows that
   they hold together on a non-trivial run. This file holds definitions and statements only; the proofs live in
   `Trusted/Proofs/Ref/TextbookProofs`.
   Staged: this module enters the trusted base with the textbook leg (§2.7 formulations as goal legs),
   when a goal leg reads it. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-! Spatial safety: every access lies in the extent of the live cell of its handle's generation, at a slot
    of the cell's layout whose width ends inside the cell, a write goes through a handle with the write
    right and never to executable memory; a comparison compares two such live cells of positive size. -/

def spatialSafeAt (s : State) : Step → Prop
  | .access _ via ev _ _ =>
      ∃ cell, s.cells via.loc = some cell ∧ cell.state = .live ∧ via.gen = cell.gen ∧
        via.loc ≤ ev.loc ∧ ev.loc < via.loc + cell.size ∧
        (ev.kind.writes = true → via.write = true) ∧ (ev.kind.writes = true → cell.exec = false) ∧
        cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧
        ev.loc - via.loc + ev.width ≤ cell.size
  | .devWrite _ via ev =>
      ∃ cell, s.cells via.loc = some cell ∧ cell.state = .live ∧ via.gen = cell.gen ∧
        via.loc ≤ ev.loc ∧ ev.loc < via.loc + cell.size ∧
        (ev.kind.writes = true → via.write = true) ∧ (ev.kind.writes = true → cell.exec = false) ∧
        cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧
        ev.loc - via.loc + ev.width ≤ cell.size
  | .ctEq _ a b _ _ => (∃ cell, s.cells a.loc = some cell ∧ cell.state = .live ∧ a.gen = cell.gen ∧ 0 < cell.size) ∧
      ∃ cell, s.cells b.loc = some cell ∧ cell.state = .live ∧ b.gen = cell.gen ∧ 0 < cell.size
  | _ => True

/-- Textbook spatial safety of a run: every step satisfies `spatialSafeAt` in the state before it. -/
def SpatiallySafe (init : State) (steps : Run) : Prop := AllSteps init steps spatialSafeAt

/-- Memory safety gives spatial safety: every access lies in a live extent. -/
def memorySafe_spatialAussage : Prop :=
  ∀ (init : State) (steps : Run), MemorySafe init steps → SpatiallySafe init steps

/-! Temporal safety: no use of a handle (`Step.capUsed`, both handles of a comparison, the wrap destination and a
cryptographic nonce cell) of a freed or quarantined cell, no double free and no stale generation; the acting context
holds the handle and the state before the step still names the cell live and of the handle's generation. This includes
grants and shares. The one free of a cell a revoke ended gives its memory back (`Reclaims`), and an erase may clear
its words before that. -/

def temporalSafeAt (s : State) (st : Step) : Prop :=
  (∀ cap, st.capUsed = some cap → cap ∈ s.held st.ctx ∧
    (∃ cell, s.cells cap.loc = some cell ∧ cell.state = .live ∧ cap.gen = cell.gen) ∨
      (∃ c d shp, st = .free c cap d shp ∧ Reclaims s cap) ∨ ∃ c, st = .erase c cap ∧ Reclaims s cap) ∧
  (match st with
   | .ctEq c a b _ _ => (a ∈ s.held c ∧ ∃ cell, s.cells a.loc = some cell ∧ cell.state = .live ∧ a.gen = cell.gen) ∧
       (b ∈ s.held c ∧ ∃ cell, s.cells b.loc = some cell ∧ cell.state = .live ∧ b.gen = cell.gen)
   | .wrap c _ dest => ∃ dcap, dcap ∈ s.held c ∧ dcap.loc = dest ∧ dcap.write = true ∧
       ∃ cell, s.cells dest = some cell ∧ cell.state = .live ∧ dcap.gen = cell.gen
   | .crypto c _ (some n) _ _ _ => ∃ ncap, ncap ∈ s.held c ∧ ncap.loc = n ∧
       ∃ cell, s.cells n = some cell ∧ cell.state = .live ∧ ncap.gen = cell.gen
   | _ => True)

/-- Textbook temporal safety of a run: every step satisfies `temporalSafeAt` in the state before it. -/
def TemporallySafe (init : State) (steps : Run) : Prop := AllSteps init steps temporalSafeAt

/-- Memory safety gives temporal safety: no access or free of a freed or stale cell. -/
def memorySafe_temporalAussage : Prop :=
  ∀ (init : State) (steps : Run), MemorySafe init steps → TemporallySafe init steps

/-! C11 data-race freedom: conflicting non-atomic events of distinct contexts are ordered by happens-before; two atomic
conflicting events are never a race. -/

def RaceFreeC11 (_init : State) (steps : Run) : Prop :=
  ∀ i j c1 v1 e1 a1 d1 c2 v2 e2 a2 d2, steps[i]? = some (.access c1 v1 e1 a1 d1) →
    steps[j]? = some (.access c2 v2 e2 a2 d2) → Conflict e1 e2 → (e1.order.atomic = false ∨ e2.order.atomic = false) →
    StepHb steps i j ∨ StepHb steps j i

/-- Race freedom gives the C11 formulation: conflicting non-atomic events are ordered. -/
def raceFree_c11Aussage : Prop :=
  ∀ (init : State) (steps : Run), RaceFree init steps → RaceFreeC11 init steps

/-- Program order: same context, earlier index. -/
def Po (es : List Event) (i j : Nat) : Prop :=
  i < j ∧ ∃ a b, es[i]? = some a ∧ es[j]? = some b ∧ a.ctx = b.ctx

/-- Synchronises-with: a releasing write read by an acquiring read. -/
def Sw (es : List Event) (i j : Nat) : Prop :=
  ∃ w r, es[i]? = some w ∧ es[j]? = some r ∧ r.rf = some i ∧
    w.kind.writes = true ∧ w.order.releases = true ∧ r.order.acquires = true

/-- Happens-before: the transitive closure of program order and synchronises-with. -/
inductive HB (es : List Event) : Nat → Nat → Prop
  | po {i j} : Po es i j → HB es i j
  | sw {i j} : Sw es i j → HB es i j
  | trans {i j k} : HB es i j → HB es j k → HB es i k

/-- A data race: conflicting events, one non-atomic, unordered by happens-before. -/
def Race (es : List Event) (i j : Nat) : Prop :=
  ∃ a b, es[i]? = some a ∧ es[j]? = some b ∧ Conflict a b ∧
    (a.order.atomic = false ∨ b.order.atomic = false) ∧ ¬ HB es i j ∧ ¬ HB es j i

/-- Two conflicting atomic events are never a race. -/
def atomicConflictNotRaceAussage : Prop :=
  ∀ (es : List Event) (i j : Nat) (a b : Event),
    es[i]? = some a → es[j]? = some b →
    a.order.atomic = true → b.order.atomic = true → ¬ Race es i j

/-! TINI: equal low inputs give equal low outputs on the length of the shorter output trace. -/

def TINI (runs : Run → Prop) : Prop :=
  ∀ r₁ r₂, runs r₁ → runs r₂ → lowInputs r₁ = lowInputs r₂ →
    (lowOutputs r₁).take (min (lowOutputs r₁).length (lowOutputs r₂).length) =
    (lowOutputs r₂).take (min (lowOutputs r₁).length (lowOutputs r₂).length)

/-- Two lists where one is a prefix of the other agree on the shorter length. -/
def prefix_take_min_eqAussage : Prop :=
  ∀ {α : Type} {l₁ l₂ : List α}, l₁ <+: l₂ ∨ l₂ <+: l₁ →
    l₁.take (min l₁.length l₂.length) = l₂.take (min l₁.length l₂.length)

/-- Non-interference gives TINI on the shorter output trace. -/
def ni_tiniAussage : Prop :=
  ∀ (runs : Run → Prop), NI runs → TINI runs

/-- The run-length reading of TINI is not derivable from `NI`: the same low outputs can sit at different step positions,
so cutting both runs at the shorter run's
    length cuts an output in one run but not the other. -/
def ni_not_runPrefixTiniAussage : Prop :=
  ∃ runs : Run → Prop, NI runs ∧
    ¬ (∀ r₁ r₂, runs r₁ → runs r₂ → lowInputs r₁ = lowInputs r₂ →
      lowOutputs (r₁.take (min r₁.length r₂.length)) =
      lowOutputs (r₂.take (min r₁.length r₂.length)))

/-! No stale effect: an effect rests on the newest answer to its question its context received, at its own time. -/

def noStaleAt (s : State) : Step → Prop
  | .access c _ _ (some a) _ =>
      ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = a.qid)).getLast?).map Prod.snd = some a
  | .send c _ _ _ (some a) =>
      ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = a.qid)).getLast?).map Prod.snd = some a
  | .grant c _ _ (some a) _ =>
      ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = a.qid)).getLast?).map Prod.snd = some a
  | _ => True

/-- No stale effect in a run: every step satisfies `noStaleAt` in the state before it. -/
def NoStaleEffect (init : State) (steps : Run) : Prop := AllSteps init steps noStaleAt

/-- Freedom from time-of-check/time-of-use gives no stale effect: every effect rests on the newest answer to its
question. -/
def toctouFree_noStaleAussage : Prop :=
  ∀ (init : State) (steps : Run), ToctouFree init steps → NoStaleEffect init steps

/-! Clean context end: a context owes no live allocation but the durable cell. -/

def ctxEndsCleanAt (owes : Ctx → Cap → Prop) (s : State) : Step → Prop
  | .endCtx c shp => ¬ ∃ cap, owes c cap ∧ ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧
      s.started (s.creator cap.loc cap.gen) = true ∧ s.durRegion ≠ some (cap.loc, cell.size) ∧ cell.state = .live
  | _ => True

/-- Contexts end clean in a run: every step satisfies `ctxEndsCleanAt` in the state before it. -/
def CtxEndsClean (init : State) (steps : Run) : Prop :=
  ∀ k st, steps[k]? = some st → ctxEndsCleanAt (Owes init steps k) (init.after (steps.take k)) st

/-- Leak freedom gives clean context ends: no context ends owing a live allocation a context of the program created.
  Staged: this module enters the trusted base with the textbook leg, when a goal leg over it is stated.
-/
def leakFree_cleanAussage : Prop :=
  ∀ (init : State) (steps : Run), LeakFree init steps → CtxEndsClean init steps

end Gabbro.Core.Ref
