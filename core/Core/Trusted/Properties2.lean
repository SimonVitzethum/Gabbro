module

public import Core.Trusted.Properties

/- Further guarantees of the reference machine: lock discipline, answer provenance, constant-time comparison, order
obligations and crash consistency. Each is a
   predicate on a single step in the state before it (`…At`) lifted to a run with `AllSteps`, exactly like the
   guarantees in `Properties`. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Every entry of `written` for a word of a secret allocation of the domain comes from an outside party. Entries leave
the list when the word is zeroed (by a
    creation covering it that does not keep its contents, by an erasure covering it, or by a fault writing zero to that
    word) or when a crash drops the entries
    outside the durable region, which zeroes nothing. What an outside party writes (a device by DMA, the host) is not a
    secret of the domain: the outside knows it. -/
def SecretsErased (outside : Ctx → Bool) (s : State) (d : Domain) : Prop :=
  ∀ b cell, s.cells b = some cell → cell.owner = d → 0 < cell.label →
    ∀ c l, (c, l) ∈ s.written → b ≤ l → l < b + cell.size → outside c = true

/-- Erasure: when a context leaves its domain, the domain's secret allocations are erased, and every secret its domain
wrote was erased through the cell it was
    written to. -/
def erasureAt (outside : Ctx → Bool) (s : State) : Step → Prop
  | .switchDomain c _ shp => SecretsErased outside s (s.dom c) ∧ ∀ w ∈ s.secretWrites, w.1 ≠ s.dom c
  | _ => True

/-- Erasure in a run: every step satisfies `erasureAt` in the state before it. -/
def Erasure (outside : Ctx → Bool) (init : State) (steps : Run) : Prop := AllSteps init steps (erasureAt outside)

/-- Confinement: a grant or a share passes only a handle that the giving context can use, a spawn starts only a context
not started in this start (a crash leaves
    only context `0` started), a context forces out only a context it spawned in this start, and a context joins only a
    context that has ended (by its own end or a
    forced exit, both setting `ended`). -/
def confinementAt (s : State) : Step → Prop
  | .grant c _ cap _ _ => Usable s c cap
  | .share c _ cap _ => Usable s c cap
  | .spawn _ c' _ => s.started c' = false
  | .preempt c c' shp => s.spawner c' = some c
  | .join _ c' => s.ended c' = true
  | _ => True

/-- Confinement in a run: every step satisfies `confinementAt` in the state before it. -/
def Confinement (init : State) (steps : Run) : Prop := AllSteps init steps confinementAt

/-- The clock readings of the contexts of domain `d` along a run from `s`. -/
def obsOf (d : Domain) : State → Run → List Nat
  | _, [] => []
  | s, st :: rest =>
      (match st with
        | .clockRead c o => if s.dom c = d then [o] else []
        | _ => []) ++ obsOf d (st.apply s) rest

/-- The durations of the steps performed by contexts of domain `d` along a run from `s`; the hardware's own steps are in
no context's program order and contribute no duration to any domain. -/
def durOf (d : Domain) : State → Run → List Nat
  | _, [] => []
  | s, st :: rest => (if st.ofHw = false ∧ s.dom st.ctx = d then [st.dur] else []) ++ durOf d (st.apply s) rest

/-- Time isolation, two-run form: in an isolated domain, the clock readings are a function of the domain's own step
durations; no other domain's timing is visible. A
    textbook form for the proofs, not a leg of the goal (which states timing through `Secure` and the shared timing
    cells). -/
def TimeIsolation (isolated : Domain → Prop) (runs : State × Run → Prop) : Prop :=
  ∀ a b, runs a → runs b → ∀ d, isolated d → durOf d a.1 a.2 = durOf d b.1 b.2 →
    obsOf d a.1 a.2 = obsOf d b.1 b.2

/-- Budgets: no domain spends more than its budget between two crashes (a crash restarts the machine, so each start has
the whole budget): in every stretch of the
    run without a crash the architectural elapsed time of the domain grows by at most the budget. Speculative durations
    charge the clock and timeline, not a
    budget: the hardware may repeat a transient run between two instructions without bound, so no budget bound over
    ticks could ever bound them. -/
def BudgetsMet (budget : Domain → Option Nat) (init : State) (steps : Run) : Prop :=
  ∀ d b, budget d = some b → ∀ j k, j ≤ k → (∀ m, j ≤ m → m < k → steps[m]? ≠ some .crash) →
      (init.after (steps.take k)).archElapsed d - (init.after (steps.take j)).archElapsed d ≤ b

/-- The public inputs of a run. -/
def lowInputs (steps : Run) : List Nat :=
  steps.filterMap fun
    | .recv _ m => if m.label = 0 then some m.payload else none
    | _ => none

/-- The public outputs of a run, each with the identifier of the question it answers, which an observer of the send
sees; a declared release is not an output. -/
def lowOutputs (steps : Run) : List (Nat × Nat) :=
  steps.filterMap fun
    | .send _ m channel released _ => if channel = 0 ∧ released = false then some (m.qid, m.payload) else none
    | _ => none

/-- Progress-insensitive noninterference over a set of runs of one program: runs with the same public inputs have
prefix-comparable public outputs. A textbook form
    for the proofs, not a leg of the goal (which states noninterference as `Secure`). -/
def NI (runs : Run → Prop) : Prop :=
  ∀ r₁ r₂, runs r₁ → runs r₂ → lowInputs r₁ = lowInputs r₂ →
    lowOutputs r₁ <+: lowOutputs r₂ ∨ lowOutputs r₂ <+: lowOutputs r₁

/-- A declared clause holds at the point it is reached. -/
def clausesHoldAt (_ : State) : Step → Prop
  | .clause _ holds => holds = true
  | _ => True

/-- Declared clauses hold in a run: every step satisfies `clausesHoldAt` in the state before it. -/
def ClausesHold (init : State) (steps : Run) : Prop := AllSteps init steps clausesHoldAt

/-- Declared bounds are met after every step, measured from the state: the live allocations of a domain never take more
words than its declared memory limit; a held
    lock has not been held longer than its declared hold limit, measured in the domain it was acquired in, which is its
    holder's domain: a context that holds a lock
    with a hold limit does not switch domain (else the time it holds the lock in another domain would count nowhere).
    Nothing is reported by the machine. -/
def boundsMetAt (decl : Decl) (s : State) (r : Step) : Prop :=
  (∀ d lim, decl.memLimit d = some lim → LiveWithin (r.apply s) d lim) ∧
  (∀ l lim c rank, decl.holdLimit l = some lim → (r.apply s).locks l = some (c, rank) →
    (r.apply s).archElapsed ((r.apply s).dom c) - (r.apply s).acquiredAt l ≤ lim ∧
      (r.apply s).archElapsed ((r.apply s).acquiredDom l) - (r.apply s).acquiredAt l ≤ lim) ∧
  ∀ c d shp, r = .switchDomain c d shp → ∀ l lim rank, decl.holdLimit l = some lim → s.locks l ≠ some (c, rank)

/-- Declared bounds are met in a run: every step satisfies `boundsMetAt` in the state before it. -/
def BoundsMet (decl : Decl) (init : State) (steps : Run) : Prop := AllSteps init steps (boundsMetAt decl)

/-- Crash consistency: a crash may come at any point where the hardware or the host may stop the machine, and wherever
it comes the durable contents it falls back to
    satisfy the declared recovery invariant. -/
def crashConsistentAt (decl : Decl) (s : State) : Step → Prop
  | .crash => ∀ img : Loc → Nat, (∀ l, img l = s.durable l ∨ (l, img l) ∈ s.dirty) → decl.recover img = true
  | _ => True

/-- Crash consistency of a run: every step satisfies `crashConsistentAt` in the state before it. -/
def CrashConsistent (decl : Decl) (init : State) (steps : Run) : Prop :=
  AllSteps init steps (crashConsistentAt decl)


/-- No conjunct is decoration: every property is violated by some run, and one non-empty run satisfies the trace
    guarantees listed in the witness below together for the pinned declaration (recovery `img 0 = 0`, limits 64 and
    1000), contains a crash, and contains an access or an allocation step. -/
def RefNonEmptyStatement : Prop :=
  (∃ init steps, ¬ MemorySafe init steps) ∧
  (∃ init steps, ¬ RaceFree init steps) ∧
  (∃ init steps, ¬ ToctouFree init steps) ∧
  (∃ init steps, ¬ LeakFree init steps) ∧
  (∃ init steps, ¬ NoDownFlow init steps) ∧
  (∃ init steps, ¬ CryptoHygienic init steps) ∧
  (∃ init steps, ¬ Erasure (fun _ => false) init steps) ∧
  (∃ init steps, ¬ Confinement init steps) ∧
  (∃ isolated runs, ¬ TimeIsolation isolated runs) ∧
  (∃ budget init steps, ¬ BudgetsMet budget init steps) ∧
  (∃ runs, ¬ NI runs) ∧
  (∃ init steps, ¬ ClausesHold init steps) ∧
  (∃ decl init steps, ¬ BoundsMet decl init steps) ∧
  (∃ init steps, ¬ Faithful init steps) ∧
  (∃ decl dom dur, ∃ steps : Run, steps ≠ [] ∧ (∃ r ∈ steps, r.effect ≠ none) ∧
    (∃ r ∈ steps, r.isAccess = true ∨ r.allocExtent.isSome = true) ∧ (∀ img, decl.recover img = decide (img 0 = 0)) ∧
    decl.memLimit = (fun _ => some 64) ∧ decl.holdLimit = (fun _ => some 1000) ∧ (∃ k : Nat, steps[k]? = some
      Step.crash) ∧
    MemorySafe (State.empty dom dur) steps ∧ RaceFree (State.empty dom dur) steps ∧
    ToctouFree (State.empty dom dur) steps ∧
    LeakFree (State.empty dom dur) steps ∧ NoDownFlow (State.empty dom dur) steps ∧
    CryptoHygienic (State.empty dom dur) steps ∧ Erasure (fun _ => false) (State.empty dom dur) steps ∧
    Confinement (State.empty dom dur) steps ∧ ClausesHold (State.empty dom dur) steps ∧
    CrashConsistent decl (State.empty dom dur) steps ∧
    BoundsMet decl (State.empty dom dur) steps ∧ Faithful (State.empty dom dur) steps)

/-- Lock discipline: a lock is acquired only when it is free, at a rank above every rank the context already holds and
at the one rank the lock keeps, and in ticket
    order (the context's ticket is the one serving next); a context waits for a lock only while it holds no ticket for
    it, and a lock is released only by its owner. -/
def lockDisciplineAt (s : State) : Step → Prop
  | .lockAcquire c l rank =>
      (∀ l' r', s.locks l' = some (c, r') → r' < rank) ∧ s.locks l = none ∧
        (∀ r, s.lockRank l = some r → r = rank) ∧ s.ticket c l = some (s.serving l)
  | .lockWait c l => s.ticket c l = none
  | .lockRelease c l => ∃ r, s.locks l = some (c, r)
  | _ => True

/-- Lock discipline of a run: every step satisfies `lockDisciplineAt` in the state before it. -/
def LockDiscipline (init : State) (steps : Run) : Prop := AllSteps init steps lockDisciplineAt

/-- Answer provenance: the outside may send any message at any time, so the program takes an answer as
    the authority of an effect only when its context received it to a question that context had already
    asked when it arrived, and it asks a question only when no question of the same context to the same
    question is still unanswered, so every answer it relies on belongs to exactly one asking. -/
def askProvenanceAt (s : State) : Step → Prop
  | .ask c qid => s.askedBy.count (c, qid) ≤ s.received.countP (fun p => p.1 == c && p.2.qid == qid)
  | .send c _ _ _ (some a) => (c, a) ∈ s.prompted
  | .grant c _ _ (some a) _ => (c, a) ∈ s.prompted
  | .access c _ _ (some a) _ => (c, a) ∈ s.prompted
  | .crypto c _ _ _ (some a) _ => (c, a) ∈ s.prompted
  | _ => True

/-- Answer provenance in a run: every step satisfies `askProvenanceAt` in the state before it. -/
def AskProvenance (init : State) (steps : Run) : Prop := AllSteps init steps askProvenanceAt

/-- Constant time: when a fixed duration is declared, every comparison step carries it. -/
def ctEqDurAt (d : Option Nat) (_ : State) : Step → Prop
  | .ctEq _ _ _ dur => ∀ n, d = some n → dur = n
  | _ => True

/-- Constant time in a run: when a duration `d` is declared, every comparison takes it (`ctEqDurAt`). This leg carries a
hardware row into the run and adds nothing
    of its own: `declare consttime N` selects the row `compare` (every comparison instruction takes `N`), so it holds
    under that assumption. That secrets do not
    change when anything happens is the timed noninterference of the goal, not this leg. -/
def ConstTime (d : Option Nat) (init : State) (steps : Run) : Prop := AllSteps init steps (ctEqDurAt d)

/-- Order obligations: a required point was marked before, in this start (a crash forgets every point). -/
def requiredAt (s : State) : Step → Prop
  | .require _ p => p ∈ s.marked
  | _ => True

/-- Every requirement has a mark of its point before it in happens-before, with no crash between, as in B and S: a mark
another context makes reaches the requirement
    only through a synchronisation, not by the order in which the trace happens to list them. -/
def RequiredOrdered (steps : Run) : Prop :=
  ∀ i c p, steps[i]? = some (.require c p) → ∃ j c', steps[j]? = some (.mark c' p) ∧ StepHb steps j i ∧
    ∀ k, j < k → k < i → steps[k]? ≠ some .crash

/-- Order obligations in a run: every step satisfies `requiredAt` in the state before it, and every requirement follows
a mark of its point in happens-before
    (`RequiredOrdered`). -/
def Required (init : State) (steps : Run) : Prop := AllSteps init steps requiredAt ∧ RequiredOrdered steps

/-- No conjunct is decoration: every new property is violated by some run, and one non-empty run satisfies the
    guarantees listed in the witness below together for the pinned declaration (recovery `img 0 = 0`, limits 64 and
    1000), its run containing an access or allocation step, a crash and a lock cycle. Kept beside the original for
    file size. -/
def RefNonEmptyStatement2 : Prop :=
  (∃ init steps, ¬ LockDiscipline init steps) ∧
  (∃ init steps, ¬ AskProvenance init steps) ∧
  (∃ d init steps, ¬ ConstTime d init steps) ∧
  (∃ init steps, ¬ Required init steps) ∧
  (∃ decl init steps, ¬ CrashConsistent decl init steps) ∧
  (∃ init steps, ¬ ClausesHold init steps) ∧
  (∃ decl init steps, ¬ BoundsMet decl init steps) ∧
  (∃ decl dom dur, ∃ steps : Run, steps ≠ [] ∧ (∃ r ∈ steps, r.effect ≠ none) ∧
    (∃ r ∈ steps, r.isAccess = true ∨ r.allocExtent.isSome = true) ∧ (∀ img, decl.recover img = decide (img 0 = 0)) ∧
    decl.memLimit = (fun _ => some 64) ∧ decl.holdLimit = (fun _ => some 1000) ∧ (∃ k : Nat, steps[k]? = some
      Step.crash) ∧
    (∃ i j : Nat, ∃ c l r, steps[i]? = some (Step.lockAcquire c l r) ∧ steps[j]? = some (Step.lockRelease c l) ∧ i < j)
      ∧
    MemorySafe (State.empty dom dur) steps ∧ RaceFree (State.empty dom dur) steps ∧
    ToctouFree (State.empty dom dur) steps ∧
    LeakFree (State.empty dom dur) steps ∧ NoDownFlow (State.empty dom dur) steps ∧
    CryptoHygienic (State.empty dom dur) steps ∧ Erasure (fun _ => false) (State.empty dom dur) steps ∧
    Confinement (State.empty dom dur) steps ∧ LockDiscipline (State.empty dom dur) steps ∧
    AskProvenance (State.empty dom dur) steps ∧
    ConstTime (some 7) (State.empty dom dur) steps ∧
    Required (State.empty dom dur) steps ∧
    CrashConsistent decl (State.empty dom dur) steps ∧ ClausesHold (State.empty dom dur) steps ∧
    BoundsMet decl (State.empty dom dur) steps ∧
    Faithful (State.empty dom dur) steps)

/-- Releases are declared: a send marked as a release goes on a channel on which the program declares that its context
may release. -/
def releaseDeclaredAt (decl : Decl) (_ : State) : Step → Prop
  | .send c _ channel released _ => released = true → decl.release c channel = true
  | _ => True

/-- Releases are declared in a run: every step satisfies `releaseDeclaredAt`. -/
def ReleasesDeclared (decl : Decl) (init : State) (steps : Run) : Prop :=
  AllSteps init steps (releaseDeclaredAt decl)

/-- Domain changes are declared: a context switches to a domain only where the text lets its current domain go (`declare
switch`), so a budget, share or limit of its
    domain is not escaped by a change the text does not name; and a context is spawned only into the domain the text
    declares for it (its start domain), as S starts
    every thread of a context in that domain, so a spawn changes no domain the text does not fix. -/
def switchDeclaredAt (decl : Decl) (s : State) : Step → Prop
  | .switchDomain c d shp => decl.switches (s.dom c) d = true
  | .spawn _ c' d => d = s.startDom c'
  | _ => True

/-- Declared domain changes in a run. -/
def SwitchesDeclared (decl : Decl) (init : State) (steps : Run) : Prop := AllSteps init steps (switchDeclaredAt decl)

/-- A crash ends the memory of its start, as on S: a step of a program context uses no cell created before the last
crash, only the cell of the handle's generation
    created in this start (the durable cell is created again after a crash, and keeps its contents); and every cell that
    overlaps the durable region the text
    declares (`dur`: word address and number of words) is that region. -/
def CrashScoped (dur : Option (Nat × Nat)) (outside : Ctx → Bool) (init : State) (steps : Run) : Prop :=
  AllSteps init steps fun s st => (outside st.ctx = false → ∀ cap, st.capUsed = some cap →
    cap.loc ∈ s.sinceStart ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.gen = cap.gen) ∧
    ∀ c base size label kind purpose d ly ex shp b n, st = .alloc c base size label kind purpose d ly ex shp →
      dur = some (b, n) → base < b + n → b < base + size → base = b ∧ size = n
end Gabbro.Core.Ref
