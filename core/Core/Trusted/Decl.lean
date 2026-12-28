module

public import Core.Trusted.Machine

/-
  What a program declares, as the trusted base reads it. Every guarantee that depends on a declaration (constant-time
  comparison, budgets, memory limits, clauses, crash recovery, the outside parties, the releases) reads it from here,
  never from a value the machine reports at a step. A machine therefore cannot make a leg hold by reporting a convenient
  value: a clause is evaluated in the state, a limit is measured from the state, and which contexts are outside parties
  is fixed before the run.
 -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The declarations of one program. -/
structure Decl where
  /-- The fixed duration of every constant-time comparison. -/
  constDuration : Option Nat
  /-- The time budget of each domain, if it declares one. -/
  budget : Domain → Option Nat
  /-- The memory limit of each domain in words of live cells allocated since the machine last started, if it
      declares one. -/
  memLimit : Domain → Option Nat
  /-- The longest time each lock may be held, measured in its holder's domain, if it declares one. -/
  holdLimit : Lock → Option Nat
  /-- The declared recovery invariant: it must hold of the durable contents whenever a crash can come. -/
  recover : (Loc → Nat) → Bool
  /-- The contexts that are outside parties (other software, peers, devices outside the image). The
      machines let them act arbitrarily (`OutsideStep` in A, `ExecutionOf` in B). -/
  outside : Ctx → Bool
  /-- The highest label each outside party may receive, by a send or by a handle granted to it. -/
  clearance : Ctx → Nat
  /-- The declared releases: context `c` may release data of any label on channel `ch` when `release c ch`.
      A send marked as a release is allowed only there, and only there is it not an observation. -/
  release : Ctx → Nat → Bool
  /-- The declared reveals: context `c` may make at most `reveal c` comparisons in constant time in one start, and the
      result of each is public. Noninterference counts each as an input: secrets stay secret up to these bits. -/
  reveal : Ctx → Nat := fun _ => 0
  /-- The level of each domain: the contexts of a domain of level at most `ℓ` belong to the observer at
      level `ℓ`, so what they read and the clock they see must not depend on secrets above `ℓ`. -/
  level : Domain → Nat
  /-- The program declares itself deterministic: the same answers give the same messages. -/
  deterministic : Bool
  /-- The random questions: an answer to question `q` is drawn with weights `random q` (the payload `d` with
      probability `(random q)[d] / sum`); an empty list means the question is not random. -/
  random : Nat → List Nat
  /-- The questions whose answers are items (`declare items q`): no answer to `q` replaces an earlier one, each stays
      true of what it was given for (a request, a line of input, a stored row). -/
  items : Nat → Bool
  /-- Declared bounds on ending: for `(c, n, p, r)`, the probability that context `c` takes `n` steps without
      having ended is at most `1 - p / r`, whatever the adversary does. -/
  ends : List (Ctx × Nat × Nat × Nat)
  /-- The contexts declared to end almost surely, whatever the adversary does. -/
  terminates : Ctx → Bool
  /-- The contexts that may run for ever; every other one ends in each fair run. -/
  endless : Ctx → Bool := fun _ => false
  /-- The declared bound on the expected number of steps of each context. -/
  expected : Ctx → Option Nat
  /-- The private sources: answers to question `q` are private data, and changing one of them changes the
      probability of any set of messages sent by at most the factor `p / r` (`e^ε`). -/
  privacy : Nat → Option (Nat × Nat)
  /-- Declared guessing bounds: for `guess q = some (p, r, k)`, no adversary that sees only its view and lets
      at most `k` answers arrive guesses the first answer to the random question `q` with probability above
      `p / r`. -/
  guess : Nat → Option (Nat × Nat × Nat)
  /-- The declared protocol of each channel: transitions `(state, question, next state)` from state `0`; the
      messages a context sends on the channel follow it. -/
  protocol : Nat → Option (List (Nat × Nat × Nat))
  /-- The declared share of each domain: a context of a domain with share `n` advances within `n` rounds of
      the scheduler. -/
  share : Domain → Option Nat
  /-- The session spoken over channel `ch` with another program: the question its answers arrive as, the
      side the program takes, and transitions `(state, direction, question, next state)` from state `0`, where
      direction `false` is a message of side `false`. -/
  session : Nat → Option (Nat × Bool × List (Nat × Bool × Nat × Nat))
  /-- The reach of a context: the channels it may send on and the questions it may ask. -/
  reach : Ctx → Option (List Nat × List Nat)
  /-- The faults of the memory the program masks: at most `k` per execution, detected at point `p` (or
      corrected when `p` is none). -/
  faults : Option (Nat × Option Nat)
  /-- The label of the answers to each question: the outside chooses an answer's payload, never its label. -/
  qlabel : Nat → Nat := fun _ => 0
  /-- The domain changes the program may make: from a domain to another, by a switch or a spawn. -/
  switches : Domain → Domain → Bool := fun d e => d = e
  /-- The contexts that run a device the text declares: its row, not the program, starts and governs it. -/
  device : Ctx → Bool := fun _ => false
  /-- The contexts that run an interrupt controller: fairness owes them steps only under the row `lineDelivered`. -/
  delivers : Ctx → Bool := fun _ => false
  /-- The channels: for `channel n = some (p, l)`, the messages sent with number `n` are meant for party `p`, are
      seen by everyone at level `l` and carry data of at most that level. The number is a name, no level. That `p`
      answers the question `n` is the text's word only: an answer names no sender, and no leg uses who gave it. -/
  channel : Nat → Option (Ctx × Nat) := fun _ => none

/-- The level of what is sent on channel `n`: who sees a send, and which data it may carry. A channel the text does not
    declare is public: everyone sees it, so it carries no secret. -/
def Decl.channelLevel (d : Decl) (n : Nat) : Nat := (d.channel n).elim 0 Prod.snd

/-- An answer to `q` may be kept beside later ones: `q` is random or its answers are items. -/
def Decl.mayKeep (d : Decl) (q : Nat) : Prop := d.items q = true ∨ d.random q ≠ []

/-- Context `c` may use number `n`: a program context (none that `outside` names) only a declared one. -/
def Decl.mayUse (d : Decl) (c : Ctx) (n : Nat) : Prop := d.outside c = false → (d.channel n).isSome = true

/-- The live allocations of domain `d` in `s` together take at most `lim` words: every duplicate-free list
    of bases of live cells owned by `d` has sizes summing to at most `lim`. A cell an outside party provides is
    owned by the party's domain (`declare domain C D`, else domain `0`), so it counts against that domain's
    limit; a program puts its outside parties in a domain of their own to keep their memory out of its limits. -/
def LiveWithin (s : State) (d : Domain) (lim : Nat) : Prop :=
  ∀ bs : List Loc, bs.Nodup →
    (∀ b ∈ bs, b ∈ s.sinceStart ∧ ∃ cell, s.cells b = some cell ∧ cell.state = .live ∧ cell.owner = d) →
    (bs.map fun b => (s.cells b).elim 0 Cell.size).sum ≤ lim

end Gabbro.Core.Ref
