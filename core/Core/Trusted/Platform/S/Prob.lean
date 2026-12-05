module

public import Core.Trusted.Platform.S.Relational
public import Core.Trusted.Runs.Draws

/-
  Probabilities on S. A run is driven by an adversary, a function of the history so far that picks the next
  step of S (a thread's instruction, a drain, a system call with the operating system's answer, a crash or
  fault when the hardware has them) or waits; only the answers of the system calls declared random are
  drawn, uniformly over a byte. Probabilities and expectations are taken over these draws for the first `n`
  steps, up to the first crash or fault. The statements: noninterference in probability for adversaries
  that see only what the observer at `ℓ` sees, almost-sure ending and expected steps of declared threads,
  and differential privacy of the declared private calls.
-/

@[expose] public section

namespace Gabbro.Core.S

open Gabbro.Core.Ref (expOfG ReachedG)

/-- One step as the adversary picks it: an event of S, or waiting, and the state after it. -/
abbrev SChoice := Option SEv × SState

/-- An adversary: from the history it picks the next step. -/
abbrev SAdversary := List SChoice → SChoice

/-- The state after the history from `s₀`. -/
def lastS (s₀ : SState) (h : List SChoice) : SState := (h.getLast?.map Prod.snd).getD s₀

section
variable (img : SImage) (os : Os) (hw : SHw) (s₀ : SState)

/-- A random system call is drawn uniformly over a byte. -/
def drawS (ch : SChoice) : Option (List Nat) :=
  match ch.1 with
  | some (.call _ n _ _ _) => if img.decl.random n then some (List.replicate 256 1) else none
  | _ => none

/-- The step a pick becomes with the draw `d`: a random call answered with `d`. -/
def fillS (h : List SChoice) (ch : SChoice) (d : Nat) : SChoice :=
  match ch.1 with
  | some (.call k n args _ ps) =>
    match (lastS s₀ h).threads k with
    | some t => (some (.call k n args d ps), callState os (lastS s₀ h) k t d ps)
    | none => ch
  | _ => ch

/-- The histories the adversary reaches. -/
def ReachedS (A : SAdversary) : List SChoice → Prop :=
  ReachedG (fun _ ch => drawS img ch) (fillS os s₀) A

/-- The step the adversary's pick leads to with the draw `d`. -/
def pickS (A : SAdversary) (h : List SChoice) (d : Nat) : SChoice :=
  match drawS img (A h) with
  | some _ => fillS os s₀ h (A h) d
  | none => A h

/-- The adversary makes only steps of S, or waits. -/
def ValidS (A : SAdversary) : Prop :=
  ∀ h d, ReachedS img os s₀ A h →
    ((pickS img os s₀ A h d).1 = none ∧ (pickS img os s₀ A h d).2 = lastS s₀ h) ∨
    ∃ e, (pickS img os s₀ A h d).1 = some e ∧ SStep img.code os hw (lastS s₀ h) e (pickS img os s₀ A h d).2

open Classical in
/-- The probability that the history after `n` steps from the start satisfies `P`. -/
noncomputable def probS (A : SAdversary) (P : List SChoice → Prop) (n : Nat) : ℚ :=
  expOfG (fun _ ch => drawS img ch) (fillS os s₀) A (fun h => if P h then 1 else 0) n []

/-- The expectation of `f` over the history after `n` steps from the start. -/
def expS (A : SAdversary) (f : List SChoice → ℚ) (n : Nat) : ℚ :=
  expOfG (fun _ ch => drawS img ch) (fillS os s₀) A f n []

/-- The history as a trace: each step with the state before it. -/
def traceOf : List SChoice → STrace
  | h => (List.range h.length).filterMap fun j => (h[j]?).bind fun ch => ch.1.map fun e => (lastS s₀ (h.take j), e)

/-- The history up to the first crash or fault. -/
def beforeHwS (h : List SChoice) : List SChoice :=
  h.takeWhile fun ch => match ch.1 with
    | some .crash => false
    | some (.fault ..) => false
    | _ => true

end

/-- What the observer at `ℓ` sees of a step: which thread acts at which instruction, every step of the
    hardware, and of a system call its number and arguments, with its answer and stores only when it is a
    receipt at a label within `ℓ`; never the bytes a store carries. -/
def viewS (img : SImage) (ℓ : Nat) (s : SState) : Option SEv → Option SEv
  | some (.call k n args r ps) =>
    match opOf img s (.call k n args r ps) with
    | some (.recv _ l _) => if l ≤ ℓ then some (.call k n args r ps) else some (.call k n args 0 [])
    | _ => some (.call k n args 0 [])
  | some (.drain k p) => some (.drain k ⟨p.addr, []⟩)
  | e => e

section
variable (img : SImage) (os : Os) (hw : SHw) (s₀ : SState)

/-- The adversary picks the same where the observer at `ℓ` sees the same. -/
def BlindS (ℓ : Nat) (obs : List SChoice → List (Nat × Nat × Nat)) (A A' : SAdversary) : Prop :=
  ∀ h h', ReachedS img os s₀ A h → ReachedS img os s₀ A' h' → obs h = obs h' →
    viewS img ℓ (lastS s₀ h) (A h).1 = viewS img ℓ (lastS s₀ h') (A' h').1

/-- Noninterference in probability on S at `ℓ`: any two valid adversaries that pick the same where the
    observer sees the same, each blind to what the observer cannot see, give every set of observations the
    same probability after every number of steps. -/
def ProbSecure (ℓ : Nat) : Prop :=
  ∀ A A', ValidS img os hw s₀ A → ValidS img os hw s₀ A' →
    BlindS img os s₀ ℓ (fun h => outputs img ℓ (traceOf s₀ h)) A A →
    BlindS img os s₀ ℓ (fun h => outputs img ℓ (traceOf s₀ h)) A' A' →
    BlindS img os s₀ ℓ (fun h => outputs img ℓ (traceOf s₀ h)) A A' →
    ∀ k (T : List (Nat × Nat × Nat) → Prop),
      probS img os s₀ A (fun h => T (outputs img ℓ (traceOf s₀ h))) k =
        probS img os s₀ A' (fun h => T (outputs img ℓ (traceOf s₀ h))) k

/-- The steps thread `k` takes in a history. -/
def stepsOfS (k : Nat) (h : List SChoice) : Nat := (h.filter fun ch => (ch.1.bind SEv.thread) == some k).length

/-- The thread `k` has not exited after the history. -/
def RunningS (k : Nat) (h : List SChoice) : Prop :=
  ∃ t, (lastS s₀ h).threads k = some t ∧ t.done = false

/-- The answers of system call `n` in a history. -/
def answersOfS (n : Nat) (h : List SChoice) : Nat :=
  (h.filter fun ch => match ch.1 with
    | some (.call _ n' ..) => n' == n
    | _ => false).length

/-- The adversaries differ in at most one answer of the private system call `n`. -/
def NeighbourS (n : Nat) (A A' : SAdversary) : Prop :=
  ∃ j, ∀ h, A' h = A h ∨
    (answersOfS n h = j ∧ ∃ k args r r' ps, (A h).1 = some (.call k n args r ps) ∧
      (A' h).1 = some (.call k n args r' ps))

/-- The probabilistic guarantees on S, up to the first crash or fault: every thread declared to end ends
    almost surely, every declared bound on the expected steps of a thread holds, and every private system
    call is differentially private with its factor against adversaries that never see an answer. -/
def ProbGuaranteesS : Prop :=
  ∀ A, ValidS img os hw s₀ A →
    (∀ k, img.decl.terminates k = true → ∀ ε : ℚ, 0 < ε → ∃ n, ∀ m,
      probS img os s₀ A (fun h => n ≤ stepsOfS k (beforeHwS h) ∧ RunningS s₀ k (beforeHwS h)) m ≤ ε) ∧
    (∀ k b, img.decl.expected k = some b → ∀ m, expS img os s₀ A (fun h => (stepsOfS k (beforeHwS h) : ℚ)) m ≤ b) ∧
    (∀ n p r A' ℓ, img.decl.privacy n = some (p, r) → ValidS img os hw s₀ A' → NeighbourS n A A' →
      BlindS img os s₀ ℓ (fun h => outputs img ℓ (traceOf s₀ h)) A A' →
      ∀ m (T : List (Nat × Nat × Nat) → Prop),
        probS img os s₀ A (fun h => T (outputs img ℓ (traceOf s₀ (beforeHwS h)))) m ≤
          (p : ℚ) / r * probS img os s₀ A' (fun h => T (outputs img ℓ (traceOf s₀ (beforeHwS h)))) m)

end

end Gabbro.Core.S
