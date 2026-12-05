module

public import Core.Trusted.Runs.Prob

/-
  Noninterference in probability. Possibilistic noninterference compares sets of runs, so a leak through
  how likely a run is (a scheduler or an outside whose choices depend on timing, random answers that mix
  with secrets) passes it. Here a run is driven by an adversary that sees only what the observer at level
  `ℓ` may see: which context acts and whether others see it, the timeline of the program (so a scheduler
  may react to time), every outside step with the payload of an answer or the value of an outside write
  hidden when its label does not flow to `ℓ`. Two such adversaries that pick the same at every view,
  differing only in the hidden secret payloads they let arrive, give every set of observations at `ℓ` the
  same probability.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The choice an adversary makes in one step, as far as it may depend on what it decides from: which
    context acts and whether others see it (not how long it took nor what it left in the timing cells), the
    address of a fresh allocation, the steps of the outside and the hardware (of a transient run its start
    and length, not what it left), with the payload of an answer and the value of an outside write hidden when their label (for a
    write, the label of its cell) does not flow to `ℓ`; never the program's data. -/
def pickOf (ℓ : Nat) (ch : Choice) : Option CEv :=
  match ch.1 with
  | some (.act c (some (.alloc _ base _ _ k _ _ _ _)) v _ _ _) =>
    some (.act c (some (.alloc c base 0 0 k 0 0 (fun _ => none) false)) v 0 0 0)
  | some (.act c _ v _ _ _) => some (.act c none v 0 0 0)
  | some (.spec c pc n _ _) => some (.spec c pc n 0 0)
  | some (.env (.recv c m)) => if Flows m.label ℓ then ch.1 else some (.env (.recv c { m with payload := 0 }))
  | some (.env (.access c via ev a d)) =>
    if Flows (cellLabel ch.2.ref via) ℓ then ch.1 else some (.env (.access c via { ev with value := 0 } a d))
  | e => e

/-- The adversary decides from what the observer sees (`obs`): on histories it reaches with the same
    observation it makes the same choice. -/
def Adversary.BlindAt {Obs : Type} (decl : Decl) (u₀ : CSys) (ℓ : Nat) (obs : List Choice → Obs)
    (A : Adversary) : Prop :=
  ∀ h h', Reached decl u₀ A h → Reached decl u₀ A h' → obs h = obs h' → pickOf ℓ (A h) = pickOf ℓ (A h')

/-- Two adversaries make the same choices on histories they reach with the same observation: they differ
    only in secret payloads. -/
def Adversary.SameLow {Obs : Type} (decl : Decl) (u₀ : CSys) (ℓ : Nat) (obs : List Choice → Obs)
    (A A' : Adversary) : Prop :=
  ∀ h h', Reached decl u₀ A h → Reached decl u₀ A' h' → obs h = obs h' → pickOf ℓ (A h) = pickOf ℓ (A' h')

/-- Noninterference in probability at level `ℓ` for the observation `obs` of a run: any two valid adversaries
    that decide from what the observer sees and make the same choices on what it sees give every set of
    observations the same probability after every number of steps. -/
def ProbNoninterferent {Obs : Type} (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (ℓ : Nat)
    (obs : List Choice → Obs) : Prop :=
  ∀ A A', A.Valid code decl hw u₀ → A'.Valid code decl hw u₀ → A.BlindAt decl u₀ ℓ obs → A'.BlindAt decl u₀ ℓ obs →
    A.SameLow decl u₀ ℓ obs A' →
    ∀ k (T : Obs → Prop), probOf decl u₀ A (fun h => T (obs h)) k = probOf decl u₀ A' (fun h => T (obs h)) k

end Gabbro.Core.Ref
