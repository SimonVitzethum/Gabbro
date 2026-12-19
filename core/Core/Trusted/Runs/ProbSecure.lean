module

public import Core.Trusted.Runs.Prob

/-
  Noninterference in probability. Possibilistic noninterference compares sets of runs, so a leak through
  how likely a run is (a scheduler or an outside whose choices depend on timing, random answers that mix
  with secrets) passes it. Here a run is driven by an adversary that decides from what the observer at level
  `ℓ` sees (`obs`, for the goal `lowObs`: the timed observations, the shared timing cells and which contexts
  can act after each step, so a scheduler may react to time and to blocking): which context acts, every
  outside step with the payload of an answer or the value of an outside write hidden when its label does
  not flow to `ℓ`. Two such adversaries that pick the same at every view,
  differing only in the hidden secret payloads they let arrive, give every set of observations at `ℓ` the
  same probability.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The choice an adversary makes in one step, as far as it may depend on what it decides from: which
    context acts and whether others see it (not how long it took nor what it left in the timing cells; the
    base of a fresh allocation is compared in `PickMatch`, not shown here), the steps of the outside and
    the hardware (of a transient run the script of its choices, not its start, its length or what it left),
    with the payload of an answer and the value of an outside write hidden when their label (for a
    write, the label of its cell) does not flow to `ℓ`; never the program's data. -/
def pickOf (ℓ : Nat) (ch : Choice) : Option CEv :=
  match ch.1 with
  | some (.act c _ v _ _ _ rd) => some (.act c none v 0 0 0 rd)
  | some (.spec c _ _ _ _ sc _) => some (.spec c 0 0 0 0 sc 0)
  | some (.env (.recv c m)) => if Flows m.label ℓ then ch.1 else some (.env (.recv c { m with payload := 0 }))
  | some (.env (.access c via ev a d)) =>
    if Flows (cellLabel ch.2.ref via) ℓ then ch.1 else some (.env (.access c via { ev with value := 0 } a d))
  | e => e

/-- Two choices of an adversary are the same at level `ℓ`: an act of the program is the choice of its context
    (and of the base, when both allocate, and of the outcome, when both try to allocate: the provider grants or
    refuses), never of what the program does there (which step it is, whether
    others see it); a fault of a register is the choice of the register and its contents, never of the address
    the program is at when it strikes (a fault strikes at a time); every other choice as `pickOf` shows it.
    No allocation generation is compared, unlike in B: a choice carries none, and the generation follows
    from the state the step runs in. -/
def PickMatch (ℓ : Nat) (a b : Choice) : Prop :=
  actOf a.1 = actOf b.1 ∧ (∀ x y, allocBase a.1 = some x → allocBase b.1 = some y → x = y) ∧
    glitchOf a.1 = glitchOf b.1 ∧ (actOf a.1 = none → glitchOf a.1 = none → pickOf ℓ a = pickOf ℓ b) ∧
    (∀ x y, allocOutcome a.1 = some x → allocOutcome b.1 = some y → x = y)

/-- The adversary decides from what the observer sees (`obs`): on histories it reaches with the same
    observation it makes the same choice. -/
def Adversary.BlindAtF {Obs : Type} (fresh : Bool) (decl : Decl) (u₀ : CSys) (ℓ : Nat) (obs : List Choice → Obs)
    (A : Adversary) : Prop :=
  ∀ h h', ReachedF fresh decl u₀ A h → ReachedF fresh decl u₀ A h' → obs h = obs h' → PickMatch ℓ (A h) (A h')

/-- Two adversaries make the same choices on histories they reach with the same observation: they differ
    only in secret payloads. -/
def Adversary.SameLowF {Obs : Type} (fresh : Bool) (decl : Decl) (u₀ : CSys) (ℓ : Nat) (obs : List Choice → Obs)
    (A A' : Adversary) : Prop :=
  ∀ h h', ReachedF fresh decl u₀ A h → ReachedF fresh decl u₀ A' h' → obs h = obs h' → PickMatch ℓ (A h) (A' h')

/-- Noninterference in probability at level `ℓ` for the observation `obs` of a run: any two valid adversaries
    that decide from what the observer sees and make the same choices on what it sees give every set of
    observations the same probability after every number of steps. The declared weights are positive
    (without that clause a zero-sum weight collapses every probability past a draw to `0`), each
    adversary lets a random answer arrive at most once per ask only under row 17, and the
    probabilities are those of the field-dependent draw (`probOfF hw.freshRandom`): a random
    answer's payload is drawn afresh only under row 17, and is the adversary's choice without it, as
    in `ProbGuarantees`. All premises speak of the same `ReachedF hw.freshRandom` histories. -/
def ProbNoninterferent {Obs : Type} (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (ℓ : Nat)
    (obs : List Choice → Obs) : Prop :=
  (∀ q ws, decl.random q = ws → ws ≠ [] → 0 < ws.sum) ∧
  ∀ A A', A.ValidF hw.freshRandom code decl hw u₀ → A'.ValidF hw.freshRandom code decl hw u₀ →
    (hw.freshRandom = true → A.OncePerAskF hw.freshRandom decl u₀) →
    (hw.freshRandom = true → A'.OncePerAskF hw.freshRandom decl u₀) →
    A.BlindAtF hw.freshRandom decl u₀ ℓ obs → A'.BlindAtF hw.freshRandom decl u₀ ℓ obs →
    A.SameLowF hw.freshRandom decl u₀ ℓ obs A' →
    ∀ k (T : Obs → Prop), probOfF hw.freshRandom decl u₀ A (fun h => T (obs h)) k =
      probOfF hw.freshRandom decl u₀ A' (fun h => T (obs h)) k

end Gabbro.Core.Ref
