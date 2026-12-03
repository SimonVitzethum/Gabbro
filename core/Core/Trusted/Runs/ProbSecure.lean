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

/-- What the observer at level `ℓ` sees of one step: the step with the program's data and every secret
    payload hidden, and the program's timeline after it. -/
def lowView (ℓ : Nat) (ch : Choice) : Option CEv × List (Ctx × Nat) :=
  (match ch.1 with
    | some (.act c (some (.alloc _ base _ _ k _ _ _ _)) v) =>
      some (.act c (some (.alloc c base 0 0 k 0 0 (fun _ => none) false)) v)
    | some (.act c _ v) => some (.act c none v)
    | some (.env (.recv c m)) => if Flows m.label ℓ then ch.1 else some (.env (.recv c { m with payload := 0 }))
    | some (.env (.access c via ev a d)) =>
      if Flows ev.label ℓ then ch.1 else some (.env (.access c via { ev with value := 0 } a d))
    | e => e, ch.2.timeline)

/-- The adversary decides from what the observer at level `ℓ` sees: on histories it cannot tell apart it
    takes steps it cannot tell apart. -/
def Adversary.BlindAt (decl : Decl) (u₀ : CSys) (ℓ : Nat) (A : Adversary) : Prop :=
  ∀ h h', Reached decl u₀ A h → Reached decl u₀ A h' → h.map (lowView ℓ) = h'.map (lowView ℓ) →
    lowView ℓ (A h) = lowView ℓ (A h')

/-- Two adversaries pick the same as the observer at level `ℓ` sees it, on histories they reach that the
    observer cannot tell apart: they differ only in secret payloads. -/
def Adversary.SameLow (decl : Decl) (u₀ : CSys) (ℓ : Nat) (A A' : Adversary) : Prop :=
  ∀ h h', Reached decl u₀ A h → Reached decl u₀ A' h' → h.map (lowView ℓ) = h'.map (lowView ℓ) →
    lowView ℓ (A h) = lowView ℓ (A' h')

/-- Noninterference in probability at level `ℓ` for the observation `obs` of a run: any two valid adversaries
    that decide from the observer's view and pick the same as it sees give every set of observations the
    same probability after every number of steps. -/
def ProbNoninterferent {Obs : Type} (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (ℓ : Nat)
    (obs : List Choice → Obs) : Prop :=
  ∀ A A', A.Valid code decl hw u₀ → A'.Valid code decl hw u₀ → A.BlindAt decl u₀ ℓ → A'.BlindAt decl u₀ ℓ → A.SameLow decl u₀ ℓ A' →
    ∀ k (T : Obs → Prop), probOf decl u₀ A (fun h => T (obs h)) k = probOf decl u₀ A' (fun h => T (obs h)) k

end Gabbro.Core.Ref
