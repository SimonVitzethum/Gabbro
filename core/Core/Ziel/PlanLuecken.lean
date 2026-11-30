/-
  File:      core/Core/Ziel/PlanLuecken.lean
  Subject:   Statement-only records of the goal corollaries that PLAN-COMPILER-READY lists but the model does
             not yet state: B10 (`GabbroVerbundAussage`), B28 (`gabbro_portable`), B35 (`gabbro_deterministic`),
             B40 (`gabbro_dp`), C10 (`exec_refines_base`, `impl_den`) and C13 (`gabbro_diverse`).

  Each declaration is a Prop with the goal theorem `GabbroZielForm R` as an explicit premise. It is therefore an
  OPEN OBLIGATION, not a proof and not a tautology: the goal premise is the work still owed, and the conclusion
  is stated with the frame fields that exist today. Where a plan row names a notion absent from `Rahmen`
  (target neutrality, the effect trace, a privacy budget, the base calculus, a diversity seed) the comment names
  the missing model piece exactly; the statement records the part expressible over the present frame so the gap
  is pinned and visible. `PlanLueckenAussage` is the single pin root that covers all of them.
 -/
module

public import Core.Ziel.Korrektheit.Instanz
public import Core.Ziel.Korrektheit.Zusammensetzung

@[expose] public section

namespace Gabbro.Core.Ziel

open Gabbro.Core

/-- B28 (`gabbro_portable`, PERFECT-MODEL §2.3): on one accepted unit, two hardware-core runs whose hardware
    histories and ideal witnesses agree have equivalent low observations. Open: the frame has no `TargetNeutral`,
    `SameAnswers`, `SameChoices` or ordered `Effects`; equal hardware history and equal ideal witness are the
    present-frame surrogates. The full row needs those four fields added to `Rahmen` (Core/Ziel/Form.lean) and the
    corollary proved from `GabbroZielForm R` and `Bestimmt`. -/
def GabbroPortableAussage (R : Rahmen) : Prop :=
  GabbroZielForm R →
    ∀ a E, R.Bezeichnet a E → R.Akzeptiert E →
      ∀ H₁ H₂ ρ₁ ρ₂ ι₁ ι₂,
        R.HardwareCore (R.katalog E) H₁ → R.HardwareCore (R.katalog E) H₂ →
        R.LaeufeCore E H₁ ρ₁ → R.LaeufeCore E H₂ ρ₂ →
        R.IdealLaeufe E ι₁ → R.IdealLaeufe E ι₂ →
        R.hw ρ₁ = R.hw ρ₂ → ι₁ = ι₂ →
        R.NiedrigAequiv E (R.NiedrigeBeob E ρ₁) (R.NiedrigeBeob E ρ₂)

/-- B35 (`gabbro_deterministic`, PERFECT-MODEL §2.6): a determined accepted unit has the same low observation on
    every hardware-core run with the same hardware history and ideal witness. Open: the frame has no parallel-block
    form, so `Bestimmt E` is the present-frame surrogate for the checked disjoint parallel block. The full row
    needs a block-state projection in `Rahmen` and the schedule-independence proof from `Bestimmt`. -/
def GabbroDeterministicAussage (R : Rahmen) : Prop :=
  GabbroZielForm R →
    ∀ a E, R.Bezeichnet a E → R.Akzeptiert E → R.Bestimmt E →
      ∀ H ρ₁ ρ₂ ι,
        R.HardwareCore (R.katalog E) H →
        R.LaeufeCore E H ρ₁ → R.LaeufeCore E H ρ₂ → R.IdealLaeufe E ι →
        R.hw ρ₁ = R.hw ρ₂ →
        R.NiedrigAequiv E (R.NiedrigeBeob E ρ₁) (R.NiedrigeBeob E ρ₂)

/-- B40 (`gabbro_dp`, PERFECT-MODEL §2.6): two accepted units with the same low observation admit low-equivalent
    runs — the statement shape that a differential-privacy budget instantiates. Open: the frame has no random
    source, probability semantics or privacy budget; the full row needs a `Budget` field and a probabilistic
    lifting in `Rahmen` (M9P), after which this shape is refined to the epsilon-bound clause. -/
def GabbroDifferentialPrivacyAussage (R : Rahmen) : Prop :=
  GabbroZielForm R →
    ∀ a E, R.Bezeichnet a E → R.Akzeptiert E →
      ∀ H ρ₁ ρ₂, R.HardwareCore (R.katalog E) H →
        R.LaeufeCore E H ρ₁ → R.LaeufeCore E H ρ₂ →
        R.NiedrigGleich E (R.start ρ₁) (R.start ρ₂) →
        R.NiedrigAequiv E (R.NiedrigeBeob E ρ₁) (R.NiedrigeBeob E ρ₂)

/-- B10 (`GabbroZielVerbund`, PLAN-COMPILER-READY row B10): the compound goal over linked accepted units — the
    ideal witness determined and progressing for every accepted unit, with low observations compatible across
    the link. Open: the frame has no accumulator fold, ownership marks or arenas, and no `Q` shared-axiom
    equality; the present statement records the per-unit determinacy/progress bundle the compound must contain.
    The full row needs those four fields added to `Rahmen` and the link fold proved. -/
def GabbroVerbundAussage (R : Rahmen) : Prop :=
  GabbroZielForm R →
    ∀ a E, R.Bezeichnet a E → R.Akzeptiert E → R.Bestimmt E ∧ R.IdealFortschritt E

/-- C10 (`exec_refines_base`, PLAN-COMPILER-READY row C10): the pc-based runtime machine refines a structured
    base calculus defined independently of the elaborator; over the frame this is the determinacy of the ideal
    meaning that the refinement preserves. Open: `core/` has no `Base` AST or `Den` denotational semantics; the
    present statement records the frame-level obligation the full row must imply. The full row needs `Base`,
    `exec_refines_base` and `impl_den` as pinned definitions (M4/M6). -/
def ExecRefinesBaseAussage (R : Rahmen) : Prop :=
  GabbroZielForm R → ∀ a E, R.Bezeichnet a E → R.Akzeptiert E → R.Bestimmt E

/-- C10 (`impl_den`, PLAN-COMPILER-READY row C10): the operational and the denotational semantics of each base
    construct agree; over the frame this is again carried by the ideal meaning's determinacy. Open: `Den` does
    not exist yet; this statement is held open by the same missing base calculus as `ExecRefinesBaseAussage`
    and is not claimed proved. -/
def ImplDenAussage (R : Rahmen) : Prop :=
  ExecRefinesBaseAussage R

/-- C13 (`gabbro_diverse`, PLAN-COMPILER-READY row C13): two images built from one source under two diversity
    seeds refine the same ideal meaning. Open: there is no compiler image function or seed in the model; the
    present statement requires that both images, when they exist as elaborated units of the pinned frame, are
    refined-compatible. The full row needs a seeded image function and the four parts (a)-(d) of C13 (M12). -/
def GabbroDiverseAussage (R : Rahmen) : Prop :=
  GabbroZielForm R →
    ∀ a E, R.Bezeichnet a E → R.Akzeptiert E →
      ∀ H ρ₁ ρ₂ ι₁ ι₂,
        R.HardwareCore (R.katalog E) H →
        R.LaeufeCore E H ρ₁ → R.LaeufeCore E H ρ₂ →
        R.IdealLaeufe E ι₁ → R.IdealLaeufe E ι₂ → ι₁ = ι₂ →
        R.NiedrigAequiv E (R.NiedrigeBeob E ρ₁) (R.NiedrigeBeob E ρ₂)

/-- The pin root that covers every plan-gap statement: the conjunction of the six rows. It states the obligations
    jointly; it is not a theorem and none of its conjuncts is claimed proved. -/
def PlanLueckenAussage (R : Rahmen) : Prop :=
  GabbroPortableAussage R ∧ GabbroDeterministicAussage R ∧
  GabbroDifferentialPrivacyAussage R ∧ GabbroVerbundAussage R ∧
  GabbroDiverseAussage R ∧ ExecRefinesBaseAussage R ∧ ImplDenAussage R

end Gabbro.Core.Ziel
