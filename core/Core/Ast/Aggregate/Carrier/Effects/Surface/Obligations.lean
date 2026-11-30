module

public import Core.Ast.Aggregate.Carrier.Effects.Surface.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.SurfaceEffect

open Gabbro.Core.Text Katalog

/-- Every form prints to exactly its canonical token production. -/
def SurfaceEffectPrintAussage : Prop :=
  ∀ (form : SEffektForm) (tree : SEffektTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Soundness. A name is never invented: every duty returned by resolution
    satisfies the specification read directly from the written tree and scope. -/
def SurfaceEffectSoundAussage : Prop :=
  ∀ (form : SEffektForm) (tree : SEffektTree form) (scope : SurfaceEffectScope),
    match resolveSurfaceEffect scope tree with
    | some duty => SurfaceEffectDuty.correct tree scope duty
    | none => True

/-- Non-degeneracy. Each of the fourteen forms has a written occurrence, an
    arrival scope and a duty that satisfy the specification jointly. -/
def SurfaceEffectErfuellbarAussage : Prop :=
  ∀ (form : SEffektForm), ∃ (tree : SEffektTree form) (scope : SurfaceEffectScope)
    (duty : SurfaceEffectDuty),
    SurfaceEffectDuty.correct tree scope duty ∧ resolveSurfaceEffect scope tree = some duty

/-- The complete proved statement of the surface carrier-effect family. -/
def SurfaceEffectFormAussage : Prop :=
  SurfaceEffectPrintAussage ∧ SurfaceEffectErfuellbarAussage

def SurfaceEffectAussage : Prop :=
  SurfaceEffectFormAussage ∧ SurfaceEffectSoundAussage

end Gabbro.Core.Ast.SurfaceEffect
