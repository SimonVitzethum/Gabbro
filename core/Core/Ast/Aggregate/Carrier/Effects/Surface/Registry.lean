module

public import Core.Ast.Aggregate.Carrier.Effects.Surface.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.SurfaceEffect

/-- The complete proved statement of the surface carrier-effect family. Every
    statement is proved; none of them is a premise of acceptance. -/
theorem surfaceEffectForm_aussage : SurfaceEffectFormAussage :=
  ⟨surfaceEffect_print, surfaceEffect_erfuellbar⟩

theorem surfaceEffect_aussage : SurfaceEffectAussage :=
  ⟨surfaceEffectForm_aussage, surfaceEffect_sound⟩

end Gabbro.Core.Ast.SurfaceEffect
