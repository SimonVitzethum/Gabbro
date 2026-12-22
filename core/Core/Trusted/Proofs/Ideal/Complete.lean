module

public import Core.Trusted.Axiomatic.Behaviour

/- Executions in which every context of the program that acted has ended. No guarantee reads this; it tells apart the
  witnesses of the determinism and handle premises. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Every context of the program that acted has ended, by itself or forced out. -/
def Execution.Complete (x : Execution) (outside : Ctx → Bool) : Prop :=
  ∀ c, outside c = false → (∃ i e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false) →
    ∃ i shp, x.event i = some (.endCtx c shp) ∨ ∃ c₀ hs shp, x.event i = some (.preempt c₀ c hs shp)

end Gabbro.Core.Axiomatic
