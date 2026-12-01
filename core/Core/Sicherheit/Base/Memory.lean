module

@[expose] public section

namespace Gabbro.Core.Base

/-- Where an ordered access applies. The checker decides the scope from the held authority; it is
    written here as a base-level index, not resolved by a runtime check. -/
inductive BAccessScope where
  | ownedRegion
  | sharedRegion
  | deviceWindow
  deriving DecidableEq, Repr

/-- A region ceiling: a bounded region refuses when full, an open region stays admitted
    with boundary-checked handover — the handed-out slot is disjoint from every held region
    by the monotone counter (`FrischDisjunktAussage`) and first reads observe zero through
    the boundary rule (`ErstleseNullAussage`). No provider contract contributes. -/
inductive BRegionPolicy where
  | bounded
  | open
  deriving DecidableEq, Repr

end Gabbro.Core.Base
