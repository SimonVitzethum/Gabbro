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

/-- A region ceiling: a bounded region refuses when full, an open region stays admitted because
    its provider's contract carries freshness. -/
inductive BRegionPolicy where
  | bounded
  | open
  deriving DecidableEq, Repr

end Gabbro.Core.Base
