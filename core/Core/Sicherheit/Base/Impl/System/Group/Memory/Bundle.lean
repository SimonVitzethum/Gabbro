module

public import Core.Sicherheit.Base.Impl.System.Group.Memory.Rules

/-
  The record update that installs the memory group. Only the fourteen fields of this group are set;
  every other group rule is left exactly as the caller supplied it.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Memory

/-- Install the memory rules into a rule record, changing no field owned by another group. -/
def memoryRules (r : GroupRules) : GroupRules :=
  { r with
    letRegion := memLetRegionRule
    allocRegion := memAllocRegionRule
    freeRegion := memFreeRegionRule
    load := memLoadRule
    store := memStoreRule
    swap := memSwapRule
    cas := memCasRule
    fetchAdd := memFetchAddRule
    fence := memFenceRule
    confirm := memConfirmRule
    publish := memPublishRule
    grant := memGrantRule
    lend := memLendRule
    takeBack := memTakeBackRule }

/-- The memory group installed over the empty rule record. -/
def memGroupRules : GroupRules := memoryRules GroupRules.empty

end Gabbro.Core.Base.Impl.Memory
