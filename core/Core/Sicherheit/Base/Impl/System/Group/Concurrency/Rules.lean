module

public import Core.Sicherheit.Base.Impl.System.Group.Concurrency.LocksProofs
public import Core.Sicherheit.Base.Impl.System.Group.Concurrency.SpawnJoin

/-
  The concurrency group's five fields. The record update sets only those fields; every other
  group's field is left as it was in `r`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- Fill only the five BConcurrency fields with the rules of this group. -/
def concurrencyRules (rank : Nat → Nat) (r : GroupRules) : GroupRules :=
  { r with
    lockAcquire := lockAcquireRule rank
    lockRelease := lockReleaseRule
    waitCondition := waitConditionRule rank
    spawn := spawnRule
    join := joinRule }

theorem concurrencyRules_lockAcquire (rank : Nat → Nat) (r : GroupRules) :
    (concurrencyRules rank r).rule .lockAcquire = lockAcquireRule rank := rfl

theorem concurrencyRules_lockRelease (rank : Nat → Nat) (r : GroupRules) :
    (concurrencyRules rank r).rule .lockRelease = lockReleaseRule := rfl

theorem concurrencyRules_waitCondition (rank : Nat → Nat) (r : GroupRules) :
    (concurrencyRules rank r).rule .waitCondition = waitConditionRule rank := rfl

theorem concurrencyRules_spawn (rank : Nat → Nat) (r : GroupRules) :
    (concurrencyRules rank r).rule .spawn = spawnRule := rfl

theorem concurrencyRules_join (rank : Nat → Nat) (r : GroupRules) :
    (concurrencyRules rank r).rule .join = joinRule := rfl

end Gabbro.Core.Base.Impl
