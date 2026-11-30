module

public import Core.Sicherheit.Base.Impl.System.Event
public import Core.Sicherheit.Base.Registry

/-
  The four group extension points. A rule relates a source system, the event it emits and the
  successor system. Each field starts as the closed `False` relation; a group agent replaces only
  its own fields with real rules by a record update on `GroupRules.empty`. Fields are structure data,
  never axioms, so a rule change is a checked edit and every remaining empty field stays visibly empty.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- One group rule: source system, emitted event (if any), successor system. -/
abbrev GroupRule := BaseSystem → Option BaseEvent → BaseSystem → Prop

/-- The closed empty rule, used for every field of the scaffold. -/
def noRule : GroupRule := fun _ _ _ => False

/-- One relation per non-core constructor of the base register. -/
structure GroupRules where
  letRegion : GroupRule
  allocRegion : GroupRule
  freeRegion : GroupRule
  load : GroupRule
  store : GroupRule
  swap : GroupRule
  cas : GroupRule
  fetchAdd : GroupRule
  fence : GroupRule
  confirm : GroupRule
  publish : GroupRule
  grant : GroupRule
  lend : GroupRule
  takeBack : GroupRule
  lockAcquire : GroupRule
  lockRelease : GroupRule
  waitCondition : GroupRule
  spawn : GroupRule
  join : GroupRule
  ask : GroupRule
  consumeAnswer : GroupRule
  emit : GroupRule
  release : GroupRule
  deviceRead : GroupRule
  deviceWrite : GroupRule
  deviceFallibleRead : GroupRule
  deviceTransition : GroupRule
  deviceConsume : GroupRule
  deviceLend : GroupRule
  deviceTakeBack : GroupRule
  map : GroupRule
  unmap : GroupRule
  protect : GroupRule
  flush : GroupRule
  stateDecl : GroupRule
  jump : GroupRule
  jumpLong : GroupRule
  entryDecl : GroupRule
  waitInterrupt : GroupRule
  stopCore : GroupRule
  suspendSystem : GroupRule
  suspendCore : GroupRule
  resumeArrival : GroupRule
  persist : GroupRule
  protectedRead : GroupRule
  redundantCompare : GroupRule
  lane : GroupRule
  barrier : GroupRule
  specialCell : GroupRule
  clockRead : GroupRule
  keyCreate : GroupRule
  nonceCreate : GroupRule
  wrap : GroupRule
  measure : GroupRule
  attest : GroupRule
  eraseHigh : GroupRule

namespace GroupRules

/-- No group rule has been filled in yet. -/
def empty : GroupRules where
  letRegion := noRule
  allocRegion := noRule
  freeRegion := noRule
  load := noRule
  store := noRule
  swap := noRule
  cas := noRule
  fetchAdd := noRule
  fence := noRule
  confirm := noRule
  publish := noRule
  grant := noRule
  lend := noRule
  takeBack := noRule
  lockAcquire := noRule
  lockRelease := noRule
  waitCondition := noRule
  spawn := noRule
  join := noRule
  ask := noRule
  consumeAnswer := noRule
  emit := noRule
  release := noRule
  deviceRead := noRule
  deviceWrite := noRule
  deviceFallibleRead := noRule
  deviceTransition := noRule
  deviceConsume := noRule
  deviceLend := noRule
  deviceTakeBack := noRule
  map := noRule
  unmap := noRule
  protect := noRule
  flush := noRule
  stateDecl := noRule
  jump := noRule
  jumpLong := noRule
  entryDecl := noRule
  waitInterrupt := noRule
  stopCore := noRule
  suspendSystem := noRule
  suspendCore := noRule
  resumeArrival := noRule
  persist := noRule
  protectedRead := noRule
  redundantCompare := noRule
  lane := noRule
  barrier := noRule
  specialCell := noRule
  clockRead := noRule
  keyCreate := noRule
  nonceCreate := noRule
  wrap := noRule
  measure := noRule
  attest := noRule
  eraseHigh := noRule

/-- The rule registered for a construct name; core names keep the closed empty rule because their
    rules live in `BaseStep`, not in `GroupRules`. -/
def rule (rules : GroupRules) : BName → GroupRule
  | .letRegion => rules.letRegion
  | .allocRegion => rules.allocRegion
  | .freeRegion => rules.freeRegion
  | .load => rules.load
  | .store => rules.store
  | .swap => rules.swap
  | .cas => rules.cas
  | .fetchAdd => rules.fetchAdd
  | .fence => rules.fence
  | .confirm => rules.confirm
  | .publish => rules.publish
  | .grant => rules.grant
  | .lend => rules.lend
  | .takeBack => rules.takeBack
  | .lockAcquire => rules.lockAcquire
  | .lockRelease => rules.lockRelease
  | .waitCondition => rules.waitCondition
  | .spawn => rules.spawn
  | .join => rules.join
  | .ask => rules.ask
  | .consumeAnswer => rules.consumeAnswer
  | .emit => rules.emit
  | .release => rules.release
  | .deviceRead => rules.deviceRead
  | .deviceWrite => rules.deviceWrite
  | .deviceFallibleRead => rules.deviceFallibleRead
  | .deviceTransition => rules.deviceTransition
  | .deviceConsume => rules.deviceConsume
  | .deviceLend => rules.deviceLend
  | .deviceTakeBack => rules.deviceTakeBack
  | .map => rules.map
  | .unmap => rules.unmap
  | .protect => rules.protect
  | .flush => rules.flush
  | .stateDecl => rules.stateDecl
  | .jump => rules.jump
  | .jumpLong => rules.jumpLong
  | .entryDecl => rules.entryDecl
  | .waitInterrupt => rules.waitInterrupt
  | .stopCore => rules.stopCore
  | .suspendSystem => rules.suspendSystem
  | .suspendCore => rules.suspendCore
  | .resumeArrival => rules.resumeArrival
  | .persist => rules.persist
  | .protectedRead => rules.protectedRead
  | .redundantCompare => rules.redundantCompare
  | .lane => rules.lane
  | .barrier => rules.barrier
  | .specialCell => rules.specialCell
  | .clockRead => rules.clockRead
  | .keyCreate => rules.keyCreate
  | .nonceCreate => rules.nonceCreate
  | .wrap => rules.wrap
  | .measure => rules.measure
  | .attest => rules.attest
  | .eraseHigh => rules.eraseHigh
  | _ => noRule

/-- The scaffold admits no group step: every empty rule is literally `False`. -/
theorem emptyRule_absurd (name : BName) (s t : BaseSystem) (e : Option BaseEvent) :
    ¬ empty.rule name s e t := by
  cases name <;> simp only [rule, empty, noRule, not_false_eq_true]

end GroupRules

end Gabbro.Core.Base.Impl
