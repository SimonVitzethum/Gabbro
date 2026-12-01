module

import Mathlib.Data.List.Nodup

/-
  The registration vocabulary of the base calculus (PERFECT-MODEL §3.1). A `BName` is one closed
  name per base construct; `Base.constructors` is the decide-free enumeration of all names into
  register rows. `Base.BStmt.entry` maps a statement to its row; `entry_covers` is proved in
  `Core/Base/Syntax.lean`.
-/

@[expose] public section

namespace Gabbro.Core.Base

/-- The construction family a base construct belongs to. -/
inductive BGroup where
  | stmt
  | core
  | memory
  | concurrency
  | external
  | security
  deriving DecidableEq, Repr

/-- One closed name per construct of the base calculus, in declaration order. -/
inductive BName where
  | empty
  | seq
  | letImmutable
  | letMutable
  | letMutableValue
  | assign
  | assignField
  | ite
  | variantMatch
  | optionMatch
  | whileMeasure
  | forRange
  | forever
  | callDirect
  | callIndirect
  | returnValue
  | returnVoid
  | break
  | letTuple
  | letOption
  | letRegion
  | allocRegion
  | freeRegion
  | load
  | store
  | swap
  | cas
  | fetchAdd
  | fence
  | confirm
  | publish
  | grant
  | lend
  | takeBack
  | lockAcquire
  | lockRelease
  | waitCondition
  | spawn
  | join
  | ask
  | consumeAnswer
  | emit
  | release
  | deviceRead
  | deviceWrite
  | deviceFallibleRead
  | deviceTransition
  | deviceConsume
  | deviceLend
  | deviceTakeBack
  | map
  | unmap
  | protect
  | flush
  | stateDecl
  | jump
  | jumpLong
  | entryDecl
  | waitInterrupt
  | stopCore
  | suspendSystem
  | suspendCore
  | resumeArrival
  | persist
  | protectedRead
  | redundantCompare
  | lane
  | barrier
  | specialCell
  | clockRead
  | keyCreate
  | nonceCreate
  | wrap
  | measure
  | attest
  | eraseHigh
  | bindCall
  | returnOption
  | narrowElse
  deriving DecidableEq, Repr

/-- A register row: the construct name, its group and the surface forms that translate to it. -/
structure ConstructorEntry where
  name : BName
  group : BGroup
  sources : List String
  deriving DecidableEq, Repr

namespace BName

/-- The decide-free enumeration of every construct name. -/
def all : List BName :=
  [.empty, .seq,
   .letImmutable, .letMutable, .letMutableValue, .assign, .assignField, .ite, .variantMatch,
   .optionMatch, .whileMeasure, .forRange, .forever, .callDirect, .callIndirect,
   .returnValue, .returnVoid, .break, .letTuple, .letOption,
   .letRegion, .allocRegion, .freeRegion, .load, .store, .swap, .cas, .fetchAdd, .fence,
   .confirm, .publish, .grant, .lend, .takeBack,
   .lockAcquire, .lockRelease, .waitCondition, .spawn, .join,
   .ask, .consumeAnswer, .emit, .release, .deviceRead, .deviceWrite, .deviceFallibleRead,
   .deviceTransition, .deviceConsume, .deviceLend, .deviceTakeBack, .map, .unmap, .protect,
   .flush, .stateDecl, .jump, .jumpLong, .entryDecl, .waitInterrupt, .stopCore,
   .suspendSystem, .suspendCore, .resumeArrival, .persist, .protectedRead, .redundantCompare,
   .lane, .barrier, .specialCell, .clockRead,
    .keyCreate, .nonceCreate, .wrap, .measure, .attest, .eraseHigh,
    .bindCall, .returnOption, .narrowElse]

/-- Every closed construct name occurs in the enumeration. Proved by structural case analysis,
    never by evaluating a decision procedure over the enumeration. -/
theorem mem_all (name : BName) : name ∈ all := by
  cases name <;> simp only [all, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]

end BName

namespace Base

/-- The single row assigned to each construct name. Surface sources name the present `Stmt`,
    `Befehl` and low-level forms that translate to that base construct. -/
def entryFor : BName → ConstructorEntry
  | .empty => ⟨.empty, .stmt, ["Stmt:empty block", "Befehl:blockEnde"]⟩
  | .seq => ⟨.seq, .stmt, ["Stmt:Block.step"]⟩
  | .letImmutable => ⟨.letImmutable, .core, ["Stmt.letValue", "Befehl.binden"]⟩
  | .letMutable => ⟨.letMutable, .core, ["Stmt.letMutable", "Befehl.bindeWert"]⟩
  | .letMutableValue => ⟨.letMutableValue, .core, ["Stmt.letMutableValue"]⟩
  | .assign => ⟨.assign, .core, ["Stmt.assignVar", "Befehl.zuweisen"]⟩
  | .assignField => ⟨.assignField, .core, ["Stmt.assignField", "Befehl.setzeRecordFeld"]⟩
  | .ite => ⟨.ite, .core, ["Stmt.ite", "Befehl.springeWenn"]⟩
  | .variantMatch => ⟨.variantMatch, .core, ["Stmt.variantMatch", "Befehl.waehleVariante"]⟩
  | .optionMatch => ⟨.optionMatch, .core, ["Carrier.Option.optionMatchForm", "Befehl.optionIstBesetzt"]⟩
  | .whileMeasure => ⟨.whileMeasure, .core, ["Stmt.whileBounded", "Befehl.pruefeMass", "Befehl.whileTest"]⟩
  | .forRange => ⟨.forRange, .core, ["Stmt.forRange", "Befehl.forAnfang", "Befehl.forTest"]⟩
  | .forever => ⟨.forever, .core, ["Stmt.forever"]⟩
  | .callDirect => ⟨.callDirect, .core, ["Stmt.directCall", "Befehl.rufe"]⟩
  | .callIndirect => ⟨.callIndirect, .core, ["Befehl.rufe (function value)"]⟩
  | .returnValue => ⟨.returnValue, .core, ["Stmt.ret", "Befehl.zurueck"]⟩
  | .returnVoid => ⟨.returnVoid, .core, ["Stmt.retVoid", "Befehl.rueckVoid"]⟩
  | .break => ⟨.break, .core, ["Stmt.whileBounded.overflow", "Befehl.zurueckSprung"]⟩
  | .letTuple => ⟨.letTuple, .core, ["Stmt.tupleBind", "Befehl.bindeTupel"]⟩
  | .letOption => ⟨.letOption, .core, ["Stmt.letOption", "Befehl.optionIstBesetzt"]⟩
  | .letRegion => ⟨.letRegion, .memory, ["Stmt.letRegion", "Befehl.bindeRegion"]⟩
  | .allocRegion => ⟨.allocRegion, .memory, ["Ref.Step.alloc", "MemForm.newSpace"]⟩
  | .freeRegion => ⟨.freeRegion, .memory, ["Ref.Step.free", "Befehl.blockEnde"]⟩
  | .load => ⟨.load, .memory, ["Access.load", "Zugriffsform.lade", "Ref.Step.access"]⟩
  | .store => ⟨.store, .memory, ["Access.store", "Zugriffsform.speichere"]⟩
  | .swap => ⟨.swap, .memory, ["Access.swap", "Zugriffsform.tausche"]⟩
  | .cas => ⟨.cas, .memory, ["Access.vergleicheTausche", "Zugriffsform.vergleicheTausche"]⟩
  | .fetchAdd => ⟨.fetchAdd, .memory, ["Access.holeUndAddiere", "Zugriffsform.holeUndAddiere"]⟩
  | .fence => ⟨.fence, .memory, ["Access.zaun", "Zugriffsform.zaun", "Ref.Step.access (order fence)"]⟩
  | .confirm => ⟨.confirm, .memory, ["Access.erwarte", "Zugriffsform.erwarte"]⟩
  | .publish => ⟨.publish, .memory, ["Access.veroeffentliche", "Zugriffsform.veroeffentliche"]⟩
  | .grant => ⟨.grant, .memory, ["Ref.Step.grant", "LowLevel.Proofs.DeviceLend"]⟩
  | .lend => ⟨.lend, .memory, ["LowLevel.DeviceLoan.LendSource", "DeviceLoan.revoke"]⟩
  | .takeBack => ⟨.takeBack, .memory, ["LowLevel.DeviceLoan.TakeBackSource", "DeviceLoan.takeBack"]⟩
  | .lockAcquire => ⟨.lockAcquire, .concurrency, ["Maschine.Schritte.SperrAktion.nehmen"]⟩
  | .lockRelease => ⟨.lockRelease, .concurrency, ["Maschine.Schritte.SperrAktion.geben"]⟩
  | .waitCondition => ⟨.waitCondition, .concurrency, ["Maschine.Schritte.Aktion.warte"]⟩
  | .spawn => ⟨.spawn, .concurrency, ["Fadenform.starte", "Befehl.faden"]⟩
  | .join => ⟨.join, .concurrency, ["Fadenform.verbinde", "Befehl.faden"]⟩
  | .ask => ⟨.ask, .external, ["Aussenfrageform.frage", "Befehl.aussen"]⟩
  | .consumeAnswer => ⟨.consumeAnswer, .external, ["Aussenfrageform.verbrauche"]⟩
  | .emit => ⟨.emit, .external, ["Stmt.emit", "Befehl.emit"]⟩
  | .release => ⟨.release, .external, ["Stmt.release", "Befehl.release"]⟩
  | .deviceRead => ⟨.deviceRead, .external, ["LowLevel.DeviceSyntax.Source.read"]⟩
  | .deviceWrite => ⟨.deviceWrite, .external, ["LowLevel.DeviceSyntax.Source.write"]⟩
  | .deviceFallibleRead => ⟨.deviceFallibleRead, .external, ["LowLevel.DeviceSyntax.Source.fallibleRead"]⟩
  | .deviceTransition => ⟨.deviceTransition, .external, ["LowLevel.DeviceSyntax.Source.transition"]⟩
  | .deviceConsume => ⟨.deviceConsume, .external, ["LowLevel.DeviceSyntax.Source.consume"]⟩
  | .deviceLend => ⟨.deviceLend, .external, ["LowLevel.DeviceLoan.LendSource"]⟩
  | .deviceTakeBack => ⟨.deviceTakeBack, .external, ["LowLevel.DeviceLoan.TakeBackSource"]⟩
  | .map => ⟨.map, .external, ["MemForm.mapSpace", "MemForm.newSpace"]⟩
  | .unmap => ⟨.unmap, .external, ["MemForm.unmapSpace", "MemForm.unmapIoSpace"]⟩
  | .protect => ⟨.protect, .external, ["MemForm.protectSpace"]⟩
  | .flush => ⟨.flush, .external, ["MemForm.flushSpace", "MemForm.flushIoSpace"]⟩
  | .stateDecl => ⟨.stateDecl, .external, ["ExecForm.stateDecl"]⟩
  | .jump => ⟨.jump, .external, ["ExecForm.jump"]⟩
  | .jumpLong => ⟨.jumpLong, .external, ["ExecForm.jumpLong"]⟩
  | .entryDecl => ⟨.entryDecl, .external, ["ExecForm.entryDecl"]⟩
  | .waitInterrupt => ⟨.waitInterrupt, .external, ["ExecForm.waitInterrupt"]⟩
  | .stopCore => ⟨.stopCore, .external, ["ExecForm.stopCore"]⟩
  | .suspendSystem => ⟨.suspendSystem, .external, ["ExecForm.suspendSystem"]⟩
  | .suspendCore => ⟨.suspendCore, .external, ["ExecForm.suspendCore"]⟩
  | .resumeArrival => ⟨.resumeArrival, .external, ["ExecForm.resumeArrival"]⟩
  | .persist => ⟨.persist, .external, ["Katalog.Dauerhaft.PersistEreignis"]⟩
  | .protectedRead => ⟨.protectedRead, .external, ["Inventory.Further.fault.block"]⟩
  | .redundantCompare => ⟨.redundantCompare, .external, ["Inventory.Further.m6f"]⟩
  | .lane => ⟨.lane, .external, ["Inventory.LowLevel.L19 grid/group/lane"]⟩
  | .barrier => ⟨.barrier, .external, ["Inventory.LowLevel.L19 group.barrier"]⟩
  | .specialCell => ⟨.specialCell, .external, ["Inventory.LowLevel.L19 mma/ray-tracing cells"]⟩
  | .clockRead => ⟨.clockRead, .external, ["ExecForm.cpuCycles", "Ref.Step.clockRead"]⟩
  | .keyCreate => ⟨.keyCreate, .security, ["Ref.Kind.key", "Inventory.Offen.further.crypto.nonce"]⟩
  | .nonceCreate => ⟨.nonceCreate, .security, ["Ref.Kind.nonce", "Inventory.Offen.further.crypto.nonce"]⟩
  | .wrap => ⟨.wrap, .security, ["Ref.Step.crypto", "Inventory.Offen.further.crypto.wrap"]⟩
  | .measure => ⟨.measure, .security, ["ExecForm.measure", "Ref.Step.crypto"]⟩
  | .attest => ⟨.attest, .security, ["ExecForm.attest", "Katalog.Rows.Attestation"]⟩
  | .eraseHigh => ⟨.eraseHigh, .security, ["Ref.Properties.erasureAt", "Befehl.release"]⟩
  | .bindCall => ⟨.bindCall, .core, ["Stmt.bindDirect"]⟩
  | .returnOption => ⟨.returnOption, .core, ["Stmt.retOption"]⟩
  | .narrowElse => ⟨.narrowElse, .core, ["Stmt.narrowElse"]⟩

/-- The rows of the register, in one-to-one correspondence with `BName.all`. -/
def constructors : List ConstructorEntry := BName.all.map entryFor

theorem entryFor_name (name : BName) : (entryFor name).name = name := by
  cases name <;> rfl

theorem entryFor_injective : Function.Injective entryFor := by
  intro a b equal
  have h := congrArg ConstructorEntry.name equal
  simpa only [entryFor_name] using h

theorem constructors_nodup : constructors.Nodup := by
  exact List.Nodup.map entryFor_injective (by
    simp only [BName.all, List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      List.nodup_nil, not_or, not_false_eq_true, reduceCtorEq, and_true, true_and,
      eq_self, true_or, false_or, or_true, or_false])

/-- Every row is the registered row of its name; the enumeration is complete by construction. -/
theorem constructors_complete (name : BName) : entryFor name ∈ constructors := by
  exact List.mem_map_of_mem (BName.mem_all name)

end Base

end Gabbro.Core.Base
