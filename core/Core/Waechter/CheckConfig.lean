module
public meta import Lean
meta import Lean.Elab.Task
meta import Core.Ast.Inventory.Entries.ArrayIndex
meta import Core.Ast.Inventory.Entries.Arrays
meta import Core.Ast.Inventory.Entries.CarriersAndEffects
meta import Core.Ast.Inventory.Entries.Option
meta import Core.Ast.Inventory.Entries.OwnedRegionType
meta import Core.Ast.Inventory.Entries.PointerType
meta import Core.Ast.Inventory.Entries.Variants
meta import Core.Ast.Inventory.Entries.Records
meta import Core.Ast.Inventory.Entries.Tuples
meta import Core.Ast.Inventory.Entries.WrittenTypeStatements
meta import Core.Ast.Inventory.Entries.Text
meta import Core.Ast.Inventory.Entries.ScalarTypes
meta import Core.Ast.Expression.Index.Registry
meta import Core.Ast.LowLevel.Mem.Proofs.Entries
meta import Core.Ast.LowLevel.Iommu.SpaceEntry
meta import Core.Ast.LowLevel.Iommu.DiscoveryEntry
meta import Core.Ast.LowLevel.Iommu.AttachmentEntry
meta import Core.Ast.LowLevel.Iommu.FaultEntry
meta import Core.Ast.LowLevel.Iommu.Assign.AssignVmDeviceRegistry
meta import Core.Ast.LowLevel.Exec.Proofs.Entries
meta import Core.Ast.LowLevel.Exec.Irq.Entries
meta import Core.Ast.LowLevel.Cell.Proofs.Entries
meta import Core.Ast.LowLevel.Exec.Guest.Registry
meta import Core.Ast.LowLevel.Exec.World.Proofs.Entries
meta import Core.Ast.LowLevel.Proofs.RegionRegistry
meta import Core.Ast.Semantik.Runtime.Klasse.Pflichten
meta import Core.Ast.Semantik.Runtime.Atom.Aussagen
meta import Core.Ast.Semantik.Runtime.Faden.Aussagen
meta import Core.Ast.Semantik.Runtime.Faden.Offen
meta import Core.Ast.Semantik.Runtime.Faden.Beweise.Registry
meta import Core.Sicherheit.Crypto.Proofs.Entries
public meta import Core.Waechter.AussagePins
public meta import Core.Waechter.AussagenErweitert
public meta import Core.Waechter.Binder
public meta import Core.Waechter.Closing
public meta import Core.Waechter.Decision
public meta import Core.Waechter.Pins
public meta import Core.Waechter.PinTable
public meta import Core.Waechter.Registry
public meta import Core.Waechter.Safety
public meta import Core.Waechter.Semantics

open Lean Elab Command

namespace Gabbro.Core.Waechter

public meta def registry : Array RegistryFamily := #[
  ⟨`Gabbro.Core.Ast.LowLevel.VmExitTypeTree, `Gabbro.Core.Ast.LowLevel.vmExitSchema, #[
    (`Gabbro.Core.Ast.LowLevel.VmExitTypeTree.vmExit, `Gabbro.Core.Ast.LowLevel.vmExitEntry)], #[]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.GuestTree, `Gabbro.Core.Ast.LowLevel.guestEnterSurfaceSchema, #[
    (`Gabbro.Core.Ast.LowLevel.GuestTree.enterVm, `Gabbro.Core.Ast.LowLevel.guestEnterSurfaceEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestTree.injectInterrupt, `Gabbro.Core.Ast.LowLevel.guestInjectSurfaceEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestTree.copyVm, `Gabbro.Core.Ast.LowLevel.guestCopySurfaceEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestTree.createNestedVcpu, `Gabbro.Core.Ast.LowLevel.nestedVcpuSurfaceEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestTree.assignVmDevice, `Gabbro.Core.Ast.LowLevel.guestAssignSurfaceEntry)], #[]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.GuestInstruction, `Gabbro.Core.Ast.LowLevel.guestEnterCoreSchema, #[
    (`Gabbro.Core.Ast.LowLevel.GuestInstruction.assignVmDevice, `Gabbro.Core.Ast.LowLevel.guestAssignCoreEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestInstruction.enterVm, `Gabbro.Core.Ast.LowLevel.guestEnterCoreEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestInstruction.injectInterrupt, `Gabbro.Core.Ast.LowLevel.guestInjectCoreEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestInstruction.copyVm, `Gabbro.Core.Ast.LowLevel.guestCopyCoreEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestInstruction.createNestedVcpu, `Gabbro.Core.Ast.LowLevel.nestedVcpuCreateCoreEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestInstruction.enterNestedVm, `Gabbro.Core.Ast.LowLevel.nestedVcpuEnterCoreEntry)], #[]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.GuestRightTree, `Gabbro.Core.Ast.LowLevel.guestRightSurfaceSchema, #[
    (`Gabbro.Core.Ast.LowLevel.GuestRightTree.enterGuest, `Gabbro.Core.Ast.LowLevel.enterGuestEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestRightTree.entrySyscall, `Gabbro.Core.Ast.LowLevel.entrySyscallEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestRightTree.copyFromGuest, `Gabbro.Core.Ast.LowLevel.copyFromGuestEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestRightTree.copyToGuest, `Gabbro.Core.Ast.LowLevel.copyToGuestEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestRightTree.grantPorts, `Gabbro.Core.Ast.LowLevel.grantPortsEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestRightTree.grantDevice, `Gabbro.Core.Ast.LowLevel.grantDeviceEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestRightTree.grantCycles, `Gabbro.Core.Ast.LowLevel.grantCyclesEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestRightTree.grantRegister, `Gabbro.Core.Ast.LowLevel.grantRegisterEntry)], #[]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.MemTree, `Gabbro.Core.Ast.LowLevel.schemaMem, #[
    (`Gabbro.Core.Ast.LowLevel.MemTree.splitAt, `Gabbro.Core.Ast.LowLevel.splitAtEntry), (`Gabbro.Core.Ast.LowLevel.MemTree.regionAt, `Gabbro.Core.Ast.LowLevel.regionAtEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.splitPages, `Gabbro.Core.Ast.LowLevel.splitPagesEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.merge, `Gabbro.Core.Ast.LowLevel.mergeEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.newSpace, `Gabbro.Core.Ast.LowLevel.newSpaceEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.mapSpace, `Gabbro.Core.Ast.LowLevel.mapEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.protectSpace, `Gabbro.Core.Ast.LowLevel.protectEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.unmapSpace, `Gabbro.Core.Ast.LowLevel.unmapEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.flushSpace, `Gabbro.Core.Ast.LowLevel.flushEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.unmapIoSpace, `Gabbro.Core.Ast.LowLevel.unmapIoSpaceEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.flushIoSpace, `Gabbro.Core.Ast.LowLevel.flushIoSpaceEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.activateSpace, `Gabbro.Core.Ast.LowLevel.activateEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.newGuestSpace, `Gabbro.Core.Ast.LowLevel.newGuestSpaceEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.vmNew, `Gabbro.Core.Ast.LowLevel.vmNewEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.vmVcpu, `Gabbro.Core.Ast.LowLevel.vmVcpuEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.newIoSpace, `Gabbro.Core.Ast.LowLevel.newIoSpaceEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.ioGroupOf, `Gabbro.Core.Ast.LowLevel.ioGroupOfEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.attachIoGroup, `Gabbro.Core.Ast.LowLevel.attachIoGroupEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.dmaFaultEntry, `Gabbro.Core.Ast.LowLevel.dmaFaultEntryEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.deviceAt, `Gabbro.Core.Ast.LowLevel.deviceAtEntry)], #[]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.IrqTree, `Gabbro.Core.Ast.LowLevel.schemaIrq, #[
    (`Gabbro.Core.Ast.LowLevel.IrqTree.interruptsOff, `Gabbro.Core.Ast.LowLevel.interruptsOffEntry),
    (`Gabbro.Core.Ast.LowLevel.IrqTree.priorityAtLeast, `Gabbro.Core.Ast.LowLevel.priorityAtLeastEntry),
    (`Gabbro.Core.Ast.LowLevel.IrqTree.sendInterrupt, `Gabbro.Core.Ast.LowLevel.sendInterruptEntry),
    (`Gabbro.Core.Ast.LowLevel.IrqTree.routeLine, `Gabbro.Core.Ast.LowLevel.routeLineEntry),
    (`Gabbro.Core.Ast.LowLevel.IrqTree.timerSet, `Gabbro.Core.Ast.LowLevel.timerSetEntry),
    (`Gabbro.Core.Ast.LowLevel.IrqTree.watch, `Gabbro.Core.Ast.LowLevel.watchEntry),
    (`Gabbro.Core.Ast.LowLevel.IrqTree.debugEntry, `Gabbro.Core.Ast.LowLevel.debugEntryEntry),
    (`Gabbro.Core.Ast.LowLevel.IrqTree.step, `Gabbro.Core.Ast.LowLevel.stepEntry),
    (`Gabbro.Core.Ast.LowLevel.IrqTree.counterStart, `Gabbro.Core.Ast.LowLevel.counterStartEntry),
    (`Gabbro.Core.Ast.LowLevel.IrqTree.perfOverflowEntry, `Gabbro.Core.Ast.LowLevel.perfOverflowEntry)], #[]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.ExecTree, `Gabbro.Core.Ast.LowLevel.schemaExec, #[
    (`Gabbro.Core.Ast.LowLevel.ExecTree.stateDecl, `Gabbro.Core.Ast.LowLevel.stateDeclEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.jump, `Gabbro.Core.Ast.LowLevel.jumpEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.jumpLong, `Gabbro.Core.Ast.LowLevel.jumpLongEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.waitInterrupt, `Gabbro.Core.Ast.LowLevel.waitInterruptEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.stopCore, `Gabbro.Core.Ast.LowLevel.stopCoreEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.entryDecl, `Gabbro.Core.Ast.LowLevel.entryDeclEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.cpuCaps, `Gabbro.Core.Ast.LowLevel.cpuCapsEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.cpuCycles, `Gabbro.Core.Ast.LowLevel.cpuCyclesEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.measure, `Gabbro.Core.Ast.LowLevel.measureEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.attest, `Gabbro.Core.Ast.LowLevel.attestEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.suspendSystem, `Gabbro.Core.Ast.LowLevel.suspendSystemEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.suspendCore, `Gabbro.Core.Ast.LowLevel.suspendCoreEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.resumeArrival, `Gabbro.Core.Ast.LowLevel.resumeArrivalEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.cpuUpdateMicrocode, `Gabbro.Core.Ast.LowLevel.cpuUpdateMicrocodeEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.startCore, `Gabbro.Core.Ast.LowLevel.startCoreEntry)], #[]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.Tree, `Gabbro.Core.Ast.LowLevel.schema, #[
    (`Gabbro.Core.Ast.LowLevel.Tree.addressType, `Gabbro.Core.Ast.LowLevel.addressTypeTreeEntry),
    (`Gabbro.Core.Ast.LowLevel.Tree.regionAddress, `Gabbro.Core.Ast.LowLevel.regionAddressTreeEntry),
    (`Gabbro.Core.Ast.LowLevel.Tree.view, `Gabbro.Core.Ast.LowLevel.viewTreeEntry),
    (`Gabbro.Core.Ast.LowLevel.Tree.environment, `Gabbro.Core.Ast.LowLevel.environmentTreeEntry)], #[]⟩,
  ⟨`Gabbro.Core.Crypto.CryptoForm, `Gabbro.Core.Crypto.cryptoSchema, #[
    (`Gabbro.Core.Crypto.CryptoForm.keyOfPurpose, `Gabbro.Core.Crypto.keyOfPurposeEntry),
    (`Gabbro.Core.Crypto.CryptoForm.nonceFromCounter, `Gabbro.Core.Crypto.nonceFromCounterEntry),
    (`Gabbro.Core.Crypto.CryptoForm.nonceFromRandomRow, `Gabbro.Core.Crypto.nonceFromRandomRowEntry),
    (`Gabbro.Core.Crypto.CryptoForm.cryptoOperation, `Gabbro.Core.Crypto.cryptoOperationEntry),
    (`Gabbro.Core.Crypto.CryptoForm.ctEq, `Gabbro.Core.Crypto.ctEqEntry),
    (`Gabbro.Core.Crypto.CryptoForm.wrap, `Gabbro.Core.Crypto.wrapEntry),
    (`Gabbro.Core.Crypto.CryptoForm.algorithmFromCompileTime, `Gabbro.Core.Crypto.algorithmFromCompileTimeEntry),
    (`Gabbro.Core.Crypto.CryptoForm.algorithmFromAllowList, `Gabbro.Core.Crypto.algorithmFromAllowListEntry)], #[
    (`Gabbro.Core.Crypto.CryptoForm.purposeMismatch, `Gabbro.Core.Crypto.PurposeMismatchRefusedAussage),
    (`Gabbro.Core.Crypto.CryptoForm.macEquality, `Gabbro.Core.Crypto.MacEqualityRefusedAussage),
    (`Gabbro.Core.Crypto.CryptoForm.algorithmFromOutside, `Gabbro.Core.Crypto.OutsideAlgorithmRefusedAussage)]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.CellTree, `Gabbro.Core.Ast.LowLevel.cellSchema, #[
    (`Gabbro.Core.Ast.LowLevel.CellTree.mma, `Gabbro.Core.Ast.LowLevel.mmaEntry),
    (`Gabbro.Core.Ast.LowLevel.CellTree.mmaSparse, `Gabbro.Core.Ast.LowLevel.mmaSparseEntry),
    (`Gabbro.Core.Ast.LowLevel.CellTree.intersectBox, `Gabbro.Core.Ast.LowLevel.intersectBoxEntry),
    (`Gabbro.Core.Ast.LowLevel.CellTree.intersectTriangle, `Gabbro.Core.Ast.LowLevel.intersectTriangleEntry),
    (`Gabbro.Core.Ast.LowLevel.CellTree.traverse, `Gabbro.Core.Ast.LowLevel.traverseEntry),
    (`Gabbro.Core.Ast.LowLevel.CellTree.reorder, `Gabbro.Core.Ast.LowLevel.reorderEntry),
    (`Gabbro.Core.Ast.LowLevel.CellTree.sample, `Gabbro.Core.Ast.LowLevel.sampleEntry),
    (`Gabbro.Core.Ast.LowLevel.CellTree.gather, `Gabbro.Core.Ast.LowLevel.gatherEntry)], #[]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.WorldTree, `Gabbro.Core.Ast.LowLevel.worldSchema, #[
    (`Gabbro.Core.Ast.LowLevel.WorldTree.monitorState, `Gabbro.Core.Ast.LowLevel.monitorStateEntry),
    (`Gabbro.Core.Ast.LowLevel.WorldTree.monitorCall, `Gabbro.Core.Ast.LowLevel.monitorCallEntry),
    (`Gabbro.Core.Ast.LowLevel.WorldTree.returnToWorld, `Gabbro.Core.Ast.LowLevel.returnToWorldEntry),
    (`Gabbro.Core.Ast.LowLevel.WorldTree.resumeWorld, `Gabbro.Core.Ast.LowLevel.resumeWorldEntry),
    (`Gabbro.Core.Ast.LowLevel.WorldTree.protectPhysical, `Gabbro.Core.Ast.LowLevel.protectPhysicalEntry),
    (`Gabbro.Core.Ast.LowLevel.WorldTree.provideEnvironment, `Gabbro.Core.Ast.LowLevel.provideEnvironmentEntry)], #[]⟩,
  ⟨`Gabbro.Core.Ast.Expr, `Gabbro.Core.Ast.Semantik.exprSchema, #[
    (`Gabbro.Core.Ast.Expr.lit, `Gabbro.Core.Ast.Semantik.literalEntry),
    (`Gabbro.Core.Ast.Expr.binary, `Gabbro.Core.Ast.Semantik.binaryEntry),
    (`Gabbro.Core.Ast.Expr.trueLit, `Gabbro.Core.Ast.Semantik.trueLitEntry),
    (`Gabbro.Core.Ast.Expr.falseLit, `Gabbro.Core.Ast.Semantik.falseLitEntry),
    (`Gabbro.Core.Ast.Expr.variable, `Gabbro.Core.Ast.Semantik.variableEntry),
    (`Gabbro.Core.Ast.Expr.negativeLit, `Gabbro.Core.Ast.Semantik.negativeLitEntry),
    (`Gabbro.Core.Ast.Expr.neg, `Gabbro.Core.Ast.Semantik.negEntry),
    (`Gabbro.Core.Ast.Expr.not, `Gabbro.Core.Ast.Semantik.notValueEntry),
    (`Gabbro.Core.Ast.Expr.div, `Gabbro.Core.Ast.Semantik.divisionEntry),
    (`Gabbro.Core.Ast.Expr.compare, `Gabbro.Core.Ast.Semantik.comparisonEntry),
    (`Gabbro.Core.Ast.Expr.logic, `Gabbro.Core.Ast.Semantik.logicEntry) ], #[]⟩,
  ⟨`Gabbro.Core.Ast.Stmt, `Gabbro.Core.Ast.Semantik.stmtSchema, #[
    (`Gabbro.Core.Ast.Stmt.letValue, `Gabbro.Core.Ast.Semantik.letEntry),
    (`Gabbro.Core.Ast.Stmt.assignVar, `Gabbro.Core.Ast.Semantik.assignVarEntry),
    (`Gabbro.Core.Ast.Stmt.ret, `Gabbro.Core.Ast.Semantik.returnValueEntry),
    (`Gabbro.Core.Ast.Stmt.ite, `Gabbro.Core.Ast.Semantik.ifElseEntry),
    (`Gabbro.Core.Ast.Stmt.retVoid, `Gabbro.Core.Ast.Semantik.returnVoidEntry),
    (`Gabbro.Core.Ast.Stmt.letMutable, `Gabbro.Core.Ast.Semantik.mutableLocalEntry),
    (`Gabbro.Core.Ast.Stmt.directCall, `Gabbro.Core.Ast.Semantik.directCallEntry),
    (`Gabbro.Core.Ast.Stmt.bindDirect, `Gabbro.Core.Ast.Semantik.bindDirectEntry),
    (`Gabbro.Core.Ast.Stmt.whileBounded, `Gabbro.Core.Ast.Semantik.boundedWhileEntry),
    (`Gabbro.Core.Ast.Stmt.forRange, `Gabbro.Core.Ast.Semantik.forRangeEntry),
    (`Gabbro.Core.Ast.Stmt.forever, `Gabbro.Core.Ast.Semantik.foreverEntry),
    (`Gabbro.Core.Ast.Stmt.access, `Gabbro.Core.Ast.Semantik.accessEntry),
    (`Gabbro.Core.Ast.Stmt.emit, `Gabbro.Core.Ast.Semantik.emitEntry),
    (`Gabbro.Core.Ast.Stmt.release, `Gabbro.Core.Ast.Semantik.releaseEntry),
    (`Gabbro.Core.Ast.Stmt.narrowElse, `Gabbro.Core.Ast.Semantik.narrowEntry) ], #[]⟩,
  ⟨`Gabbro.Core.Ast.Decl, `Gabbro.Core.Ast.Semantik.declSchema, #[
    (`Gabbro.Core.Ast.Decl.constant, `Gabbro.Core.Ast.Semantik.constantEntry),
    (`Gabbro.Core.Ast.Decl.function, `Gabbro.Core.Ast.Semantik.functionEntry),
    (`Gabbro.Core.Ast.Decl.environment, `Gabbro.Core.Ast.Semantik.environmentDeclEntry),
    (`Gabbro.Core.Ast.Decl.asyncFunction, `Gabbro.Core.Ast.Semantik.asyncFunctionDeclEntry) ], #[]⟩,
  ⟨`Gabbro.Core.Ast.BracedBlock, `Gabbro.Core.Ast.Semantik.bracedSchema, #[
    (`Gabbro.Core.Ast.BracedBlock.braces, `Gabbro.Core.Ast.Semantik.bracedEntry) ], #[]⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl, `Gabbro.Core.Ast.Semantik.befehlSchema, #[
    (`Gabbro.Core.Ast.Semantik.Befehl.literal, `Gabbro.Core.Ast.Semantik.kernLiteralEntry),
    (`Gabbro.Core.Ast.Semantik.Befehl.binaer, `Gabbro.Core.Ast.Semantik.kernBinaryEntry),
    (`Gabbro.Core.Ast.Semantik.Befehl.binden, `Gabbro.Core.Ast.Semantik.kernLetEntry),
    (`Gabbro.Core.Ast.Semantik.Befehl.wahrheitswert, `Gabbro.Core.Ast.Semantik.kern_wahrheitswert),
    (`Gabbro.Core.Ast.Semantik.Befehl.lesen, `Gabbro.Core.Ast.Semantik.kern_lesen),
    (`Gabbro.Core.Ast.Semantik.Befehl.negativ, `Gabbro.Core.Ast.Semantik.kern_negativ),
    (`Gabbro.Core.Ast.Semantik.Befehl.negieren, `Gabbro.Core.Ast.Semantik.kern_negieren),
    (`Gabbro.Core.Ast.Semantik.Befehl.verneinen, `Gabbro.Core.Ast.Semantik.kern_verneinen),
    (`Gabbro.Core.Ast.Semantik.Befehl.teilen, `Gabbro.Core.Ast.Semantik.kern_teilen),
    (`Gabbro.Core.Ast.Semantik.Befehl.vergleichen, `Gabbro.Core.Ast.Semantik.kern_vergleichen),
    (`Gabbro.Core.Ast.Semantik.Befehl.springeWenn, `Gabbro.Core.Ast.Semantik.kern_springeWenn),
    (`Gabbro.Core.Ast.Semantik.Befehl.zuweisen, `Gabbro.Core.Ast.Semantik.kern_zuweisen),
    (`Gabbro.Core.Ast.Semantik.Befehl.zurueck, `Gabbro.Core.Ast.Semantik.kern_zurueck),
    (`Gabbro.Core.Ast.Semantik.Befehl.springe, `Gabbro.Core.Ast.Semantik.kern_springe),
    (`Gabbro.Core.Ast.Semantik.Befehl.blockEnde, `Gabbro.Core.Ast.Semantik.kern_blockEnde),
    (`Gabbro.Core.Ast.Semantik.Befehl.bindeWert, `Gabbro.Core.Ast.Semantik.kern_bindeWert),
    (`Gabbro.Core.Ast.Semantik.Befehl.definiere, `Gabbro.Core.Ast.Semantik.kern_definiere),
    (`Gabbro.Core.Ast.Semantik.Befehl.rufe, `Gabbro.Core.Ast.Semantik.kern_rufe),
    (`Gabbro.Core.Ast.Semantik.Befehl.rueckVoid, `Gabbro.Core.Ast.Semantik.kern_rueckVoid),
    (`Gabbro.Core.Ast.Semantik.Befehl.pruefeMass, `Gabbro.Core.Ast.Semantik.kern_pruefeMass),
    (`Gabbro.Core.Ast.Semantik.Befehl.setzePasszahl, `Gabbro.Core.Ast.Semantik.kern_setzePasszahl),
    (`Gabbro.Core.Ast.Semantik.Befehl.whileTest, `Gabbro.Core.Ast.Semantik.kern_whileTest),
    (`Gabbro.Core.Ast.Semantik.Befehl.forAnfang, `Gabbro.Core.Ast.Semantik.kern_forAnfang),
    (`Gabbro.Core.Ast.Semantik.Befehl.forTest, `Gabbro.Core.Ast.Semantik.kern_forTest),
    (`Gabbro.Core.Ast.Semantik.Befehl.forNaechster, `Gabbro.Core.Ast.Semantik.kern_forNaechster),
    (`Gabbro.Core.Ast.Semantik.Befehl.zurueckSprung, `Gabbro.Core.Ast.Semantik.kern_zurueckSprung),
    (`Gabbro.Core.Ast.Semantik.Befehl.starte, `Gabbro.Core.Ast.Semantik.kern_starte),
    (`Gabbro.Core.Ast.Semantik.Befehl.ende, `Gabbro.Core.Ast.Semantik.kern_ende),
    (`Gabbro.Core.Ast.Semantik.Befehl.waehleUmgebung, `Gabbro.Core.Ast.Semantik.environmentBefehlEntry),
    (`Gabbro.Core.Ast.Semantik.Befehl.emit, `Gabbro.Core.Ast.Semantik.kernEmitEntry),
    (`Gabbro.Core.Ast.Semantik.Befehl.release, `Gabbro.Core.Ast.Semantik.kernReleaseEntry) ], #[
    (`Gabbro.Core.Ast.Semantik.Befehl.zugriff, `Gabbro.Core.Ast.Semantik.ZugriffBefehlAussage),
    (`Gabbro.Core.Ast.Semantik.Befehl.aussen, `Gabbro.Core.Aussenfrage.AussenFrageAussagen),
    (`Gabbro.Core.Ast.Semantik.Befehl.maskiere, `Gabbro.Core.Ast.Semantik.MaskeSimAussage),
    (`Gabbro.Core.Ast.Semantik.Befehl.prioritaet, `Gabbro.Core.Ast.Semantik.PrioritaetFilterAussage),
    (`Gabbro.Core.Ast.Semantik.Befehl.sendeUnterbrechung, `Gabbro.Core.Ast.Semantik.SendeLiefertAussage),
    (`Gabbro.Core.Ast.Semantik.Befehl.leiteLeitung, `Gabbro.Core.Ast.Semantik.LeiteWirktAussage) ]⟩]

public meta def constructorSchemas : Array (Name × Name) := #[
  (`Gabbro.Core.Ast.LowLevel.GuestTree.createNestedVcpu, `Gabbro.Core.Ast.LowLevel.nestedVcpuSurfaceSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestInstruction.createNestedVcpu, `Gabbro.Core.Ast.LowLevel.nestedVcpuCoreSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestInstruction.enterNestedVm, `Gabbro.Core.Ast.LowLevel.nestedVcpuCoreSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestTree.assignVmDevice, `Gabbro.Core.Ast.LowLevel.guestAssignSurfaceSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestInstruction.assignVmDevice, `Gabbro.Core.Ast.LowLevel.guestAssignCoreSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestTree.copyVm, `Gabbro.Core.Ast.LowLevel.guestCopySurfaceSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestInstruction.copyVm, `Gabbro.Core.Ast.LowLevel.guestCopyCoreSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestTree.injectInterrupt, `Gabbro.Core.Ast.LowLevel.guestInjectSurfaceSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestInstruction.injectInterrupt, `Gabbro.Core.Ast.LowLevel.guestInjectCoreSchema),
  (`Gabbro.Core.Ast.Stmt.letRegion, `Gabbro.Core.Ast.Semantik.regionStmtSchema),
  (`Gabbro.Core.Ast.Semantik.Befehl.bindeRegion, `Gabbro.Core.Ast.Semantik.regionBefehlSchema),
  (`Gabbro.Core.Ast.Semantik.Befehl.faden, `Gabbro.Core.Ast.Semantik.fadenBefehlSchema)]

/-- Change only the proof slot when a scoped form is closed. -/
public meta def scopedEntries : Array RegistryPacket := #[
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.faden, `Gabbro.Core.Ast.Semantik.FadenBefehlAussage, some `Gabbro.Core.Ast.Semantik.fadenBefehlEntry⟩,
  ⟨`Gabbro.Core.Ast.Stmt.letRegion, `Gabbro.Core.Ast.Semantik.RegionBindUnitAussage, some `Gabbro.Core.Ast.Semantik.regionBindStmtEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.bindeRegion, `Gabbro.Core.Ast.Semantik.RegionBindUnitAussage, some `Gabbro.Core.Ast.Semantik.regionBindBefehlEntry⟩,
  ⟨`Gabbro.Core.Ast.Expr.arrayValue, `Gabbro.Core.Ast.Semantik.ArrayValueProofPacket, some `Gabbro.Core.Ast.Semantik.arrayValueEntry⟩,
  ⟨`Gabbro.Core.Ast.Expr.arrayIndex, `Gabbro.Core.Ast.Semantik.ArrayIndexProofPacket, some `Gabbro.Core.Ast.Semantik.arrayIndexEntry⟩,
  ⟨`Gabbro.Core.Ast.Expr.tupleValue, `Gabbro.Core.Ast.Semantik.TupleValueProofPacket, some `Gabbro.Core.Ast.Semantik.tupleValueEntry⟩,
  ⟨`Gabbro.Core.Ast.Expr.tupleField, `Gabbro.Core.Ast.Semantik.TupleFieldProofPacket, some `Gabbro.Core.Ast.Semantik.tupleFieldEntry⟩,
  ⟨`Gabbro.Core.Ast.Expr.recordValue, `Gabbro.Core.Ast.Semantik.RecordValueProofPacket, some `Gabbro.Core.Ast.Semantik.recordValueEntry⟩,
  ⟨`Gabbro.Core.Ast.Expr.recordField, `Gabbro.Core.Ast.Semantik.RecordFieldProofPacket, some `Gabbro.Core.Ast.Semantik.recordFieldEntry⟩,
  ⟨`Gabbro.Core.Ast.Expr.variantValue, `Gabbro.Core.Ast.Semantik.VariantValueProofPacket, some `Gabbro.Core.Ast.Semantik.variantValueEntry⟩,
  ⟨`Gabbro.Core.Ast.Expr.textLiteral, `Gabbro.Core.Ast.Semantik.TextLiteralProofPacket, some `Gabbro.Core.Ast.Semantik.textLiteralEntry⟩,
  ⟨`Gabbro.Core.Ast.Expr.textConcat, `Gabbro.Core.Ast.Semantik.TextConcatProofPacket, some `Gabbro.Core.Ast.Semantik.textConcatEntry⟩,
  ⟨`Gabbro.Core.Ast.Expr.textIndex, `Gabbro.Core.Ast.Semantik.TextIndexProofPacket, some `Gabbro.Core.Ast.Semantik.textIndexEntry⟩,
  ⟨`Gabbro.Core.Ast.Expr.textLength, `Gabbro.Core.Ast.Semantik.TextLengthProofPacket, some `Gabbro.Core.Ast.Semantik.textLengthEntry⟩,
  ⟨`Gabbro.Core.Ast.Expr.substring, `Gabbro.Core.Ast.Semantik.SubstringProofPacket, some `Gabbro.Core.Ast.Semantik.substringEntry⟩,
  ⟨`Gabbro.Core.Ast.Expr.optionIsSome, `Gabbro.Core.Ast.Semantik.OptionTestProofPacket, some `Gabbro.Core.Ast.Semantik.optionTestEntry⟩,
  ⟨`Gabbro.Core.Ast.Stmt.tupleBind, `Gabbro.Core.Ast.Semantik.TupleBindProofPacket, some `Gabbro.Core.Ast.Semantik.tupleBindEntry⟩,
  ⟨`Gabbro.Core.Ast.Stmt.assignField, `Gabbro.Core.Ast.Semantik.AssignFieldProofPacket, some `Gabbro.Core.Ast.Semantik.assignFieldEntry⟩,
  ⟨`Gabbro.Core.Ast.Stmt.letMutableValue, `Gabbro.Core.Ast.Semantik.MutableValueProofPacket, some `Gabbro.Core.Ast.Semantik.mutableValueEntry⟩,
  ⟨`Gabbro.Core.Ast.Stmt.variantMatch, `Gabbro.Core.Ast.Semantik.VariantMatchProofPacket, some `Gabbro.Core.Ast.Semantik.variantMatchEntry⟩,
  ⟨`Gabbro.Core.Ast.Stmt.letOption, `Gabbro.Core.Ast.Semantik.OptionConstructorProofPacket, some `Gabbro.Core.Ast.Semantik.letOptionEntry⟩,
  ⟨`Gabbro.Core.Ast.Stmt.retOption, `Gabbro.Core.Ast.Semantik.OptionConstructorProofPacket, some `Gabbro.Core.Ast.Semantik.retOptionEntry⟩,
  ⟨`Gabbro.Core.Ast.Decl.record, `Gabbro.Core.Ast.Semantik.RecordDeclProofPacket, some `Gabbro.Core.Ast.Semantik.recordDeclEntry⟩,
  ⟨`Gabbro.Core.Ast.Decl.tagged, `Gabbro.Core.Ast.Semantik.TaggedDeclProofPacket, some `Gabbro.Core.Ast.Semantik.taggedDeclEntry⟩,
  ⟨`Gabbro.Core.Ast.Decl.table, `Gabbro.Core.Ast.Semantik.TableProofPacket, some `Gabbro.Core.Ast.Semantik.tableEntry⟩,
  ⟨`Gabbro.Core.Ast.Decl.effectGroup, `Gabbro.Core.Ast.Semantik.EffectGroupProofPacket, some `Gabbro.Core.Ast.Semantik.effectGroupEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.baueArray, `Gabbro.Core.Ast.Semantik.ArrayValueProofPacket, some `Gabbro.Core.Ast.Semantik.buildArrayEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.liesArray, `Gabbro.Core.Ast.Semantik.ArrayIndexProofPacket, some `Gabbro.Core.Ast.Semantik.liesArrayEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.baueTupel, `Gabbro.Core.Ast.Semantik.TupleValueProofPacket, some `Gabbro.Core.Ast.Semantik.buildTupleEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.liesTupelfeld, `Gabbro.Core.Ast.Semantik.TupleFieldProofPacket, some `Gabbro.Core.Ast.Semantik.liesTupleFieldEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.baueRecord, `Gabbro.Core.Ast.Semantik.RecordValueProofPacket, some `Gabbro.Core.Ast.Semantik.buildRecordValueEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.liesRecordFeld, `Gabbro.Core.Ast.Semantik.RecordFieldProofPacket, some `Gabbro.Core.Ast.Semantik.buildRecordFieldEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.bindeTupel, `Gabbro.Core.Ast.Semantik.TupleBindProofPacket, some `Gabbro.Core.Ast.Semantik.bindeTupleEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.setzeRecordFeld, `Gabbro.Core.Ast.Semantik.AssignFieldProofPacket, some `Gabbro.Core.Ast.Semantik.buildAssignFieldEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.definiereRecord, `Gabbro.Core.Ast.Semantik.RecordDeclProofPacket, some `Gabbro.Core.Ast.Semantik.buildRecordDeclEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.baueVariante, `Gabbro.Core.Ast.Semantik.VariantValueProofPacket, some `Gabbro.Core.Ast.Semantik.buildVariantEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.waehleVariante, `Gabbro.Core.Ast.Semantik.VariantMatchProofPacket, some `Gabbro.Core.Ast.Semantik.waehleVariantEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.definiereVariante, `Gabbro.Core.Ast.Semantik.TaggedDeclProofPacket, some `Gabbro.Core.Ast.Semantik.definiereVariantEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.textLiteral, `Gabbro.Core.Ast.Semantik.TextLiteralProofPacket, some `Gabbro.Core.Ast.Semantik.textLiteralBefehlEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.textConcat, `Gabbro.Core.Ast.Semantik.TextConcatProofPacket, some `Gabbro.Core.Ast.Semantik.textConcatBefehlEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.textIndex, `Gabbro.Core.Ast.Semantik.TextIndexProofPacket, some `Gabbro.Core.Ast.Semantik.textIndexBefehlEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.textLength, `Gabbro.Core.Ast.Semantik.TextLengthProofPacket, some `Gabbro.Core.Ast.Semantik.textLengthBefehlEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.substring, `Gabbro.Core.Ast.Semantik.SubstringProofPacket, some `Gabbro.Core.Ast.Semantik.substringBefehlEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.definiereTraeger, `Gabbro.Core.Ast.Semantik.TableProofPacket, some `Gabbro.Core.Ast.Semantik.buildTableEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.optionIstBesetzt, `Gabbro.Core.Ast.Semantik.OptionTestProofPacket, some `Gabbro.Core.Ast.Semantik.optionIstBesetztEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.Befehl.definiereEffektgruppe, `Gabbro.Core.Ast.Semantik.EffectGroupProofPacket, some `Gabbro.Core.Ast.Semantik.buildEffectGroupEntry⟩]

public meta def auxiliaryEntries : Array RegistryPacket := #[
  ⟨`Gabbro.Core.Ast.LowLevel.GuestInstruction.enterVm, `Gabbro.Core.Ast.LowLevel.GuestEnterCoreAussage,
    some `Gabbro.Core.Ast.LowLevel.guestEnterCorePacket⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.GuestInstruction.assignVmDevice,
    `Gabbro.Core.Ast.LowLevel.AssignVmDeviceJointAussage,
    some `Gabbro.Core.Ast.LowLevel.guestAssignJointPacket⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.MemInstruction.newGuestSpace, `Gabbro.Core.Ast.LowLevel.NewGuestSpaceCoreAussage,
    some `Gabbro.Core.Ast.LowLevel.newGuestSpaceCorePacket⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.MemInstruction.mapDevice, `Gabbro.Core.Ast.LowLevel.MapDeviceCoreAussage,
    some `Gabbro.Core.Ast.LowLevel.mapDeviceCorePacket⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.MemInstruction.vmNew, `Gabbro.Core.Ast.LowLevel.VmNewCoreAussage,
    some `Gabbro.Core.Ast.LowLevel.vmNewCorePacket⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.MemInstruction.vmVcpu, `Gabbro.Core.Ast.LowLevel.VmVcpuCoreAussage,
    some `Gabbro.Core.Ast.LowLevel.vmVcpuCorePacket⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.MemInstruction.newIoSpace, `Gabbro.Core.Ast.LowLevel.NewIoSpaceCoreAussage,
    some `Gabbro.Core.Ast.LowLevel.newIoSpaceCorePacket⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.MemInstruction.ioGroupOf, `Gabbro.Core.Ast.LowLevel.IoGroupOfCoreAussage,
    some `Gabbro.Core.Ast.LowLevel.ioGroupOfCorePacket⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.MemInstruction.attachIoGroup, `Gabbro.Core.Ast.LowLevel.AttachIoGroupCoreAussage,
    some `Gabbro.Core.Ast.LowLevel.attachIoGroupCorePacket⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.MemInstruction.declareDmaFaultEntry,
    `Gabbro.Core.Ast.LowLevel.DmaFaultEntryCoreAussage, some `Gabbro.Core.Ast.LowLevel.dmaFaultEntryCorePacket⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.MemInstruction.mapIoSpace,
    `Gabbro.Core.Ast.LowLevel.IoMappingRunCoreAussage, some `Gabbro.Core.Ast.LowLevel.ioMappingRunCorePacket⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.address, `Gabbro.Core.Ast.Semantik.AddressTypeRegistryAussage, some `Gabbro.Core.Ast.Semantik.addressTypeRegistryEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.bool, `Gabbro.Core.Ast.Semantik.BoolTypeRegistryAussage, some `Gabbro.Core.Ast.Semantik.boolTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.integer, `Gabbro.Core.Ast.Semantik.IntegerTypeRegistryAussage, some `Gabbro.Core.Ast.Semantik.integerTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.array, `Gabbro.Core.Ast.Semantik.ArrayTypeProofPacket, some `Gabbro.Core.Ast.Semantik.arrayTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.tuple, `Gabbro.Core.Ast.Semantik.TupleTypeProofPacket, some `Gabbro.Core.Ast.Semantik.tupleTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.text, `Gabbro.Core.Ast.Semantik.TextTypeProofPacket, some `Gabbro.Core.Ast.Semantik.textTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.index, `Gabbro.Core.Ast.Semantik.CarrierIndexProofPacket, some `Gabbro.Core.Ast.Semantik.carrierIndexEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.indexOption, `Gabbro.Core.Ast.Semantik.CarrierIndexOptionProofPacket, some `Gabbro.Core.Ast.Semantik.carrierIndexOptionEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.ownedRegion, `Gabbro.Core.Ast.Semantik.OwnedRegionTypeRegistryAussage, some `Gabbro.Core.Ast.Semantik.ownedRegionTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.ptr, `Gabbro.Core.Ast.Semantik.PointerTypeRegistryAussage, some `Gabbro.Core.Ast.Semantik.pointerTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.classified, `Gabbro.Core.Ast.Semantik.ClassifiedTypeRegistryAussage, some `Gabbro.Core.Ast.Semantik.classifiedTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.wrap, `Gabbro.Core.Ast.Semantik.WrapRegistryAussage, some `Gabbro.Core.Ast.Semantik.wrapTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.embed, `Gabbro.Core.Ast.Semantik.EmbedRegistryAussage, some `Gabbro.Core.Ast.Semantik.embedTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.raw, `Gabbro.Core.Ast.Semantik.RawRegistryAussage, some `Gabbro.Core.Ast.Semantik.rawTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.entryVoid, `Gabbro.Core.Ast.Semantik.EntryVoidRegistryAussage, some `Gabbro.Core.Ast.Semantik.entryVoidTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.entryResult, `Gabbro.Core.Ast.Semantik.EntryResultRegistryAussage, some `Gabbro.Core.Ast.Semantik.entryResultTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.WrittenType.dyn, `Gabbro.Core.Ast.Semantik.DynRegistryAussage, some `Gabbro.Core.Ast.Semantik.dynTypeEntry⟩,
  ⟨`Gabbro.Core.Ast.Semantik.optionMatchForm, `Gabbro.Core.Ast.Semantik.OptionMatchProofPacket, some `Gabbro.Core.Ast.Semantik.optionMatchEntry⟩,
  ⟨`Gabbro.Core.Ast.Index.Forms.forIn, `Gabbro.Core.Ast.Index.ForInFormAussage, some `Gabbro.Core.Ast.Index.forInPacket⟩,
  ⟨`Gabbro.Core.Ast.Index.Forms.forEnumerate, `Gabbro.Core.Ast.Index.ForEnumerateFormAussage, some `Gabbro.Core.Ast.Index.forEnumeratePacket⟩,
  ⟨`Gabbro.Core.Ast.Index.Forms.indices, `Gabbro.Core.Ast.Index.IndicesFormAussage, some `Gabbro.Core.Ast.Index.indicesPacket⟩,
  ⟨`Gabbro.Core.Ast.Index.Forms.position, `Gabbro.Core.Ast.Index.PositionFormAussage, some `Gabbro.Core.Ast.Index.positionPacket⟩,
  ⟨`Gabbro.Core.Ast.Index.Forms.indexElse, `Gabbro.Core.Ast.Index.IndexElseFormAussage, some `Gabbro.Core.Ast.Index.indexElsePacket⟩,
  ⟨`Gabbro.Core.Ast.Index.Forms.access, `Gabbro.Core.Ast.Index.AccessFormAussage, some `Gabbro.Core.Ast.Index.accessPacket⟩,
  ⟨`Gabbro.Core.Ast.Index.Forms.splitAt, `Gabbro.Core.Ast.Index.SplitAtFormAussage, some `Gabbro.Core.Ast.Index.splitAtPacket⟩,
  ⟨`Gabbro.Core.Ast.Index.Forms.chunks, `Gabbro.Core.Ast.Index.ChunksFormAussage, some `Gabbro.Core.Ast.Index.chunksPacket⟩,
  ⟨`Gabbro.Core.Ast.Index.Forms.windows, `Gabbro.Core.Ast.Index.WindowsFormAussage, some `Gabbro.Core.Ast.Index.windowsPacket⟩,
  ⟨`Gabbro.Core.Ast.Index.Forms.zip, `Gabbro.Core.Ast.Index.ZipFormAussage, some `Gabbro.Core.Ast.Index.zipPacket⟩,
  ⟨`Gabbro.Core.Ast.Index.Forms.prefix, `Gabbro.Core.Ast.Index.PrefixFormAussage, some `Gabbro.Core.Ast.Index.prefixPacket⟩,
  ⟨`Gabbro.Core.Ast.Index.Forms.resize, `Gabbro.Core.Ast.Index.ResizeFormAussage, some `Gabbro.Core.Ast.Index.resizePacket⟩]

public meta def openAuxiliaryEntries : Array (Name × Name) := #[
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.lokal, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.ruf, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.lesen, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.schreiben, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.rmw, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.zaun, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.maskiere, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.prioritaet, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.sendeUnterbrechung, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.leiteLeitung, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.sperre, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.frage, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.starte, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.beende, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.verbinde, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.wechsle, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
  (`Gabbro.Core.Ast.Semantik.Wirkungsklasse.verbrauche, `Gabbro.Core.Ast.Semantik.KlassenAussagen),
]

public meta def flowEntries : Array RegistryPacket := #[
  ⟨`Gabbro.Core.Ast.Semantik.LokalFamilie.skalar, `Gabbro.Core.Beobachtung.SkalarNIAussage, none⟩,
  ⟨`Gabbro.Core.Ast.Semantik.LokalFamilie.kontrollfluss, `Gabbro.Core.Beobachtung.KontrollflussNIAussage, none⟩,
  ⟨`Gabbro.Core.Ast.Semantik.LokalFamilie.aufrufSchleife, `Gabbro.Core.Beobachtung.AufrufSchleifeNIAussage, none⟩,
  ⟨`Gabbro.Core.Ast.Semantik.LokalFamilie.aggregat, `Gabbro.Core.Beobachtung.AggregatNIAussage, none⟩,
  ⟨`Gabbro.Core.Ast.Semantik.LokalFamilie.variante, `Gabbro.Core.Beobachtung.VarianteNIAussage, none⟩,
  ⟨`Gabbro.Core.Ast.Semantik.LokalFamilie.text, `Gabbro.Core.Beobachtung.TextNIAussage, none⟩,
  ⟨`Gabbro.Core.Ast.Semantik.LokalFamilie.zugriff, `Gabbro.Core.Beobachtung.ZugriffNIAussage, none⟩,
  ⟨`Gabbro.Core.Maschine.SchrittWahl.antwort, `Gabbro.Core.Beobachtung.AntwortNIAussage, none⟩,
  ⟨`Gabbro.Core.Maschine.SchrittWahl.interrupt, `Gabbro.Core.Beobachtung.InterruptNIAussage, none⟩,
  ⟨`Gabbro.Core.Maschine.SchrittWahl.absturz, `Gabbro.Core.Beobachtung.AbsturzNIAussage, none⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.Instruction, `Gabbro.Core.Beobachtung.RegionNIAussage, none⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.MemInstruction, `Gabbro.Core.Beobachtung.SpeicherverwaltungsNIAussage, none⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.Device.Denotation, `Gabbro.Core.Beobachtung.GeraeteNIAussage, none⟩]

end Gabbro.Core.Waechter
