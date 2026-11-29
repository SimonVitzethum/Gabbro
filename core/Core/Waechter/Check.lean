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
meta import Core.Ast.LowLevel.Mem.Proofs.Entries
meta import Core.Ast.LowLevel.Iommu.SpaceEntry
meta import Core.Ast.LowLevel.Iommu.DiscoveryEntry
meta import Core.Ast.LowLevel.Iommu.AttachmentEntry
meta import Core.Ast.LowLevel.Iommu.FaultEntry
meta import Core.Ast.LowLevel.Exec.Proofs.Entries
meta import Core.Ast.LowLevel.Proofs.RegionRegistry
meta import Core.Ast.Semantik.Runtime.Klasse.Pflichten
meta import Core.Ast.Semantik.Runtime.Atom.Aussagen
meta import Core.Ast.Semantik.Runtime.Faden.Aussagen
meta import Core.Ast.Semantik.Runtime.Faden.Offen
meta import Core.Ast.Semantik.Runtime.Faden.Beweise.Registry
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

/-- One guard phase on its own heartbeat budget. A phase that runs out reports itself by name as an
    finding (through `fallback`: an error, information only for the information-only Regel S); it never
    aborts the other phases. -/
private meta def phaseWith {α : Type} (label : String) (fallback : String → α) (x : MetaM α) : MetaM α :=
  tryCatchRuntimeEx (Core.withCurrHeartbeats x) fun e => do
    return fallback s!"guard phase {label} exceeded its heartbeat budget: {← e.toMessageData.toString}"

private meta def phase (label : String) (x : MetaM (Array String)) : MetaM (Array String) :=
  phaseWith label (fun m => #[m]) x

private meta def pins : Array (Name × UInt64) := pinTable

private meta def safety : Array Name := #[
  `Gabbro.Core.Sicherheit.RegelSicher, `Gabbro.Core.Sicherheit.RegelAntwortSicher,
  `Gabbro.Core.Sicherheit.RegelPflichten,
  `Gabbro.Core.Sicherheit.Speichersicher, `Gabbro.Core.Sicherheit.InvariantenErhalten,
  `Gabbro.Core.Sicherheit.Rennfrei, `Gabbro.Core.Sicherheit.ToctouFrei]

private meta def acceptance : AcceptanceSpec := {
  acceptance := #[
    `Gabbro.Core.Annahme.RegelLokal,
    `Gabbro.Core.Annahme.BefugtOrt,
    `Gabbro.Core.Annahme.Befugt,
    `Gabbro.Core.Annahme.AussengriffeEigen,
    `Gabbro.Core.Annahme.AussenKontextLokal,
    `Gabbro.Core.Annahme.AussenGueltig,
    `Gabbro.Core.Annahme.AussenLokal,
    `Gabbro.Core.Annahme.Lokal,
    `Gabbro.Core.Annahme.SchrankenStart,
    `Gabbro.Core.Annahme.RegelSchranken,
    `Gabbro.Core.Annahme.SchrankenProtokoll,
    `Gabbro.Core.Annahme.TiefenBezug,
    `Gabbro.Core.Annahme.SchrankenLokal,
    `Gabbro.Core.Annahme.AbschnittWartefrei,
    `Gabbro.Core.Annahme.Domaene,
    `Gabbro.Core.Annahme.DomaenenPlan,
    `Gabbro.Core.Annahme.DomaenenPlan.wohlgeformt,
    `Gabbro.Core.Annahme.DomaenenPlan.erlaubt,
    `Gabbro.Core.Annahme.pruefeDomaenen,
    `Gabbro.Core.Maschine.DomaenenTabelle.wohlgeformt,
    `Gabbro.Core.Annahme.FremdeZelle,
    `Gabbro.Core.Annahme.FremdeFrage,
    `Gabbro.Core.Annahme.SpurRespektiert,
    `Gabbro.Core.Annahme.RegelIsolation,
    `Gabbro.Core.Annahme.tabellePlan,
    `Gabbro.Core.Annahme.DomaenenLokal,
    `Gabbro.Core.Annahme.spurRespektiert_leer,
    `Gabbro.Core.Annahme.domaenenLokal_ohne_kopf,
    `Gabbro.Core.Beobachtung.niedereAussensicht,
    `Gabbro.Core.Beobachtung.startProjektion,
    `Gabbro.Core.Beobachtung.NiedrigGleich,
    `Gabbro.Core.Beobachtung.LokaleGleich,
    `Gabbro.Core.Beobachtung.EndeSicht,
    `Gabbro.Core.Beobachtung.AntwortSicht,
    `Gabbro.Core.Beobachtung.QuellzustandGleich,
    `Gabbro.Core.Beobachtung.StartFlussLokal,
    `Gabbro.Core.Beobachtung.PlanSicht,
    `Gabbro.Core.Beobachtung.AusgabeZuwachs,
    `Gabbro.Core.Beobachtung.AusgabeSicht,
    `Gabbro.Core.Beobachtung.AusgabeLokal,
    `Gabbro.Core.Beobachtung.FormSchritt,
    `Gabbro.Core.Beobachtung.RegelFluss,
    `Gabbro.Core.Beobachtung.FlussLokal,
    `Gabbro.Core.Beobachtung.UnterGrenze,
    `Gabbro.Core.Beobachtung.LebendeZellen,
    `Gabbro.Core.Beobachtung.StapelZustand,
    `Gabbro.Core.Beobachtung.SpeicherZustand,
    `Gabbro.Core.Beobachtung.ProtokollB8Wahl,
    `Gabbro.Core.Annahme.stale_griff_ungueltig,
    `Gabbro.Core.Annahme.fruehere_provenienz_verweigert,
    `Gabbro.Core.Annahme.fruehere_ableitung_verweigert,
    `Gabbro.Core.Annahme.KlauselTabelle,
    `Gabbro.Core.Annahme.kanonischeKlauseln,
    `Gabbro.Core.Annahme.KlauselnWahr,
    `Gabbro.Core.Annahme.waechterBedarf,
    `Gabbro.Core.Annahme.GuardVerwendung,
    `Gabbro.Core.Annahme.kanonischeVerwendung,
    `Gabbro.Core.Annahme.InternBlockiert,
    `Gabbro.Core.Annahme.GeschlossenWartend,
    `Gabbro.Core.Annahme.SperrHalterBereit,
    `Gabbro.Core.Annahme.SperrHalterHalten,
    `Gabbro.Core.Annahme.WaechterHalten,
    `Gabbro.Core.Annahme.Akzeptiert,
    `Gabbro.Core.Annahme.Quelle.FragmentHerkunft,
    `Gabbro.Core.Annahme.Quelle.Idealbindung,
    `Gabbro.Core.Annahme.Quelle.Implementierungsbindung,
    `Gabbro.Core.Annahme.Quelle.Lokal,
    `Gabbro.Core.Annahme.Quelle.Akzeptiert,
    `Gabbro.Core.Annahme.akzeptiert_katalog],
  syntaxModules := #[`Core.Ast, `Core.Text.Token, `Core.Text.Lexeme],
  -- `Core.Speicher` is the shared M3 state foundation both machines step over: `I` runs
  -- quantify over `Zustand`, so the ideal layer includes it.
  idealModules := #[`Core.Maschine, `Core.Ideal, `Core.Speicher],
  catalogueModules := #[`Core.Katalog, `Core.Aussen],
    -- Meaning change (MK-17): the isolation row of `Lokal` constrains the recorded
    -- implementation steps through `Regel.impl`. Source acceptance also binds the whole unit
    -- to canonical elaboration. It does so without projecting the loader or inspecting runs.
    forbidden := #[
      `Gabbro.Core.Maschine.ImplSchritt, `Gabbro.Core.Maschine.Lauffolge,
      `Gabbro.Core.Maschine.Lauf, `Gabbro.Core.Maschine.Laeufe, `Gabbro.Core.Maschine.Schnitt,
      `Gabbro.Core.Maschine.System.ImplSchritt, `Gabbro.Core.Maschine.System.ImplErreichbar,
      `Gabbro.Core.Maschine.Einheit.laden],
  forbiddenModules := #[`Core.Verfeinerung, `Core.Sicherheit],
  ideal := #[`Gabbro.Core.Maschine.I.Schritt, `Gabbro.Core.Maschine.I.start, `Gabbro.Core.Maschine.I.Laeufe] }
private meta def registry : Array RegistryFamily := #[
  ⟨`Gabbro.Core.Ast.LowLevel.VmExitTypeTree, `Gabbro.Core.Ast.LowLevel.vmExitSchema, #[
    (`Gabbro.Core.Ast.LowLevel.VmExitTypeTree.vmExit, `Gabbro.Core.Ast.LowLevel.vmExitEntry)], #[]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.GuestTree, `Gabbro.Core.Ast.LowLevel.guestEnterSurfaceSchema, #[
    (`Gabbro.Core.Ast.LowLevel.GuestTree.enterVm, `Gabbro.Core.Ast.LowLevel.guestEnterSurfaceEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestTree.injectInterrupt, `Gabbro.Core.Ast.LowLevel.guestInjectSurfaceEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestTree.copyVm, `Gabbro.Core.Ast.LowLevel.guestCopySurfaceEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestTree.createNestedVcpu, `Gabbro.Core.Ast.LowLevel.nestedVcpuSurfaceEntry)], #[]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.GuestInstruction, `Gabbro.Core.Ast.LowLevel.guestEnterCoreSchema, #[
    (`Gabbro.Core.Ast.LowLevel.GuestInstruction.enterVm, `Gabbro.Core.Ast.LowLevel.guestEnterCoreEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestInstruction.injectInterrupt, `Gabbro.Core.Ast.LowLevel.guestInjectCoreEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestInstruction.copyVm, `Gabbro.Core.Ast.LowLevel.guestCopyCoreEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestInstruction.createNestedVcpu, `Gabbro.Core.Ast.LowLevel.nestedVcpuCreateCoreEntry),
    (`Gabbro.Core.Ast.LowLevel.GuestInstruction.enterNestedVm, `Gabbro.Core.Ast.LowLevel.nestedVcpuEnterCoreEntry)], #[]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.MemTree, `Gabbro.Core.Ast.LowLevel.schemaMem, #[
    (`Gabbro.Core.Ast.LowLevel.MemTree.splitAt, `Gabbro.Core.Ast.LowLevel.splitAtEntry), (`Gabbro.Core.Ast.LowLevel.MemTree.regionAt, `Gabbro.Core.Ast.LowLevel.regionAtEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.splitPages, `Gabbro.Core.Ast.LowLevel.splitPagesEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.merge, `Gabbro.Core.Ast.LowLevel.mergeEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.newSpace, `Gabbro.Core.Ast.LowLevel.newSpaceEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.mapSpace, `Gabbro.Core.Ast.LowLevel.mapEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.protectSpace, `Gabbro.Core.Ast.LowLevel.protectEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.unmapSpace, `Gabbro.Core.Ast.LowLevel.unmapEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.flushSpace, `Gabbro.Core.Ast.LowLevel.flushEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.activateSpace, `Gabbro.Core.Ast.LowLevel.activateEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.newGuestSpace, `Gabbro.Core.Ast.LowLevel.newGuestSpaceEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.vmNew, `Gabbro.Core.Ast.LowLevel.vmNewEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.vmVcpu, `Gabbro.Core.Ast.LowLevel.vmVcpuEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.newIoSpace, `Gabbro.Core.Ast.LowLevel.newIoSpaceEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.ioGroupOf, `Gabbro.Core.Ast.LowLevel.ioGroupOfEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.attachIoGroup, `Gabbro.Core.Ast.LowLevel.attachIoGroupEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.dmaFaultEntry, `Gabbro.Core.Ast.LowLevel.dmaFaultEntryEntry),
    (`Gabbro.Core.Ast.LowLevel.MemTree.deviceAt, `Gabbro.Core.Ast.LowLevel.deviceAtEntry)], #[]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.ExecTree, `Gabbro.Core.Ast.LowLevel.schemaExec, #[
    (`Gabbro.Core.Ast.LowLevel.ExecTree.stateDecl, `Gabbro.Core.Ast.LowLevel.stateDeclEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.jump, `Gabbro.Core.Ast.LowLevel.jumpEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.jumpLong, `Gabbro.Core.Ast.LowLevel.jumpLongEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.waitInterrupt, `Gabbro.Core.Ast.LowLevel.waitInterruptEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.stopCore, `Gabbro.Core.Ast.LowLevel.stopCoreEntry),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.entryDecl, `Gabbro.Core.Ast.LowLevel.entryDeclEntry)], #[
    (`Gabbro.Core.Ast.LowLevel.ExecTree.cpuCaps, `Gabbro.Core.Ast.LowLevel.CpuCapsAbgelehntAussage),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.cpuCycles, `Gabbro.Core.Ast.LowLevel.CpuCyclesAbgelehntAussage),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.suspendSystem, `Gabbro.Core.Ast.LowLevel.SuspendSystemAbgelehntAussage),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.suspendCore, `Gabbro.Core.Ast.LowLevel.SuspendCoreAbgelehntAussage),
    (`Gabbro.Core.Ast.LowLevel.ExecTree.resumeArrival, `Gabbro.Core.Ast.LowLevel.ResumeArrivalAbgelehntAussage)]⟩,
  ⟨`Gabbro.Core.Ast.LowLevel.Tree, `Gabbro.Core.Ast.LowLevel.schema, #[
    (`Gabbro.Core.Ast.LowLevel.Tree.addressType, `Gabbro.Core.Ast.LowLevel.addressTypeTreeEntry),
    (`Gabbro.Core.Ast.LowLevel.Tree.regionAddress, `Gabbro.Core.Ast.LowLevel.regionAddressTreeEntry),
    (`Gabbro.Core.Ast.LowLevel.Tree.view, `Gabbro.Core.Ast.LowLevel.viewTreeEntry),
    (`Gabbro.Core.Ast.LowLevel.Tree.environment, `Gabbro.Core.Ast.LowLevel.environmentTreeEntry)], #[]⟩,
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

private meta def constructorSchemas : Array (Name × Name) := #[
  (`Gabbro.Core.Ast.LowLevel.GuestTree.createNestedVcpu, `Gabbro.Core.Ast.LowLevel.nestedVcpuSurfaceSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestInstruction.createNestedVcpu, `Gabbro.Core.Ast.LowLevel.nestedVcpuCoreSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestInstruction.enterNestedVm, `Gabbro.Core.Ast.LowLevel.nestedVcpuCoreSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestTree.copyVm, `Gabbro.Core.Ast.LowLevel.guestCopySurfaceSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestInstruction.copyVm, `Gabbro.Core.Ast.LowLevel.guestCopyCoreSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestTree.injectInterrupt, `Gabbro.Core.Ast.LowLevel.guestInjectSurfaceSchema),
  (`Gabbro.Core.Ast.LowLevel.GuestInstruction.injectInterrupt, `Gabbro.Core.Ast.LowLevel.guestInjectCoreSchema),
  (`Gabbro.Core.Ast.Stmt.letRegion, `Gabbro.Core.Ast.Semantik.regionStmtSchema),
  (`Gabbro.Core.Ast.Semantik.Befehl.bindeRegion, `Gabbro.Core.Ast.Semantik.regionBefehlSchema),
  (`Gabbro.Core.Ast.Semantik.Befehl.faden, `Gabbro.Core.Ast.Semantik.fadenBefehlSchema)]

/-- Change only the proof slot when a scoped form is closed. -/
private meta def scopedEntries : Array RegistryPacket := #[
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

private meta def auxiliaryEntries : Array RegistryPacket := #[
  ⟨`Gabbro.Core.Ast.LowLevel.GuestInstruction.enterVm, `Gabbro.Core.Ast.LowLevel.GuestEnterCoreAussage,
    some `Gabbro.Core.Ast.LowLevel.guestEnterCorePacket⟩,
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
  ⟨`Gabbro.Core.Ast.Semantik.optionMatchForm, `Gabbro.Core.Ast.Semantik.OptionMatchProofPacket, some `Gabbro.Core.Ast.Semantik.optionMatchEntry⟩]

private meta def openAuxiliaryEntries : Array (Name × Name) := #[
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

private meta def flowEntries : Array RegistryPacket := #[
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

private meta def wildcardRoots : Array Name := #[
  `Gabbro.Core.Ast.Semantik.Befehl.ideal, `Gabbro.Core.Ast.Semantik.Befehl.impl,
  `Gabbro.Core.Maschine.I.Schritt, `Gabbro.Core.Maschine.ImplSchritt,
  `Gabbro.Core.Maschine.I.linearisiert_in_I, `Gabbro.Core.Maschine.I.replay_rahmen]
private meta def catalogueKinds : Array ClosedKinds := #[
  ⟨`Gabbro.Core.Maschine.Ergebnis, [`Gabbro.Core.Maschine.Ergebnis.ende, `Gabbro.Core.Maschine.Ergebnis.katalog]⟩,
  ⟨`Gabbro.Core.Katalog.Ereignis, [`Gabbro.Core.Katalog.Ereignis.frage, `Gabbro.Core.Katalog.Ereignis.antwort,
    `Gabbro.Core.Katalog.Ereignis.interrupt, `Gabbro.Core.Katalog.Ereignis.geraet, `Gabbro.Core.Katalog.Ereignis.dma,
    `Gabbro.Core.Katalog.Ereignis.seite, `Gabbro.Core.Katalog.Ereignis.persistenz,
    `Gabbro.Core.Katalog.Ereignis.ruecknahmeAbgeschlossen]⟩]
private meta def closing : Option ClosingSpec := none

/-- The goal statements whose closure Regel N treats like named statements: the `Core/Ziel` shapes and
    the two collective statements that gather the correctness and class duties. -/
private meta def zielRoots : Array Name := #[
  `Gabbro.Core.Ziel.Rahmen, `Gabbro.Core.Ziel.NichtLeer, `Gabbro.Core.Ziel.Verfeinert,
  `Gabbro.Core.Ziel.NI, `Gabbro.Core.Ziel.GabbroZielForm,
  `Gabbro.Core.Ziel.Sicherheit, `Gabbro.Core.Ziel.SicherheitNichtLeer,
  `Gabbro.Core.Ziel.GabbroSicherheitForm,
  `Gabbro.Core.Ziel.Korrektheit.KorrektheitAussagen, `Gabbro.Core.Ast.Semantik.KlassenAussagen]

private meta def sourceBatches (items : Array Source) : Array (Array Source) := Id.run do
  let batchCount := 12
  let batchSize := max 1 ((items.size + batchCount - 1) / batchCount)
  let mut batches := #[]
  for batch in [:batchCount] do
    let start := batch * batchSize
    if start >= items.size then break
    batches := batches.push (items.extract start (start + batchSize))
  return batches

/-- Audits the source inventory and private compiled declarations at the root, so coverage
    does not depend on each module opting in. -/
elab "#check_core" : command => do
  let started ← IO.monoMsNow
  let root ← IO.FS.realPath (← getFileName)
  let (sources, layoutErrors) ← readCoreSources root
  let imported ← getEnv
  let scans := (sourceBatches sources).map fun batch =>
    Task.spawn fun _ => batch.map fun source => (source, auditSource imported source)
  let (hygiene, reached) := packageErrors sources
  -- An orphan need not have any compiled artifact. Check the reached modules without it.
  let reachableSources := sources.filter (reached.contains ·.moduleName)
  let env ← auditEnvironment imported reachableSources
  let scanned := scans.flatMap (·.get)
  let mut errors := layoutErrors ++ hygiene ++ (scanned.flatMap (·.2.errors))
  let env := withAxiomSummaries (env.setExporting false)
  let elaboratedErrors ← liftTermElabM <| withEnv env do
    let declarationTask ← Meta.MetaM.asTask' (phase "decision proofs" (proofErrors (coreDeclarations env)))
    let roots := pins.map (·.1) ++ acceptance.acceptance ++ acceptance.ideal ++ safety ++ wildcardRoots ++ zielRoots
    let closingRoots := closing.toArray.flatMap fun spec => #[spec.shape, spec.frame]
    let index := indexDependencies env roots closingRoots (closing.map (·.trustedRoots) |>.getD {})
    -- The pin hashes walk the closure of every pin; run them on their own threads so that the
    -- command's heartbeat budget does not grow with the number of pins.
    let pinTask := Task.spawn fun _ => pinErrors env index pins
    let aussageTask := Task.spawn fun _ => aussagePinErrors env index pins
    let dependencyErrors := compiledImportErrors env ++ pinTask.get ++ acceptanceErrors env index acceptance
      ++ safetyErrors env index safety ++ aussageTask.get
    let pinNames := pins.map (·.1)
    let mut errors ← phase "registry"
      (registryErrors registry scopedEntries pinNames closing.isSome constructorSchemas)
    let auxiliary := auxiliaryEntries ++ openAuxiliaryEntries.map (fun (form, packet) => ⟨form, packet, none⟩)
    let covered := #[`Gabbro.Core.Ast.Semantik.Wirkungsklasse, `Gabbro.Core.Ast.WrittenType]
    errors := errors ++ (← phase "auxiliary registry" (auxiliaryRegistryErrors auxiliary pinNames closing.isSome covered))
    errors := errors ++ (← phase "flow registry" (auxiliaryRegistryErrors flowEntries pinNames closing.isSome
      #[`Gabbro.Core.Ast.Semantik.LokalFamilie]))
    errors := errors ++ (← phase "semantics" (semanticsErrors index wildcardRoots catalogueKinds scanned))
    let mut coveredNames : Std.HashSet Name := {}
    for (root, _) in pins do
      coveredNames := coveredNames.insert root
      for name in index.closure root do
        coveredNames := coveredNames.insert name
    let binderTask ← Meta.MetaM.asTask' (phaseWith "binder" (fun m => (⟨#[m], #[]⟩ : BinderFindings))
      (binderFindings env (coveredNames.contains ·) closing.isSome))
    let binder ← withoutModifyingState binderTask.get
    errors := errors ++ binder.errors
    unless binder.infos.isEmpty do
      logInfo m!"statement findings ({binder.infos.size}):\n{String.intercalate "\n" binder.infos.toList}"
    -- Regel S and Regel N share one task and the already computed closures, so the heartbeat
    -- budget does not grow with the number of rules.
    let erweitertTask ← Meta.MetaM.asTask' do
      let struktur ← phase "Regel S (pins)" (strukturPropInfos env index (pins.map (·.1)))
      let waisen ← phase "Regel S (orphans)" (strukturPropWaisenInfos env (coveredNames.contains ·))
      let (namenlosFehler, namenlosInfos) ← phaseWith "Regel N" (fun m => (#[m], #[]))
        (namenloseAussageFehlerUndInfos env index zielRoots (coveredNames.contains ·))
      return (struktur ++ waisen, namenlosFehler, namenlosInfos)
    let (strukturInfos, namenlosFehler, namenlosInfos) ← withoutModifyingState erweitertTask.get
    errors := errors ++ namenlosFehler
    unless strukturInfos.isEmpty do
      logInfo m!"statement structure findings ({strukturInfos.size}):\n{String.intercalate "\n" strukturInfos.toList}"
    unless namenlosInfos.isEmpty do
      logInfo m!"unnamed statement findings ({namenlosInfos.size}):\n{String.intercalate "\n" namenlosInfos.toList}"
    if let some spec := closing then
      errors := errors ++ (← phase "closing" (closingErrors spec pins (imported.setExporting true) index))
    return dependencyErrors ++ (← withoutModifyingState declarationTask.get) ++ errors
  errors := errors ++ elaboratedErrors
  for error in errors do
    logError error
  logInfo m!"Core guards ran in {(← IO.monoMsNow) - started} ms"

end Gabbro.Core.Waechter
