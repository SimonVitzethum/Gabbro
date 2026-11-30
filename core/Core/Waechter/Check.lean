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

public meta import Core.Waechter.CheckConfig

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
  syntaxModules := #[`Core.Ast, `Core.Trusted.Token, `Core.Text.Lexeme],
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
  forbiddenModules := #[`Core.Verfeinerung, `Core.Sicherheit, `Core.Trusted.Machine, `Core.Trusted.Properties,
    `Core.Trusted.Properties2, `Core.Trusted.Textbook, `Core.Trusted.PolicyVocab, `Core.Trusted.PolicyScan,
    `Core.Trusted.Proofs],
  ideal := #[`Gabbro.Core.Maschine.I.Schritt, `Gabbro.Core.Maschine.I.start, `Gabbro.Core.Maschine.I.Laeufe] }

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
  let mut errors := layoutErrors ++ hygiene ++ (scanned.flatMap (·.2.errors)) ++
    trustedClosureErrors imported trustedBaseModules trustedPureModules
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
