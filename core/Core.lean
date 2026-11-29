/-
  File:      Core.lean
  Subject:   The package root of the new Gabbro model (`dokumente/PERFECT-MODEL.md`). Every module of `core/` is
             reached from here; `core/` never imports `grammatik/`.
-/
module
public import Core.Waechter.RootImports
public import Core.Waechter.RootImports2
public import Core.Katalog.Rows.Attestation
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufZielBasis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufEintrittAdresse
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufCalleeTiefe
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.EintrittKern
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.KernInvariantLauf
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.KeinColonWert
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.KernInvariantRufe
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.Vor.ProfilUpperFest
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.Vor.IteSupplyFest
import Core.Ast.Aggregate.InternalState.Beweise.SourceFactsSound
import Core.Ast.Aggregate.InternalState.Beweise.DirectExecutionCoverage
public import Core.Ast.Aggregate.InternalState.Beweise.NarrowRegistry
public import Core.Ast.Aggregate.InternalState.Beweise.DirectOperands
public import Core.Ast.Aggregate.InternalState.SourceLayout
public import Core.Ast.Aggregate.InternalState.Beweise.SourceLayoutTransfer
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.ScopeSpans
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Statisch
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.ExpressionOperands
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.DivisionNonzero
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypLageStart
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypSchritt
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypLokal
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.PresencePartial
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypRuf
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypSprungBasis
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypSprungElab
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypAusdruck
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypAusdruckBeweis
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypAusdruckAggregate
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypAusdruckInduktion
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypElab
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypZusammenbau
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypHerkunftExpr
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypHerkunftCode
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.SprungzielAusdruck
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.SprungzielGrenze
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SprungzielBeschraenktProgramm
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.Anweisungsbefehl
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SprungzielGutBasis
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SprungzielGutSegmente
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.ProgrammSchnittZielGutWiderlegung
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SpanDaten
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SpanElaborierung
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SpanEigenschaften
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.ZielAusserhalbSpannen
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Schritt
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Transport
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Aufruf
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.FunktionsEintritt
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Funktionen
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.FunktionsAdresse
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.ScopeBeiNull
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.ScopeBeiNullBlock
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.GlobaleLage
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.KeinVerlaengert
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.GlobaleLageBruecke
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.GlobaleLageLauf
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.FunktionsEintrittUnbedingt
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderKopfZaehlung
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderZaehlungBasis
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderZaehlungStatik
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderInstalls
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.LoaderCountTransfer
public import Core.Ast.LowLevel.Mem.Enter.ExitRegistry
public import Core.Ast.LowLevel.Mem.Enter.InterruptRegistry
public import Core.Ast.LowLevel.Mem.Enter.CopyRegistry
public import Core.Ast.LowLevel.Mem.Enter.Nested.Registry
public import Core.Ast.LowLevel.Exec.Proofs.ExecCpuShared
public import Core.Ast.LowLevel.Exec.Proofs.ExecCaps
public import Core.Ast.LowLevel.Exec.Proofs.ExecCycles
public import Core.Ast.LowLevel.Mem.Proofs.RegionAt
public import Core.Ast.LowLevel.Auswahl.Flag
public import Core.Ast.LowLevel.Auswahl.Baum
public import Core.Ast.LowLevel.Auswahl.Beweise
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionBody
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionBodyEnd
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.ActivationInBody
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.FunktionenHerkunftLauf
public import Core.Ast.LowLevel.Mem.Proofs.Tabelle.FrameOps
public import Core.Ast.LowLevel.Proofs.DeviceElse.AnswerElse
public import Core.Katalog.Rows.FaultEnvelope
public import Core.Katalog.Rows.FaultSchedule
public import Core.Katalog.Rows.EccMemory
public import Core.Ast.Aggregate.Protocol.Syntax
public import Core.Ast.Aggregate.Protocol.WellFormed
public import Core.Ast.Aggregate.Protocol.Step
public import Core.Ast.Aggregate.Protocol.Duality
public import Core.Ast.Aggregate.Protocol.Progress
public import Core.Ast.Aggregate.Protocol.Satisfiable
meta import Core.Waechter.CheckConfig
meta import Core.Waechter.Check

#check_core
