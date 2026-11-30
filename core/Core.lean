/-
  File:      Core.lean
  Subject:   The package root of the new Gabbro model (`dokumente/PERFECT-MODEL.md`). Every module of `core/` is
             reached from here; `core/` never imports `grammatik/`.
-/
module
public import Core.Waechter.RootImports
public import Core.Waechter.RootImports2
public import Core.Waechter.Table.RootImports3
import Core.Ast.Aggregate.InternalState.Beweise.SourceFactsSound
import Core.Ast.Aggregate.InternalState.Beweise.DirectExecutionCoverage
meta import Core.Waechter.CheckConfig
meta import Core.Waechter.Check




public import Core.Sicherheit.Base.Impl.System.Discharge.CoreConc
public import Core.Ast.LowLevel.Exec.DeviceCoherence.Syntax
public import Core.Ast.LowLevel.Exec.DeviceCoherence.State
public import Core.Ast.LowLevel.Exec.DeviceCoherence.Meaning
public import Core.Ast.LowLevel.Exec.DeviceCoherence.Obligations
public import Core.Ast.LowLevel.Exec.DeviceCoherence.Proofs
public import Core.Ast.LowLevel.Exec.DeviceCoherence.Registry
public import Core.Ast.LowLevel.Exec.CodeIn.Syntax
public import Core.Ast.LowLevel.Exec.CodeIn.State
public import Core.Ast.LowLevel.Exec.CodeIn.Meaning
public import Core.Ast.LowLevel.Exec.CodeIn.Obligations
public import Core.Ast.LowLevel.Exec.CodeIn.Proofs
public import Core.Ast.LowLevel.Exec.CodeIn.Registry
public import Core.Ast.LowLevel.Exec.FirstEntry.Syntax
public import Core.Ast.LowLevel.Exec.FirstEntry.State
public import Core.Ast.LowLevel.Exec.FirstEntry.Meaning
public import Core.Ast.LowLevel.Exec.FirstEntry.Obligations
public import Core.Ast.LowLevel.Exec.FirstEntry.Proofs
public import Core.Ast.LowLevel.Exec.FirstEntry.Registry
public import Core.Ast.LowLevel.Exec.CoreLocal.PerCore.Syntax
public import Core.Ast.LowLevel.Exec.CoreLocal.PerCore.State
public import Core.Ast.LowLevel.Exec.CoreLocal.PerCore.Meaning
public import Core.Ast.LowLevel.Exec.CoreLocal.PerCore.Obligations
public import Core.Ast.LowLevel.Exec.CoreLocal.PerCore.Proofs
public import Core.Ast.LowLevel.Exec.CoreLocal.PerCore.Registry
public import Core.Ast.LowLevel.Exec.CoreLocal.CoreId.Syntax
public import Core.Ast.LowLevel.Exec.CoreLocal.CoreId.State
public import Core.Ast.LowLevel.Exec.CoreLocal.CoreId.Meaning
public import Core.Ast.LowLevel.Exec.CoreLocal.CoreId.Obligations
public import Core.Ast.LowLevel.Exec.CoreLocal.CoreId.Proofs
public import Core.Ast.LowLevel.Exec.CoreLocal.CoreId.Registry
public import Core.Ast.LowLevel.Accel.Dispatch.Syntax
public import Core.Ast.LowLevel.Accel.Dispatch.State
public import Core.Ast.LowLevel.Accel.Dispatch.Meaning
public import Core.Ast.LowLevel.Accel.Dispatch.Obligations
public import Core.Ast.LowLevel.Accel.Dispatch.Proofs
public import Core.Ast.LowLevel.Accel.Dispatch.Registry
public import Core.Ast.LowLevel.Accel.Space.Syntax
public import Core.Ast.LowLevel.Accel.Space.State
public import Core.Ast.LowLevel.Accel.Space.Meaning
public import Core.Ast.LowLevel.Accel.Space.Obligations
public import Core.Ast.LowLevel.Accel.Space.Proofs
public import Core.Ast.LowLevel.Accel.Space.Registry
public import Core.Ast.LowLevel.Exec.CodeIn.Effect
public import Core.Ast.LowLevel.Exec.DeviceCoherence.Effect
public import Core.Ast.LowLevel.Exec.FirstEntry.Effect
public import Core.Maschine.Schritte.Niedrig
public import Core.Ast.LowLevel.Exec.CodeIn.Embedding
public import Core.Ast.LowLevel.Exec.DeviceCoherence.Embedding
public import Core.Ast.LowLevel.Exec.FirstEntry.Embedding

#check_core
