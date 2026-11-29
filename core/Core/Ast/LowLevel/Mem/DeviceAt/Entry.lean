module

public import Core.Ast.LowLevel.Mem.Registry
public import Core.Ast.LowLevel.Mem.DeviceAt.DeviceAtSat

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Waechter

private def deviceAtSurfaceProof : RegistryEntry ``MemTree.deviceAt
    ⟨.surface, statementsMem ``MemTree.deviceAt .deviceAt⟩ := by
  obtain ⟨parse, inversion, unique, print, elaborated, realized, admission, ideal, units,
    implementation, progress, preservation, safe, answers, outside, cost, bounds, labels, flow⟩ :=
    memObligationsKern_alle .deviceAt
  exact ⟨.surface ⟨parse, inversion, unique, print⟩ elaborated realized,
    ⟨admission, outside, deviceAt_meaning⟩, ideal, units, implementation,
    ⟨preservation, progress, safe, answers, cost, bounds, labels, flow⟩, deviceAtErfuellbar⟩

public def deviceAtEntry : RegistryEntry ``MemTree.deviceAt (schemaMem ``MemTree.deviceAt) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true,
    ite_false]
  exact deviceAtSurfaceProof

end Gabbro.Core.Ast.LowLevel
