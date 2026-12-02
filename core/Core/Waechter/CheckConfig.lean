module
public meta import Lean
meta import Lean.Elab.Task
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

/- The registries of the language's forms are empty: the forms of the language are elaborated into the
   shared instruction set of the trusted base and enter these tables again with the model `M₀`. -/

public meta def registry : Array RegistryFamily := #[]

public meta def constructorSchemas : Array (Name × Name) := #[]

public meta def scopedEntries : Array RegistryPacket := #[]

public meta def auxiliaryEntries : Array RegistryPacket := #[]

public meta def openAuxiliaryEntries : Array (Name × Name) := #[]

public meta def flowEntries : Array RegistryPacket := #[]

end Gabbro.Core.Waechter
