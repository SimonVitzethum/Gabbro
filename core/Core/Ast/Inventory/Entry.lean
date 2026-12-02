module

public import Init.Data.String.Basic

@[expose] public section

namespace Gabbro.Core.Inventory

/-- A review reference in the repository, with a section, production, or declaration as locator. -/
structure SourceReference where
  file : String
  locator : String

/-- The milestones that admit the inventoried forms into the model. -/
inductive OwningPart where
  | m6
  | m6f
  | m6l
  | m9
  | m9p
  | m6a

/-- Inventory data records a source form before its rules are written.
    Its key is a review handle and is independent of Lean constructor identity. -/
structure SurfaceForm where
  key : String
  description : String
  reference : SourceReference
  step : OwningPart

end Gabbro.Core.Inventory
