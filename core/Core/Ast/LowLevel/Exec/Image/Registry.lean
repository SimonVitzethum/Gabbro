module

public import Core.Ast.LowLevel.Exec.Image.Satisfiability

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

/-- The complete statement of L13.1–L13.3: printed forms, decided layout and placement, decided
    publication with its catalogued protocol, and a joint satisfiable instance per form. Every
    conjunct is proved; none is a premise of acceptance. -/
def ImageAussage : Prop := ImageMeaningAussage ∧ ImageSatisfiableAussage

theorem image_aussage : ImageAussage :=
  ⟨image_meaning, image_satisfiable⟩

end Gabbro.Core.Ast.LowLevel
