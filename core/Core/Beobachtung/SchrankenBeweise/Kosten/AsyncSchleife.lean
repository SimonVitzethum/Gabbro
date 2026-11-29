module

public import Core.Ast.Semantik.Elaborierung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The generated instructions that open or test a loop. -/
def isLoopInstruction (b : Befehl) : Bool :=
  match b with
  | .setzePasszahl _ _ => true
  | .whileTest _ _ _ => true
  | .forAnfang _ _ _ _ _ _ => true
  | .forTest _ _ => true
  | _ => false

/-- Only async declarations need the extra exclusion: their emitted poll body
    carries the user's code, which an ordinary declaration lifting cannot price. -/
def declHasAsyncLoop {before after} (d : Decl before after) : Bool :=
  match d with
  | .asyncFunction a => (decl (.asyncFunction a)).code.any isLoopInstruction
  | _ => false

def unitHasAsyncLoop {before after} : UnitBody before after → Bool
  | .done => false
  | .step first rest => declHasAsyncLoop first || unitHasAsyncLoop rest

theorem unitHasAsyncLoop_step_false {before mid after} (first : Decl before mid)
    (rest : UnitBody mid after)
    (clean : unitHasAsyncLoop (.step first rest) = false) :
    declHasAsyncLoop first = false ∧ unitHasAsyncLoop rest = false := by
  change (declHasAsyncLoop first || unitHasAsyncLoop rest) = false at clean
  cases hfirst : declHasAsyncLoop first with
  | false =>
      cases hrest : unitHasAsyncLoop rest with
      | false => exact ⟨hfirst, hrest⟩
      | true =>
          simp only [hfirst, hrest, Bool.or_true] at clean
          cases clean
  | true =>
      simp only [hfirst, Bool.true_or] at clean
      cases clean

theorem declHasAsyncLoop_async_false {before} (a : Surface.AsyncFunctionArgs before)
    (clean : declHasAsyncLoop (.asyncFunction a) = false) :
    (decl (.asyncFunction a)).code.any isLoopInstruction = false := by
  simpa only [declHasAsyncLoop] using clean

end Gabbro.Core.Beobachtung
