/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/NachfolgerPcWiderlegung.lean
  Subject:   The claimed successor-position characterisation of a non-call command
             by `schnittSprungZiele b pc ∪ {pc+1}` is false. A for-range setup
             jumps past an empty range, yet the static target list of that
             command is empty. This is reported, not repaired by weakening.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionBodyZiele
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

/-- A non-call command whose successor is neither its fall-through position nor
    any of its listed static targets: a for-range setup over an empty range. -/
theorem nachfolgerPcSchnitt_widerlegt :
    ∃ (b : Befehl) (r : Rahmen) (live : Nat → Bool),
      IstRufOderRueckkehr b = false ∧
      (b.auswerten r live).stopp = none ∧
      (b.auswerten r live).pc ≠ r.pc + 1 ∧
      (b.auswerten r live).pc ∉ schnittSprungZiele b r.pc := by
  let z : Dynamisch := ⟨.int 0 0, Zahl.literal 0⟩
  let b : Befehl := .forAnfang 0 1 (.int 0 0) 5 false false
  let temp : Nat → Option Dynamisch := fun slot => if slot ≤ 1 then some z else none
  let r : Rahmen := { pc := 7, temp := temp, lokale := [], rueckgabe := none }
  refine ⟨b, r, (fun _ => false), ?_, ?_, ?_, ?_⟩
  · simp only [b, IstRufOderRueckkehr]
  · simp only [b, Befehl.auswerten, Rahmen.zahl, temp, z, alsGanzzahl, Option.bind_some,
      Rahmen.halt, Id.run, Bool.false_eq_true, or_false, if_false]
    rfl
  · decide
  · decide

end Gabbro.Core.Ast.InternalState
