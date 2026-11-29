/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/KernInvariantRufe.lean
  Subject:   The kernel invariant transports through a direct call without the
             call-checking premise, provided the call's static argument types
             carry no generated private variant tag.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.KeinColonWert
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.KernInvariantLauf

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A direct call to an unregistered name halts without changing the frame's
    function or continuation fields. -/
private theorem ruf_istHalt_ohneZiel (frame : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value))
    (missing : Funktion.finde frame.funktionen name = none) :
    frame.ruf name args bind = frame.halt (.ungueltigerRuf name) := by
  unfold Rahmen.ruf
  rw [missing]
  simp only [Id.run]
  rfl

/-- A direct call with source-shaped static arguments preserves the kernel
    invariant: either its target is a synchronous kernel, or the call halts
    before entering an asynchronous head. -/
theorem KernInvariante.rufe_ohneCheckCalls {u : Ast.Unit} {r : Rahmen}
    (kern : KernInvariante u r) (herkunft : FunktionenHerkunft u r)
    (name : Identifier) (args : List (Ty .value)) (bind : Option (Ty .value))
    {pc : Nat} (head : (programm u).code[pc]? = some (Befehl.rufe name args bind))
    (clean : ∀ ty ∈ args, KeinColonTy ty)
    (live : Nat → Bool) (v : Int) :
    KernInvariante u ((Befehl.rufe name args bind).uebertrag r live v) := by
  cases found : Funktion.finde r.funktionen name with
  | none =>
      have halted := ruf_istHalt_ohneZiel r name args bind found
      simp only [Befehl.uebertrag, Befehl.auswerten, halted]
      exact lokalHalt kern (.ungueltigerRuf name)
  | some callee =>
      have calleeMem : callee ∈ r.funktionen := by
        unfold Funktion.finde at found
        exact List.mem_of_find?_eq_some found
      obtain ⟨d, skip, definition, address⟩ := herkunft callee calleeMem
      rcases definiere_imProgramm_art u definition with ⟨kernel, kernelFound⟩ | ⟨params, cold⟩
      · have calleeNameVal : callee.name.val = name.val := by
          unfold Funktion.finde at found
          exact beq_iff_eq.mp (List.find?_some (p := fun f : Funktion => f.name.val == name.val) found)
        have kernelFound' : findeKern u.2 name = some kernel := by
          simpa only [Subtype.ext calleeNameVal] using kernelFound
        simpa only [Befehl.uebertrag, Befehl.auswerten] using
          lokalRuf kern name args bind ⟨kernel, kernelFound'⟩
      · have calleeNameVal : callee.name.val = name.val := by
          unfold Funktion.finde at found
          exact beq_iff_eq.mp (List.find?_some (p := fun f : Funktion => f.name.val == name.val) found)
        have calleeNameEq : callee.name = name := Subtype.ext calleeNameVal
        have coldParam : callee.parameter =
            [(AsyncColdCall.ofParameters name params).layout.type] := by
          simpa only [calleeNameEq] using cold
        have registered : (Funktion.finde r.funktionen name).map Funktion.parameter =
            some [(AsyncColdCall.ofParameters name params).layout.type] := by
          simp only [found, Option.map_some, coldParam]
        have halted := rufe_coldframe_istHalt r name args bind
          (AsyncColdCall.ofParameters name params).layout registered clean
        simp only [Befehl.uebertrag, Befehl.auswerten, halted]
        exact lokalHalt kern (.ungueltigerRuf name)

end Gabbro.Core.Beobachtung
