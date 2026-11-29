module

public import Core.Linken.Abgeschottet

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The defining module of the sealed example occupies the first four instruction slots. -/
theorem modulDef_laenge : modulDef.fragment.code.length = 4 := by
  rfl

/-- The calling module of the sealed example occupies the single slot behind it. -/
theorem modulCall_laenge : modulCall.fragment.code.length = 1 := by
  rfl

/-- The sealed example plan links a call that targets a definition in an earlier module's segment.
    The definition sits at slot 0, inside the first module's segment [0,4); the call sits at slot 4,
    inside the second module's segment [4,5). The plan is nevertheless sealed and links. -/
theorem beispielFremdruf :
    kontrollflussAbgeschottet beispielPlan = true ∧
    linke beispielPlan = some beispielFragment ∧
    beispielFragment.code[0]? =
      some (Befehl.definiere mainName [] none 0 3 false [] none) ∧
    beispielFragment.code[4]? = some (Befehl.rufe mainName [] none) ∧
    modulDef.fragment.code.length = 4 ∧
    modulCall.fragment.code.length = 1 := by
  refine ⟨beispielAbgeschottet, beispielLinke, ?_, ?_, modulDef_laenge, modulCall_laenge⟩
  · rw [beispielFragment, beispielCode]
    rfl
  · rw [beispielFragment, beispielCode]
    rfl

/-- The seal does not keep calls inside their own module. For the sealed example plan, a call and
    its definition lie in different module segments; the control-flow seal only constrains static
    jump targets and leaves `rufe` dynamic. -/
theorem fremdrufFrei_unter_siegel_widerlegt :
    ¬ (∀ (plan : Bauplan) (frag : Fragment),
        linke plan = some frag →
        kontrollflussAbgeschottet plan = true →
        plan.module = [modulDef, modulCall] →
        ∀ (idx j : Nat) (name : Identifier) (args : List (Ty .value)) (bind : Option (Ty .value))
          (ps : List (Ty .value)) (res : Option (Ty .value)) (globals skip : Nat)
          (measure : Bool) (calls : List Rufstelle) (effects : Option (List CarrierEffect)),
          frag.code[idx]? = some (Befehl.rufe name args bind) →
          frag.code[j]? = some (Befehl.definiere name ps res globals skip measure calls effects) →
          (idx < modulDef.fragment.code.length ↔ j < modulDef.fragment.code.length)) := by
  intro h
  obtain ⟨_, _, hdef, hcall, hlen, _⟩ := beispielFremdruf
  have hres := h beispielPlan beispielFragment beispielLinke beispielAbgeschottet rfl
    4 0 mainName [] none [] none 0 3 false [] none hcall hdef
  rw [hlen] at hres
  have hright : 0 < 4 := by omega
  have hleft : 4 < 4 := hres.mpr hright
  omega

end Gabbro.Core.Linken
