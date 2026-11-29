module

public import Core.Linken.OffenSchluss
public import Core.Linken.Aussage
public import Core.Ast.Program.Linken
public import Core.Ast.LowLevel.Exec.ModuleLoad.Proofs2

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.ModuleLoad

open Gabbro.Core.Linken Gabbro.Core.Annahme Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- A module interface in the linking model: a name and the exported function names. Genuineness is
    program logic (`Genuine E ρ` in PERFECT-MODEL §2.1) and is deliberately not a field here. -/
structure ModuleInterfaceSpec where
  name : Identifier
  exports : List String

/-- A module is against an interface when its imports are provided by that interface and all its
    exports lie inside it. -/
def Modul.implements (iface : ModuleInterfaceSpec) (m : Modul) : Bool :=
  m.importe.all (fun imported => iface.exports.contains imported) &&
    m.exporte.all (fun exported => iface.exports.contains exported)

/-- Any build plan of modules against one interface, whose parts are openly accepted and whose open
    run surgery is given, links to an accepted program. The load, update and unload order is a
    property of runs of that accepted whole, so its guarantees hold for every such order. -/
def ModuleLinkAussage : Prop :=
  ∀ (plan : Bauplan) (iface : ModuleInterfaceSpec),
    plan.module.all (Modul.implements iface) = true →
    bauplanOk plan = true →
    (∀ m ∈ plan.module, OffenAkzeptiertAussage m plan.plattform) →
    OffeneLaufChirurgieAussage plan →
    (∀ b ∈ (verknuepfteFragmente plan).code, b.Privat) →
    (verknuepfteFragmente plan).hatGeheimeLokale = false →
    ∃ frag : Fragment, linke plan = some frag ∧ Akzeptiert (frag.einheit plan.plattform)

theorem module_link : ModuleLinkAussage := by
  intro plan iface allMatch hok hopen hchir hpriv offen
  have hlink : linke plan = some (verknuepfteFragmente plan) := by
    simp only [linke, hok, reduceIte]
  refine ⟨verknuepfteFragmente plan, hlink, ?_⟩
  exact linker_akzeptiert_aus_offen plan (verknuepfteFragmente plan) hlink
    hpriv offen hopen hchir

/-- Calls across the interface resolve to a definition of the plan with a fitting signature. They
    are function calls with a contract at their type; no call carries a code address. -/
def InterfaceCallsTypedAussage : Prop :=
  ∀ (plan : Bauplan) (iface : ModuleInterfaceSpec),
    plan.module.all (Modul.implements iface) = true →
    aufrufeGedeckt plan = true →
    ∀ m ∈ plan.module, ∀ call ∈ aufrufe m.fragment,
      ∃ definition ∈ alleDefinitionen plan,
        definition.name.val == call.name.val ∧
        signaturPasst call.params call.result definition.params definition.result

theorem interface_calls_typed : InterfaceCallsTypedAussage := by
  intro plan iface allMatch covered m member call callMember
  unfold aufrufeGedeckt at covered
  have moduleChecked := List.all_eq_true.mp covered m member
  have checked : ((aufrufe m.fragment).all fun c =>
        (alleDefinitionen plan).any fun d => (d.name.val == c.name.val) &&
          signaturPasst c.params c.result d.params d.result) = true ∧
      ((starteZiele m.fragment).all fun z =>
        (alleDefinitionen plan).any fun d => d.name.val == z.val) = true := by
    simpa only [Bool.and_eq_true] using moduleChecked
  have callChecked := List.all_eq_true.mp checked.1 call callMember
  have resolved : (alleDefinitionen plan).any (fun d => (d.name.val == call.name.val) &&
      signaturPasst call.params call.result d.params d.result) = true := by
    simpa only using callChecked
  obtain ⟨definition, definitionMember, fitting⟩ := List.any_eq_true.mp resolved
  have fittingParts : (definition.name.val == call.name.val) = true ∧
      signaturPasst call.params call.result definition.params definition.result = true := by
    simpa only [Bool.and_eq_true] using fitting
  exact ⟨definition, definitionMember, fittingParts.1, fittingParts.2⟩

def moduleLoadExampleInterface : ModuleInterfaceSpec :=
  ⟨moduleLoadSampleInterface, ["main"]⟩

def ModuleLinkSatisfiableAussage : Prop :=
  ∃ (plan : Bauplan) (iface : ModuleInterfaceSpec) (frag : Fragment),
    plan.module.all (Modul.implements iface) = true ∧
    bauplanOk plan = true ∧
    linke plan = some frag ∧ Akzeptiert (frag.einheit plan.plattform)

theorem module_link_satisfiable : ModuleLinkSatisfiableAussage := by
  refine ⟨beispielPlan, moduleLoadExampleInterface, verknuepfteFragmente beispielPlan, ?_, ?_, ?_, ?_⟩
  · rfl
  · exact beispielOk
  · rfl
  · exact beispielAkzeptiert

def ModuleLinkingAussage : Prop :=
  ModuleLinkAussage ∧ InterfaceCallsTypedAussage ∧ ModuleLinkSatisfiableAussage

theorem moduleLinking_aussage : ModuleLinkingAussage :=
  ⟨module_link, interface_calls_typed, module_link_satisfiable⟩

end Gabbro.Core.Ast.LowLevel.ModuleLoad
