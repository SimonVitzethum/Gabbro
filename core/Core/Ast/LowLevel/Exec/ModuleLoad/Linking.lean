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

/-- A module is against an interface when its imports are provided by that interface, all its
    exports lie inside it, and the interface's name is one of the names the module declares. The
    name check makes `iface.name` part of the relation, not a decorative field. -/
def Modul.implements (iface : ModuleInterfaceSpec) (m : Modul) : Bool :=
  m.importe.all (fun imported => iface.exports.contains imported) &&
  m.exporte.all (fun exported => iface.exports.contains exported) &&
  (m.exporte.any (fun exported => exported.toList == iface.name.val) ||
    m.importe.any (fun imported => imported.toList == iface.name.val))

/-- The plan provides the interface: one module is named for it and exports exactly the declared
    entries. This is the honest link between an interface description and the definitions a plan
    actually delivers. -/
def planProvidesIface (plan : Bauplan) (iface : ModuleInterfaceSpec) : Bool :=
  plan.module.any fun m =>
    m.exporte.any (fun exported => exported.toList == iface.name.val) &&
    iface.exports.all (fun declared => m.exporte.contains declared) &&
    m.exporte.all (fun exported => iface.exports.contains exported)

/-- Any build plan of modules against one interface, whose parts are openly accepted and whose open
    run surgery is given, links to an accepted program that defines every declared entry. The load,
    update and unload order is a property of runs of that accepted whole, so its guarantees hold for
    every such order. -/
def ModuleLinkAussage : Prop :=
  ∀ (plan : Bauplan) (iface : ModuleInterfaceSpec),
    plan.module.all (Modul.implements iface) = true →
    planProvidesIface plan iface = true →
    bauplanOk plan = true →
    (∀ m ∈ plan.module, OffenAkzeptiertAussage m plan.plattform) →
    OffeneLaufChirurgieAussage plan →
    (∀ b ∈ (verknuepfteFragmente plan).code, b.Privat) →
    (verknuepfteFragmente plan).hatGeheimeLokale = false →
    ∃ frag : Fragment, linke plan = some frag ∧ Akzeptiert (frag.einheit plan.plattform) ∧
      ∀ e ∈ iface.exports,
        (alleDefinitionen plan).any (fun d => d.name.val == e.toList) = true

theorem module_link : ModuleLinkAussage := by
  intro plan iface allMatch provides hok hopen hchir hpriv offen
  have hlink : linke plan = some (verknuepfteFragmente plan) := by
    simp only [linke, hok, reduceIte]
  refine ⟨verknuepfteFragmente plan, hlink, ?_, ?_⟩
  · exact linker_akzeptiert_aus_offen plan (verknuepfteFragmente plan) hlink
      hpriv offen hopen hchir
  · intro e he
    obtain ⟨m, hmMem, hmProv⟩ := List.any_eq_true.mp provides
    have hmParts : ((m.exporte.any (fun exported => exported.toList == iface.name.val)) = true ∧
        (iface.exports.all (fun declared => m.exporte.contains declared)) = true) ∧
        (m.exporte.all (fun exported => iface.exports.contains exported)) = true := by
      simpa only [Bool.and_eq_true] using hmProv
    have heMem : e ∈ m.exporte := by
      have hc := (List.all_eq_true.mp hmParts.1.2) e he
      rw [List.contains_eq_mem] at hc
      exact of_decide_eq_true hc
    have hok' := hok
    simp only [bauplanOk, Bool.and_eq_true] at hok'
    have hExp : exporteDefiniert plan = true := hok'.1.1.2
    have hmExp := (List.all_eq_true.mp hExp) m hmMem
    have hc := (List.all_eq_true.mp hmExp) e heMem
    rw [List.contains_eq_mem] at hc
    have heDefs : e.toList ∈ (alleDefinitionen plan).map (fun d => d.name.val) :=
      of_decide_eq_true hc
    obtain ⟨d, hdMem, hdEq⟩ := List.mem_map.mp heDefs
    exact List.any_eq_true.mpr ⟨d, hdMem, by simpa only [beq_iff_eq] using hdEq⟩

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
  ⟨mainName, ["main"]⟩

/-- The interface instance is the two-module plan whose defining module is named for `main` and
    exports exactly that entry. The instance is non-degenerate: a named interface, one declared
    entry and a definition of it in the linked whole. -/
def ModuleLinkSatisfiableAussage : Prop :=
  ∃ (plan : Bauplan) (iface : ModuleInterfaceSpec) (frag : Fragment),
    plan.module.all (Modul.implements iface) = true ∧
    planProvidesIface plan iface = true ∧
    bauplanOk plan = true ∧
    linke plan = some frag ∧ Akzeptiert (frag.einheit plan.plattform) ∧
    iface.exports.length > 0 ∧
    ∀ e ∈ iface.exports,
      (alleDefinitionen plan).any (fun d => d.name.val == e.toList) = true

theorem module_link_satisfiable : ModuleLinkSatisfiableAussage := by
  refine ⟨beispielPlan, moduleLoadExampleInterface, verknuepfteFragmente beispielPlan, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · exact beispielOk
  · rfl
  · exact beispielAkzeptiert
  · decide
  · intro e he
    simp only [moduleLoadExampleInterface, List.mem_singleton] at he
    subst e
    have hok' := beispielOk
    simp only [bauplanOk, Bool.and_eq_true, exporteDefiniert] at hok'
    have hm := (List.all_eq_true.mp hok'.1.1.2) modulDef List.mem_cons_self
    have hc := (List.all_eq_true.mp hm) "main" List.mem_cons_self
    rw [List.contains_eq_mem] at hc
    have hmem : "main".toList ∈ (alleDefinitionen beispielPlan).map (fun d => d.name.val) :=
      of_decide_eq_true hc
    obtain ⟨d, hd, hdEq⟩ := List.mem_map.mp hmem
    exact List.any_eq_true.mpr ⟨d, hd, by simpa only [beq_iff_eq] using hdEq⟩

def ModuleLinkingAussage : Prop :=
  ModuleLinkAussage ∧ InterfaceCallsTypedAussage ∧ ModuleLinkSatisfiableAussage

theorem moduleLinking_aussage : ModuleLinkingAussage :=
  ⟨module_link, interface_calls_typed, module_link_satisfiable⟩

end Gabbro.Core.Ast.LowLevel.ModuleLoad
