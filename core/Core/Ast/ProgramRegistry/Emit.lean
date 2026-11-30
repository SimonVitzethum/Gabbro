module

public import Core.Ast.Semantik.Formen
public import Core.Ast.Semantik.Runtime.Sicherheit

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog Waechter

theorem emit_am_ort (scope : Scope) (result : Option (Ty .value)) : (emitForm scope result).RegelAmOrt :=
  fun _ => rfl

private def emitName : Identifier :=
  keywordName 'x' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)

theorem emit_erfuellbar : EmitJointAussage := by
  intro platform start
  let scope : Scope := [⟨emitName, .int 7 7, false, false, false⟩]
  let a : Surface.EmitArgs scope := ⟨0, .here, ⟨trivial, trivial⟩⟩
  let form := emitForm scope none
  let s := (I.startzustand (form.einheit platform a) start).2
  refine ⟨scope, a, Ast.print (form.produktion.tree a), s, Ast.parse_print _, rfl, .start, ?_, ?_⟩
  · exact form.realisiert (emit_am_ort _ _) platform a s rfl rfl rfl rfl
  · intro g guard
    cases guard

def emitProofs : RegistryEntry ``Stmt.emit
    ⟨.surface, Quellform.statements (fun (ctx : StatementContext) => emitForm ctx.1 ctx.2)
      EmitJointAussage ``Stmt.emit⟩ where
  realization := .surface
    (fun scope args _ pieces lexical read =>
      (Category.statement scope.1 scope.2).syntax.parse_iff.mpr ⟨pieces, lexical, read⟩)
    (fun _ _ _ => rfl)
    (fun scope platform args s running active live atPc =>
      (emitForm scope.1 scope.2).realisiert (emit_am_ort _ _) platform args s running active live atPc)
  acceptanceRule := by
    intro ctx platform args
    let form := emitForm ctx.1 ctx.2
    let b := form.befehl args
    refine ⟨b.lokal _ rfl (Or.inl rfl), ?_, ?_⟩
    · rintro s c ⟨op, operands⟩ head guard
      exact ⟨c, b, head, guard⟩
    · intro t c s w stepPlan u spur next step execute ev member
      obtain ⟨rfl, _⟩ := b.vollzug_genau (h := Or.inl rfl) (w := w) step execute
      exact List.not_mem_nil member
  idealRule := fun ctx =>
    ⟨emit_am_ort _ _, fun a => ⟨(emitForm ctx.1 ctx.2).bestimmt a, fun _ _ _ _ _ => Iff.rfl⟩⟩
  unitsAndCommutation := fun ctx _ a => ⟨rfl, ((emitForm ctx.1 ctx.2).befehl a).kommutation⟩
  implementationRule := fun ctx => ⟨emit_am_ort _ _, by
    intro args c s w plans u
    exact ((emitForm ctx.1 ctx.2).befehl args).impl_privat ((emitForm ctx.1 ctx.2).privat args)
      c s w plans u⟩
  preservation := by
    intro ctx platform args
    let form := emitForm ctx.1 ctx.2
    let b := form.befehl args
    exact ⟨b.abgleich (form.fragment args) platform, b.fortschritt (form.fragment args),
      b.komponierbar (form.fragment args) platform,
      b.sicherheitsPflichten (form.fragment args) platform [] (tabLeer _ rfl) (fun _ _ => rfl)⟩
  jointlySatisfiable := emit_erfuellbar

def emitEntry : RegistryEntry ``Stmt.emit (stmtSchema ``Stmt.emit) := by
  simp only [stmtSchema, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
  exact emitProofs

end Gabbro.Core.Ast.Semantik
