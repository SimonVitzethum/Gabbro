module

public import Core.Ast.Aggregate.InternalState.Beweise.NarrowSource
public import Core.Ast.Semantik.Formbeweise
public import Core.Ast.Semantik.Runtime.Sicherheit

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog Waechter

def narrowProofs : RegistryEntry ``Stmt.narrowElse
    ⟨.surface, Quellform.statements (fun (ctx : StatementContext) => narrowForm ctx.1 ctx.2)
      NarrowJointAussage ``Stmt.narrowElse⟩ where
  realization := .surface
    (fun ctx _ _ pieces lexical read =>
      (Category.statement ctx.1 ctx.2).syntax.parse_iff.mpr ⟨pieces, lexical, read⟩)
    (fun _ _ _ => rfl)
    (fun ctx platform args s running active live atPc =>
      (narrowForm ctx.1 ctx.2).realisiert (narrow_am_ort _ _) platform args s running active live atPc)
  acceptanceRule := fun ctx => (narrowForm ctx.1 ctx.2).annahme
  idealRule := fun ctx =>
    ⟨narrow_am_ort _ _, fun a => ⟨(narrowForm ctx.1 ctx.2).bestimmt a, fun _ _ _ _ _ => Iff.rfl⟩⟩
  unitsAndCommutation := fun ctx _ a => ⟨rfl, ((narrowForm ctx.1 ctx.2).befehl a).kommutation⟩
  implementationRule := fun ctx => ⟨narrow_am_ort _ _, by
    intro args c s w plans u
    exact ((narrowForm ctx.1 ctx.2).befehl args).impl_privat ((narrowForm ctx.1 ctx.2).privat args)
      c s w plans u⟩
  preservation := fun ctx =>
    (narrowForm ctx.1 ctx.2).erhaltung (fun a => stmt_keine_invarianten a.tree.2)
  jointlySatisfiable := narrowSource_erfuellbar

def narrowEntry : RegistryEntry ``Stmt.narrowElse (stmtSchema ``Stmt.narrowElse) := by
  simp only [stmtSchema, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
  exact narrowProofs

end Gabbro.Core.Ast.Semantik
