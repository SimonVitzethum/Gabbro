module

public import Core.Ast.Semantik.Formen
public import Core.Ast.Semantik.Runtime.Sicherheit

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog Waechter

theorem release_am_ort (scope : Scope) (result : Option (Ty .value)) : (releaseForm scope result).RegelAmOrt :=
  fun _ => rfl

private def releaseName : Identifier :=
  keywordName 'x' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)

theorem release_erfuellbar : ReleaseJointAussage := by
  intro platform start
  let scope : Scope := [⟨releaseName, .int 0 7, false, false, true⟩]
  let projection : ReleaseProjektion := ⟨releaseName, directName_of_singleton rfl |>.1, (0, 7), (0, 0), .lit 0⟩
  let a : Surface.ReleaseArgs scope := ⟨0, .here, ⟨trivial, trivial⟩, projection, rfl⟩
  let form := releaseForm scope none
  let s := (I.startzustand (form.einheit platform a) start).2
  refine ⟨scope, a, Ast.print (form.produktion.tree a), s, Ast.parse_print _, rfl, .start, ?_, ?_⟩
  · exact form.realisiert (release_am_ort _ _) platform a s rfl rfl rfl rfl
  · intro g guard
    cases guard

def releaseProofs : RegistryEntry ``Stmt.release
    ⟨.surface, Quellform.statements (fun (ctx : StatementContext) => releaseForm ctx.1 ctx.2)
      ReleaseJointAussage ``Stmt.release⟩ where
  realization := .surface
    (fun scope args _ pieces lexical read =>
      (Category.statement scope.1 scope.2).syntax.parse_iff.mpr ⟨pieces, lexical, read⟩)
    (fun _ _ _ => rfl)
    (fun scope platform args s running active live atPc =>
      (releaseForm scope.1 scope.2).realisiert (release_am_ort _ _) platform args s running active live atPc)
  acceptanceRule := by
    intro ctx platform args
    let form := releaseForm ctx.1 ctx.2
    let b := form.befehl args
    refine ⟨b.lokal _ rfl (Or.inl rfl), ?_, ?_⟩
    · rintro s c ⟨op, operands⟩ head guard
      exact ⟨c, b, head, guard⟩
    · intro t c s w stepPlan u spur next step execute ev member
      obtain ⟨rfl, _⟩ := b.vollzug_genau (h := Or.inl rfl) (w := w) step execute
      exact List.not_mem_nil member
  idealRule := fun ctx =>
    ⟨release_am_ort _ _, fun a => ⟨(releaseForm ctx.1 ctx.2).bestimmt a, fun _ _ _ _ _ => Iff.rfl⟩⟩
  unitsAndCommutation := fun ctx _ a => ⟨rfl, ((releaseForm ctx.1 ctx.2).befehl a).kommutation⟩
  implementationRule := fun ctx => ⟨release_am_ort _ _, by
    intro args c s w plans u
    exact ((releaseForm ctx.1 ctx.2).befehl args).impl_privat ((releaseForm ctx.1 ctx.2).privat args)
      c s w plans u⟩
  preservation := by
    intro ctx platform args
    let form := releaseForm ctx.1 ctx.2
    let b := form.befehl args
    exact ⟨b.abgleich (form.fragment args) platform, b.fortschritt (form.fragment args),
      b.komponierbar (form.fragment args) platform,
      b.sicherheitsPflichten (form.fragment args) platform [] (tabLeer _ rfl) (fun _ _ => rfl)⟩
  jointlySatisfiable := release_erfuellbar

def releaseEntry : RegistryEntry ``Stmt.release (stmtSchema ``Stmt.release) := by
  simp only [stmtSchema, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
  exact releaseProofs

end Gabbro.Core.Ast.Semantik
