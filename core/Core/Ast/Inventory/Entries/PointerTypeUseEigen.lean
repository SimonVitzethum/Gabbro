module

public import Core.Ast.Inventory.Entries.PointerType
public import Core.Ast.Inventory.Entries.ScalarTypes

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Text (PrintedToken)
open Maschine Katalog Waechter

/-- The selector of written pointer types. A pointer type use is not the universal written-type
    recipe: only a `.ptr` type selects this form. -/
public def ptrTypeUse : WrittenType → Prop
  | .ptr .. => True
  | _ => False

private def ptrName : Identifier :=
  keywordName 'p' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)

private def ptrBinding : Binding :=
  ⟨ptrName, .ptr .physical .rw .bool, true, false, false⟩

private theorem ptrAmOrt (belongs : WrittenType → Prop) (ctx : Scope × Option (Ty .value)) :
    (typeUseForm ctx belongs).RegelAmOrt := by
  intro args
  change (((expr 0 args.val.value).code ++
      [Befehl.bindeWert 0 args.val.written.type false])[(expr 0 args.val.value).code.length]? =
    some (.bindeWert 0 args.val.written.type false))
  simp only [Fragment.anhaengen, Fragment.einzel, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero]

/-- A pointer-typed binding is reachable on every platform from every outside start: the scope
    declares a pointer binding, the initializer reads it, and the binding instruction executes at
    the root position of the elaborated fragment. -/
public def PointerTypeBindingErfuellbarAussage : Prop :=
  ∀ platform start,
    ∃ args : {a : Surface.MutableLocalArgs [ptrBinding] none // ptrTypeUse a.written},
      (typeUseForm ([ptrBinding], none) ptrTypeUse).ErfuellbarAm platform start args

/-- Pointer type use carries its own register duties for the pointer selector, and a reachable
    typed local binding actually initializes a pointer-typed local from a pointer-typed variable.
    The pinned `PointerTypeUseAussage` stays as the helper for the universal selector. -/
public def PointerTypeUseEigenAussage : Prop :=
  (∃ w, ptrTypeUse w) ∧
  (∀ ctx, (typeUseForm ctx ptrTypeUse).ParseAussage) ∧
  (∀ ctx, (typeUseForm ctx ptrTypeUse).ElaboriertAussage) ∧
  (∀ ctx, (typeUseForm ctx ptrTypeUse).RealisiertAussage) ∧
  (∀ ctx, (typeUseForm ctx ptrTypeUse).AnnahmeAussage) ∧
  (∀ ctx, (typeUseForm ctx ptrTypeUse).IdealAussage) ∧
  (∀ ctx, (typeUseForm ctx ptrTypeUse).EinheitAussage) ∧
  (∀ ctx, (typeUseForm ctx ptrTypeUse).ImplAussage) ∧
  (∀ ctx, (typeUseForm ctx ptrTypeUse).ErhaltungsAussage) ∧
  PointerTypeBindingErfuellbarAussage

public theorem pointerTypeUseEigen : PointerTypeUseEigenAussage := by
  refine ⟨⟨.ptr .physical .rw .bool, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ctx args text pieces lexed production
    exact (Surface.mutableLocal_entry ctx.1 ctx.2).parse lexed production
  · intro ctx platform args
    rfl
  · intro ctx platform args s running active live atPc
    exact (typeUseForm ctx ptrTypeUse).realisiert (ptrAmOrt ptrTypeUse ctx) platform args
      s running active live atPc
  · intro ctx
    exact Quellform.annahme (typeUseForm ctx ptrTypeUse)
  · intro ctx
    refine ⟨ptrAmOrt ptrTypeUse ctx, ?_⟩
    intro args
    refine ⟨(typeUseForm ctx ptrTypeUse).bestimmt args, ?_⟩
    intro c s w plans u
    exact ((typeUseForm ctx ptrTypeUse).befehl args).ideal_privat
      ((typeUseForm ctx ptrTypeUse).privat args) c s w plans u
  · intro ctx platform args
    exact ⟨rfl, ((typeUseForm ctx ptrTypeUse).befehl args).kommutation⟩
  · intro ctx args c s w plans u
    exact ((typeUseForm ctx ptrTypeUse).befehl args).impl_privat
      ((typeUseForm ctx ptrTypeUse).privat args) c s w plans u
  · intro ctx
    exact Quellform.erhaltung (typeUseForm ctx ptrTypeUse)
      (fun args => stmt_keine_invarianten ((Surface.mutableLocal ctx.1 ctx.2).tree args.val).2)
  · intro platform start
    have ordinary : ordinaryLocal ptrName := (directName_of_singleton (name := ptrName) rfl).1
    let ref : Local [ptrBinding] (.ptr .physical .rw .bool) := .here
    have visible : ref.visible := ⟨trivial, trivial⟩
    let argsVal : Surface.MutableLocalArgs [ptrBinding] none :=
      ⟨ptrName, ordinary, .ptr .physical .rw .bool, trivial, .ptr .physical .rw .bool,
        Expr.variable ref visible ordinary, rfl⟩
    let args : {a : Surface.MutableLocalArgs [ptrBinding] none // ptrTypeUse a.written} :=
      ⟨argsVal, trivial⟩
    let form := typeUseForm ([ptrBinding], none) ptrTypeUse
    let E := form.einheit platform args
    let s₀ := (I.startzustand E start).2
    let s₁ := (Befehl.lesen 0 ref.index).nach eintritt s₀
    have step : E.system.ISchritt eintritt s₀ () [plan] s₁ :=
      ⟨.lesen 0 ref.index, rfl, rfl, rfl⟩
    have reached : E.system.IErreichbar s₀ s₁ := .schritt eintritt () [plan] .start step
    refine ⟨args, form.erfuellbar_aus_erreichbar platform start args s₁ reached ?_ ?_⟩
    · exact form.realisiert (ptrAmOrt ptrTypeUse ([ptrBinding], none)) platform args s₁
        rfl rfl rfl rfl
    · intro g guard
      cases guard

end Gabbro.Core.Ast.Semantik
