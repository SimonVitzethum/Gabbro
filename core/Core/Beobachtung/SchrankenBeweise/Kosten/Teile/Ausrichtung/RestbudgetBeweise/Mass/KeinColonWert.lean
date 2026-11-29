/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/KeinColonWert.lean
  Subject:   Generated cold-frame tags cannot be supplied by source-shaped
             values, so a direct call to an asynchronous head halts.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.EintrittKern

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A type carries no generated private variant tag. -/
def KeinColonTy : Ty .value → Prop
  | .variant name _ _ _ => ∀ suffix, name ≠ ':' :: suffix
  | .variantSchema name _ _ _ => ∀ suffix, name ≠ ':' :: suffix
  | .array element _ => KeinColonTy element
  | .product head tail => KeinColonTy head ∧ KeinColonTy tail
  | .record _ _ layout => KeinColonTy layout
  | .sum head tail => KeinColonTy head ∧ KeinColonTy tail
  | .regionView element => KeinColonTy element
  | .ptr _ _ referent => KeinColonTy referent
  | _ => True

/-- A dynamic value carries no generated private variant tag. -/
def KeinColonWert (value : Dynamisch) : Prop := KeinColonTy value.1

/-- The optional slot form used by frame locals and temporaries. -/
def KeinColonOpt : Option Dynamisch → Prop
  | none => True
  | some value => KeinColonWert value

private theorem keinColonTy_cold (layout : AsyncFrameLayout) :
    ¬ KeinColonTy layout.type := by
  dsimp only [AsyncFrameLayout.type, variantValueType, KeinColonTy]
  intro clean
  exact clean layout.name.val rfl

private theorem keinColonTy_ungleich (ty : Ty .value) (layout : AsyncFrameLayout)
    (clean : KeinColonTy ty) : ty ≠ layout.type := by
  intro same
  rw [same] at clean
  exact keinColonTy_cold layout clean

private theorem tyFits_cold_false (ty : Ty .value) (layout : AsyncFrameLayout)
    (clean : KeinColonTy ty) : tyFits ty layout.type = false := by
  cases ty with
  | bool => rfl
  | int lo hi =>
      simp only [tyFits]
      have different : ¬ (.int lo hi : Ty .value) = layout.type := by
        intro same
        cases same
      simp only [different, decide_false]
  | array element count =>
      simp only [tyFits]
      have different : ¬ (.array element count : Ty .value) = layout.type := by
        intro same
        cases same
      simp only [different, decide_false]
  | _ =>
      simp only [tyFits]
      have different : ty ≠ layout.type := keinColonTy_ungleich ty layout clean
      simp only [different, decide_false]

/-- Direct call arguments whose types are source-shaped cannot match the
    generated cold-frame parameter of an asynchronous head. -/
theorem rufArgumente_coldframe_none (frame : Rahmen) (layout : AsyncFrameLayout)
    (sources : List (Ty .value))
    (clean : ∀ ty ∈ sources, KeinColonTy ty) :
    frame.rufArgumente 0 sources [layout.type] = none := by
  induction sources generalizing frame with
  | nil => rfl
  | cons ty rest ih =>
      simp only [Rahmen.rufArgumente]
      have noFit : tyFits ty layout.type = false := tyFits_cold_false ty layout (clean ty (List.mem_cons_self _ _))
      simp only [noFit, Bool.not_false, if_true, reduceCtorEq]

/-- A successful direct call onto an asynchronous head is impossible: its
    registered parameter is the private cold-frame type, which no source-shaped
    argument type matches. The call therefore halts with an invalid call. -/
theorem rufe_coldframe_halt (frame : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value))
    (layout : AsyncFrameLayout)
    (registered : (Funktion.finde frame.funktionen name).map Funktion.parameter = some [layout.type])
    (clean : ∀ ty ∈ args, KeinColonTy ty) :
    (frame.ruf name args bind).stopp.isSome = true := by
  unfold Rahmen.ruf
  cases found : Funktion.finde frame.funktionen name with
  | none =>
      simp only [found, Option.map_none, Id.run, Rahmen.halt, Option.isSome_some,
        reduceCtorEq]
  | some callee =>
      simp only [found, Option.map_some] at registered
      have parameter : callee.parameter = [layout.type] := Option.some.inj registered
      rw [parameter]
      have noArgs := rufArgumente_coldframe_none frame layout args clean
      simp only [noArgs, Id.run, Rahmen.halt, Option.isSome_some, reduceCtorEq]

end Gabbro.Core.Beobachtung
