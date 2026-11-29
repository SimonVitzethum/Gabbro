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
  intro clean
  simp only [KeinColonTy, AsyncFrameLayout.type, variantValueType,
    AsyncFrameLayout.tag] at clean
  exact clean layout.name.val rfl

private theorem keinColonTy_ungleich (ty : Ty .value) (layout : AsyncFrameLayout)
    (clean : KeinColonTy ty) : ty ≠ layout.type := by
  intro same
  rw [same] at clean
  exact keinColonTy_cold layout clean

private theorem tyFits_variant_eq {ty : Ty .value} {layout : AsyncFrameLayout}
    (h : tyFits ty layout.type = true) : ty = layout.type := by
  dsimp only [AsyncFrameLayout.type, variantValueType] at h
  cases ty <;> simp only [tyFits] at h
  all_goals
    first | cases h | exact of_decide_eq_true h

private theorem tyFits_cold_false (ty : Ty .value) (layout : AsyncFrameLayout)
    (clean : KeinColonTy ty) : tyFits ty layout.type = false := by
  apply Bool.eq_false_iff.mpr
  intro trueFit
  exact keinColonTy_ungleich ty layout clean (tyFits_variant_eq trueFit)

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
      have noFit : tyFits ty layout.type = false :=
        tyFits_cold_false ty layout (clean ty (List.mem_cons_self : ty ∈ ty :: rest))
      simp only [noFit, Bool.not_false, if_true, reduceCtorEq]

theorem ruf_istHalt_beiKeinenArgumenten (frame : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) (callee : Funktion)
    (found : Funktion.finde frame.funktionen name = some callee)
    (noneArgs : frame.rufArgumente 0 args callee.parameter = none) :
    frame.ruf name args bind = frame.halt (.ungueltigerRuf name) := by
  unfold Rahmen.ruf
  rw [found]
  simp only [Id.run]
  rw [noneArgs]
  rfl

/-- A successful direct call onto an asynchronous head is impossible: its
    registered parameter is the private cold-frame type, which no source-shaped
    argument type matches. The call therefore halts with an invalid call. -/
theorem rufe_coldframe_istHalt (frame : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value))
    (layout : AsyncFrameLayout)
    (registered : (Funktion.finde frame.funktionen name).map Funktion.parameter = some [layout.type])
    (clean : ∀ ty ∈ args, KeinColonTy ty) :
    frame.ruf name args bind = frame.halt (.ungueltigerRuf name) := by
  cases found : Funktion.finde frame.funktionen name with
  | none =>
      simp only [found, Option.map_none] at registered
      cases registered
  | some callee =>
      simp only [found, Option.map_some] at registered
      have parameter : callee.parameter = [layout.type] := Option.some.inj registered
      apply ruf_istHalt_beiKeinenArgumenten frame name args bind callee found
      rw [parameter]
      exact rufArgumente_coldframe_none frame layout args clean

end Gabbro.Core.Beobachtung
