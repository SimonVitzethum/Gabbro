module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestProfilBasis

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem kostenProfil_bind_some {α β : Type} {x : Option α} {f : α → Option β}
    {y : β} (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem schleifenRestZeilen_laenge (tail : KostenRestZeile) (test init cond body exit passes : Nat) :
    (schleifenRestZeilen tail test init cond body exit passes).1.length = init + cond + 1 := by
  simp only [schleifenRestZeilen, List.length_append, KostenRestZeile.vor_laenge,
    List.length_singleton]

mutual

/-- A successful statement profile has exactly one row per emitted instruction. -/
theorem stmtRestProfil_laenge (oracle : Identifier → Nat → Option Nat)
    (tree : Stmt result before after) (pc : Nat) (tail : KostenRestZeile)
    (rows : KostenRestProfil) (profile : stmtRestProfil oracle pc tail tree = some rows) :
    rows.length = (stmt tree).code.length :=
  match tree with
  | .whileBounded condition bound _ _ _ body => by
    simp only [stmtRestProfil] at profile
    obtain ⟨cost, _, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨bodyRows, bodyProfile, same⟩ := kostenProfil_bind_some profile
    cases same
    have bodyLength := bracedRestProfil_laenge oracle body _ _ bodyRows bodyProfile
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
      List.length_append, schleifenRestZeilen_laenge, List.length_singleton, bodyLength]
    omega
  | .forRange _ _ low high _ _ body => by
    simp only [stmtRestProfil] at profile
    obtain ⟨cost, _, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨bodyRows, bodyProfile, same⟩ := kostenProfil_bind_some profile
    cases same
    have bodyLength := bracedRestProfil_laenge oracle body _ _ bodyRows bodyProfile
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
      List.length_append, schleifenRestZeilen_laenge, List.length_cons, List.length_nil,
      bodyLength]
    omega
  | .ite condition yes no => by
    simp only [stmtRestProfil] at profile
    obtain ⟨noCost, _, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨yesRows, yesProfile, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨noRows, noProfile, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨yesCost, _, same⟩ := kostenProfil_bind_some profile
    cases same
    have yesLength := bracedRestProfil_laenge oracle yes _ _ yesRows yesProfile
    have noLength := bracedRestProfil_laenge oracle no _ _ noRows noProfile
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_singleton, KostenRestZeile.vor_laenge, yesLength, noLength]
  | .variantMatch value arms => by
    simp only [stmtRestProfil] at profile
    obtain ⟨cost, _, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨armRows, armProfile, same⟩ := kostenProfil_bind_some profile
    cases same
    have armLength := armsRestProfil_laenge oracle arms _ _ armRows armProfile
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_singleton, KostenRestZeile.vor_laenge, armLength]
  | .letValue .. | .assignVar .. | .ret .. | .retVoid .. | .letMutable ..
  | .directCall .. | .bindDirect .. | .tupleBind .. | .assignField ..
  | .letMutableValue .. | .letOption .. | .retOption .. | .letRegion .. | .forever ..
  | .access .. => by
    all_goals
      simp only [stmtRestProfil] at profile
      obtain ⟨cost, _, same⟩ := kostenProfil_bind_some profile
      cases same
      exact KostenRestZeile.vor_laenge _ _
termination_by structural tree

theorem blockRestProfil_laenge (oracle : Identifier → Nat → Option Nat)
    (tree : Block result before after) (pc : Nat) (tail : KostenRestZeile)
    (rows : KostenRestProfil) (profile : blockRestProfil oracle pc tail tree = some rows) :
    rows.length = (block tree).code.length :=
  match tree with
  | .done => by
    cases profile
    rfl
  | .step first rest => by
    simp only [blockRestProfil] at profile
    obtain ⟨cost, _, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨left, hleft, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨right, hright, same⟩ := kostenProfil_bind_some profile
    cases same
    have leftLength := stmtRestProfil_laenge oracle first _ _ left hleft
    have rightLength := blockRestProfil_laenge oracle rest _ _ right hright
    simp only [block, Fragment.anhaengen, List.length_append, leftLength, rightLength]
termination_by structural tree

theorem bracedRestProfil_laenge (oracle : Identifier → Nat → Option Nat)
    (tree : BracedBlock result before) (pc : Nat) (tail : KostenRestZeile)
    (rows : KostenRestProfil) (profile : bracedRestProfil oracle pc tail tree = some rows) :
    rows.length = (bracedBlock tree).code.length :=
  match tree with
  | .braces body => by
    simp only [bracedRestProfil] at profile
    obtain ⟨inner, hinner, same⟩ := kostenProfil_bind_some profile
    cases same
    have bodyLength := blockRestProfil_laenge oracle body _ _ inner hinner
    simp only [bracedBlock, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
      List.length_append, List.length_singleton, bodyLength]
termination_by structural tree

theorem armsRestProfil_laenge (oracle : Identifier → Nat → Option Nat)
    (tree : VariantArms result scope allowed labels payloads) (pc : Nat) (tail : KostenRestZeile)
    (rows : KostenRestProfil) (profile : armsRestProfil oracle pc tail tree = some rows) :
    rows.length = (variantArms tree).body.code.length :=
  match tree with
  | .done => by
    cases profile
    rfl
  | .nullary _ _ body rest => by
    simp only [armsRestProfil] at profile
    obtain ⟨left, hleft, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨right, hright, same⟩ := kostenProfil_bind_some profile
    cases same
    have leftLength := bracedRestProfil_laenge oracle body _ _ left hleft
    have rightLength := armsRestProfil_laenge oracle rest _ _ right hright
    simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_singleton, leftLength, rightLength]
  | .payload _ _ _ body rest => by
    simp only [armsRestProfil] at profile
    obtain ⟨left, hleft, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨right, hright, same⟩ := kostenProfil_bind_some profile
    cases same
    have leftLength := bracedRestProfil_laenge oracle body _ _ left hleft
    have rightLength := armsRestProfil_laenge oracle rest _ _ right hright
    simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
      Fragment.mitScope_code, List.length_append, List.length_cons, List.length_nil,
      leftLength, rightLength]
    omega
  | .wildcard body _ _ => bracedRestProfil_laenge oracle body pc tail rows profile
termination_by structural tree

end

end Gabbro.Core.Beobachtung
