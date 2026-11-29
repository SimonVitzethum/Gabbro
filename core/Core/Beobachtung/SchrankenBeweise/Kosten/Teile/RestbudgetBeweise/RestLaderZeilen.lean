module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.OhneSchaetzung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestLader

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem decl_code_pos (d : Decl before after) : 0 < (decl d).code.length := by
  cases d with
  | constant name ordinary written valid value static fits =>
      simp only [decl, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      omega
  | function name ordinary params result valid measure body distinct returns effects =>
      simp only [decl, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      omega
  | record exported name fields valid distinct =>
      simp only [decl, Fragment.einzel, List.length_singleton]
  | tagged exported name first tail valid distinct =>
      simp only [decl, Fragment.einzel, List.length_singleton]
  | table item =>
      simp only [decl, Fragment.einzel, List.length_singleton]
  | effectGroup item =>
      simp only [decl, Fragment.einzel, List.length_singleton]
  | environment name abi row secret =>
      simp only [decl, Fragment.einzel, List.length_singleton]
  | asyncFunction args =>
      simp only [decl, asyncFunctionFragment, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]
      omega

private theorem schaetzeDekl_pos (d : Decl before after) : 1 ≤ schaetzeDekl d := by
  cases d with
  | function name ordinary params result valid measure body distinct returns effects =>
      simp only [schaetzeDekl, Wirkungsklasse.kostenZeile_kosten]
  | _ =>
      simpa only [schaetzeDekl, fragmentKosten_laenge] using decl_code_pos d

private theorem mapSome_name (name : Identifier) (row : Option KostenRestZeile)
    {place : KostenRestOrt} (h : Option.map (KostenRestOrt.mk (some name)) row = some place) :
    place.name = some name := by
  cases row with
  | none => cases h
  | some value =>
      simp only [Option.map_some, Option.some.injEq] at h
      subst place
      rfl

/-- The first row of a declaration profile stays within the declaration's own
    cost, when that row belongs to the loader's own band. -/
private theorem declRestProfil_firstFest (inner : Option KostenTabelle) (pc : Nat)
    (continuation : KostenRestZeile) (d : Decl before after)
    {rows : List (Option KostenRestOrt)} {place : KostenRestOrt}
    (profile : declRestProfil inner pc continuation d = some rows)
    (lookup : rows[0]? = some (some place)) (owner : place.name = none) :
    place.zeile.fest ≤ continuation.fest + (decl d).code.length := by
  cases d with
  | function name ordinary params result valid measure body distinct returns effects =>
      simp only [declRestProfil, Option.bind_eq_some_iff] at profile
      obtain ⟨funRows, funProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      simp only [List.getElem?_cons_zero] at lookup
      have eqPlace : place = ⟨none, continuation.zahle 1⟩ := Option.some.inj lookup
      subst place
      simp only [KostenRestZeile.zahle]
      have length : 0 < (decl (Decl.function name ordinary params result valid measure body distinct
        returns effects)).code.length := decl_code_pos _
      omega
  | constant name ordinary written valid value static fits =>
      simp only [declRestProfil, Option.some.injEq] at profile
      subst rows
      have inside : 0 < (decl (Decl.constant name ordinary written valid value static fits)).code.length :=
        decl_code_pos _
      rw [List.getElem?_map, List.getElem?_range inside, Option.map_some] at lookup
      have eqPlace : place = ⟨none, continuation.zahle
        ((decl (Decl.constant name ordinary written valid value static fits)).code.length - 0)⟩ :=
        Option.some.inj lookup
      subst place
      simp only [KostenRestZeile.zahle]
      omega
  | record exported name fields valid distinct =>
      simp only [declRestProfil, Option.some.injEq] at profile
      subst rows
      rw [List.getElem?_map, List.getElem?_range (by simp only [decl, Fragment.einzel, List.length_singleton]),
        Option.map_some] at lookup
      have eqPlace : place = ⟨none, continuation.zahle 1⟩ := Option.some.inj lookup
      subst place
      simp only [KostenRestZeile.zahle, decl, Fragment.einzel, List.length_singleton]
      omega
  | tagged exported name first tail valid distinct =>
      simp only [declRestProfil, Option.some.injEq] at profile
      subst rows
      rw [List.getElem?_map, List.getElem?_range (by simp only [decl, Fragment.einzel, List.length_singleton]),
        Option.map_some] at lookup
      have eqPlace : place = ⟨none, continuation.zahle 1⟩ := Option.some.inj lookup
      subst place
      simp only [KostenRestZeile.zahle, decl, Fragment.einzel, List.length_singleton]
      omega
  | table item =>
      simp only [declRestProfil, Option.some.injEq] at profile
      subst rows
      rw [List.getElem?_map, List.getElem?_range (by simp only [decl, Fragment.einzel, List.length_singleton]),
        Option.map_some] at lookup
      have eqPlace : place = ⟨none, continuation.zahle 1⟩ := Option.some.inj lookup
      subst place
      simp only [KostenRestZeile.zahle, decl, Fragment.einzel, List.length_singleton]
      omega
  | effectGroup item =>
      simp only [declRestProfil, Option.some.injEq] at profile
      subst rows
      rw [List.getElem?_map, List.getElem?_range (by simp only [decl, Fragment.einzel, List.length_singleton]),
        Option.map_some] at lookup
      have eqPlace : place = ⟨none, continuation.zahle 1⟩ := Option.some.inj lookup
      subst place
      simp only [KostenRestZeile.zahle, decl, Fragment.einzel, List.length_singleton]
      omega
  | environment name abi row secret =>
      simp only [declRestProfil, Option.some.injEq] at profile
      subst rows
      rw [List.getElem?_map, List.getElem?_range (by simp only [decl, Fragment.einzel, List.length_singleton]),
        Option.map_some] at lookup
      have eqPlace : place = ⟨none, continuation.zahle 1⟩ := Option.some.inj lookup
      subst place
      simp only [KostenRestZeile.zahle, decl, Fragment.einzel, List.length_singleton]
      omega
  | asyncFunction args =>
      simp only [declRestProfil, Option.some.injEq] at profile
      subst rows
      have inside : 0 < (decl (Decl.asyncFunction args)).code.length := decl_code_pos _
      rw [List.getElem?_map, List.getElem?_range inside, Option.map_some] at lookup
      have eqPlace : place = ⟨none, continuation.zahle
        ((decl (Decl.asyncFunction args)).code.length - 0)⟩ := Option.some.inj lookup
      subst place
      simp only [KostenRestZeile.zahle]
      omega

/-- The first row of a unit profile stays under the loader estimate. -/
theorem kostenRestAmOrt_null_le_eintritt {u : Ast.Unit} {depth : Nat}
    {table : KostenTabelle} {main : Nat}
    (computed : kostenEbene u depth = some table) (callee : table.lookup mainName = some main)
    {counts : Nat → Option Nat} {v : Nat}
    (value : kostenRestAmOrt u depth 0 none counts = some v) :
    v ≤ schaetzeEintritt table u := by
  unfold kostenRestAmOrt at value
  cases hrows : unitRestProfil u depth with
  | none => simp only [hrows, Option.bind_eq_bind, Option.bind_none] at value; cases value
  | some rows =>
      simp only [hrows, Option.bind_eq_bind, Option.bind_some] at value
      cases hslot : rows[0]? with
      | none => simp only [hslot, Option.bind_eq_bind, Option.bind_none] at value; cases value
      | some slot =>
          simp only [hslot, Option.bind_eq_bind, Option.bind_some, Option.join] at value
          cases slot with
          | none => cases value
          | some place =>
              simp only [Option.join_some, Option.bind_some, Option.some.injEq] at value
              split at value
              · rename_i agrees
                simp only [Option.map_none] at agrees
                subst v
                obtain ⟨found, selected, inner, declRows, _, foundMain, _, hdecls, same⟩ :=
                  unitRestProfil_zerlegung hrows
                have eqTable : found = table := Option.some.inj ((Option.some.inj found).symm.trans computed)
                subst found
                have eqMain : selected = main := Option.some.inj ((Option.some.inj foundMain).symm.trans callee)
                subst selected
                have sameRows : rows = declRows ++ [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩] :=
                  Option.some.inj same.symm
                subst rows
                cases body : u.2 with
                | done =>
                    simp only [unitBodyRestProfil, List.nil_append, List.getElem?_cons_zero] at hslot
                    have eqPlace : place = ⟨none, ⟨1 + main + 1, []⟩⟩ := Option.some.inj hslot
                    subst place
                    simp only [KostenRestZeile.wert, schaetzeEintritt, summeDeklarationen,
                      List.foldl_nil]
                    omega
                | step first rest =>
                    have firstLen : 0 < (decl first).code.length := decl_code_pos first
                    have inFront : 0 < declRows.length := by
                      have declRowLength := declRestProfil_laenge inner 0
                        (⟨summeDeklarationen rest + (1 + main + 1), []⟩ : KostenRestZeile)
                        first declRows hdecls
                      omega
                    rw [List.getElem?_append_left inFront] at hslot
                    simp only [unitBodyRestProfil] at hdecls
                    obtain ⟨left, leftProfile, tailProfile⟩ := Option.bind_eq_some_iff.mp hdecls
                    obtain ⟨right, rightProfile, sameRows'⟩ := Option.bind_eq_some_iff.mp tailProfile
                    cases sameRows'
                    have leftHead : left[0]? = some (some place) := by
                      simpa only [List.getElem?_append_left (by
                        have ll := declRestProfil_laenge inner 0
                          (⟨summeDeklarationen rest + (1 + main + 1), []⟩ : KostenRestZeile)
                          first left leftProfile
                        omega)] using hslot
                    have contFest := declRestProfil_firstFest inner 0
                      (⟨summeDeklarationen rest + (1 + main + 1), []⟩ : KostenRestZeile)
                      first left leftProfile leftHead (by
                        simpa only [Option.map_none] using agrees)
                    simp only [KostenRestZeile.wert] at value ⊢
                    simp only [schaetzeEintritt, summeDeklarationen]
                    have festBound : place.zeile.fest ≤
                        (summeDeklarationen rest + (1 + main + 1)) + (decl first).code.length := contFest
                    have paesseZero : place.zeile.paesse = [] := by
                      -- the first row of a declaration profile is a straight-line row
                      cases first with
                      | function name ordinary params result valid measure body distinct returns effects =>
                          simp only [declRestProfil, Option.bind_eq_some_iff] at leftProfile
                          obtain ⟨funRows, funProfile, sameFun⟩ := Option.bind_eq_some_iff.mp leftProfile
                          cases sameFun
                          simp only [List.getElem?_cons_zero] at leftHead
                          have eqPlace : place = ⟨none,
                            (⟨summeDeklarationen rest + (1 + main + 1), []⟩ : KostenRestZeile).zahle 1⟩ :=
                            Option.some.inj leftHead
                          subst place
                          rfl
                      | _ =>
                          simp only [declRestProfil, Option.some.injEq] at leftProfile
                          subst left
                          cases h0 : (decl first).code.length with
                          | zero => cases decl_code_pos first
                          | succ n =>
                              rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some] at leftHead
                              have eqPlace : place = ⟨none,
                                (⟨summeDeklarationen rest + (1 + main + 1), []⟩ : KostenRestZeile).zahle
                                  (Nat.succ n - 0)⟩ := Option.some.inj leftHead
                              subst place
                              rfl
                    simp only [paesseZero, List.map_nil, List.sum_nil, Nat.add_zero] at value ⊢
                    have costEq : (decl first).code.length = schaetzeDekl first := by
                      cases first with
                      | function name ordinary params result valid measure body distinct returns effects =>
                          simp only [schaetzeDekl, Wirkungsklasse.kostenZeile_kosten,
                            decl, Fragment.anhaengen, Fragment.einzel, List.length_append,
                            List.length_cons, List.length_nil]
                      | _ =>
                          simp only [schaetzeDekl, fragmentKosten_laenge]
                    rw [← costEq] at festBound
                    omega
              · cases value

end Gabbro.Core.Beobachtung
