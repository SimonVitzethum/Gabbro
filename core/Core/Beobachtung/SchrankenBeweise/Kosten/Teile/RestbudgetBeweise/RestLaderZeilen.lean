module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestLader
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestProfilBasis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.OhneSchaetzung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Orte

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem decl_code_pos (d : Decl before after) : 0 < (decl d).code.length := by
  cases d with
  | constant name ordinary written valid value static fits =>
      simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]
      omega
  | function name ordinary params result valid measure body distinct returns effects =>
      simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]
      omega
  | record exported name fields valid distinct =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel, List.length_singleton]
      omega
  | tagged exported name first tail valid distinct =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel, List.length_singleton]
      omega
  | table item =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel, List.length_singleton]
      omega
  | effectGroup item =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel, List.length_singleton]
      omega
  | environment name abi row secret =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel, List.length_singleton]
      omega
  | asyncFunction args =>
      simp only [decl, Fragment.mitScope_code, asyncFunctionFragment,
        Fragment.anhaengen, Fragment.einzel, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem schaetzeDekl_pos (d : Decl before after) : 1 ≤ schaetzeDekl d := by
  cases d with
  | function name ordinary params result valid measure body distinct returns effects =>
      simp only [schaetzeDekl, Wirkungsklasse.kostenZeile_kosten]
      exact le_rfl
  | constant name ordinary written valid value static fits =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := decl_code_pos (Decl.constant name ordinary written valid value static fits)
      omega
  | record exported name fields valid distinct =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := decl_code_pos (Decl.record exported name fields valid distinct)
      omega
  | tagged exported name first tail valid distinct =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := decl_code_pos (Decl.tagged exported name first tail valid distinct)
      omega
  | table item =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := decl_code_pos (Decl.table item)
      omega
  | effectGroup item =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := decl_code_pos (Decl.effectGroup item)
      omega
  | environment name abi row secret =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := decl_code_pos (Decl.environment (before := before) name abi row secret)
      omega
  | asyncFunction args =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := decl_code_pos (Decl.asyncFunction args)
      omega

private theorem name_none_of_map (nm : Option Identifier) (h : nm.map Subtype.val = none) : nm = none := by
  cases nm with
  | none => rfl
  | some id =>
      cases h

private theorem vor_mapFest (continuation : KostenRestZeile) (len i : Nat) (inside : i < len)
    {place : KostenRestOrt}
    (lookup : ((continuation.vor len).map (fun row => some ⟨none, row⟩))[i]? = some (some place)) :
    place = ⟨none, continuation.zahle (len - i)⟩ := by
  rw [List.getElem?_map, KostenRestZeile.vor_an continuation len i inside] at lookup
  simp only [Option.map_some] at lookup
  exact (Option.some.inj (Option.some.inj lookup)).symm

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
      have eqPlace : place = ⟨none, continuation.zahle 1⟩ :=
        (Option.some.inj (Option.some.inj lookup)).symm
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
      have eqPlace := vor_mapFest continuation
        (decl (Decl.constant name ordinary written valid value static fits)).code.length 0 inside lookup
      subst place
      simp only [KostenRestZeile.zahle]
      omega
  | record exported name fields valid distinct =>
      simp only [declRestProfil, Option.some.injEq] at profile
      subst rows
      have inside : 0 < (decl (Decl.record exported name fields valid distinct)).code.length :=
        decl_code_pos _
      have eqPlace := vor_mapFest continuation
        (decl (Decl.record exported name fields valid distinct)).code.length 0 inside lookup
      subst place
      simp only [KostenRestZeile.zahle]
      omega
  | tagged exported name first tail valid distinct =>
      simp only [declRestProfil, Option.some.injEq] at profile
      subst rows
      have inside : 0 < (decl (Decl.tagged exported name first tail valid distinct)).code.length :=
        decl_code_pos _
      have eqPlace := vor_mapFest continuation
        (decl (Decl.tagged exported name first tail valid distinct)).code.length 0 inside lookup
      subst place
      simp only [KostenRestZeile.zahle]
      omega
  | table item =>
      simp only [declRestProfil, Option.some.injEq] at profile
      subst rows
      have inside : 0 < (decl (Decl.table item)).code.length := decl_code_pos _
      have eqPlace := vor_mapFest continuation (decl (Decl.table item)).code.length 0 inside lookup
      subst place
      simp only [KostenRestZeile.zahle]
      omega
  | effectGroup item =>
      simp only [declRestProfil, Option.some.injEq] at profile
      subst rows
      have inside : 0 < (decl (Decl.effectGroup item)).code.length := decl_code_pos _
      have eqPlace := vor_mapFest continuation (decl (Decl.effectGroup item)).code.length 0 inside lookup
      subst place
      simp only [KostenRestZeile.zahle]
      omega
  | environment name abi row secret =>
      simp only [declRestProfil, Option.some.injEq] at profile
      subst rows
      have inside : 0 < (decl (Decl.environment (before := before) name abi row secret)).code.length := decl_code_pos _
      have eqPlace := vor_mapFest continuation (decl (Decl.environment (before := before) name abi row secret)).code.length 0 inside lookup
      subst place
      simp only [KostenRestZeile.zahle]
      omega
  | asyncFunction args =>
      simp only [declRestProfil, Option.some.injEq] at profile
      subst rows
      have inside : 0 < (decl (Decl.asyncFunction args)).code.length := decl_code_pos _
      have eqPlace := vor_mapFest continuation (decl (Decl.asyncFunction args)).code.length 0 inside lookup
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
  rcases u with ⟨scope, body⟩
  unfold kostenRestAmOrt at value
  cases hrows : unitRestProfil ⟨scope, body⟩ depth with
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
              simp only [Option.bind_some, id_eq] at value
              split at value
              · rename_i agrees
                have owner : place.name = none := name_none_of_map place.name agrees
                have eqv : place.zeile.wert counts = v := Option.some.inj value
                subst v
                obtain ⟨tbl0, main0, inner, declRows, computed0, callee0, _, hdecls, same⟩ :=
                  unitRestProfil_zerlegung hrows
                have eqTable : tbl0 = table := Option.some.inj (computed0.symm.trans computed)
                subst tbl0
                have eqMain : main0 = main := Option.some.inj (callee0.symm.trans callee)
                subst main0
                have sameRows : rows = declRows ++ [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩] := same
                subst rows
                cases body with
                | done =>
                    simp only [unitBodyRestProfil, Option.some.injEq] at hdecls
                    subst declRows
                    simp only [List.nil_append, List.getElem?_cons_zero] at hslot
                    have eqPlace : place = ⟨none, ⟨1 + main + 1, []⟩⟩ := (Option.some.inj (Option.some.inj hslot)).symm
                    subst place
                    change (1 + main + 1) ≤ schaetzeEintritt table ⟨scope, UnitBody.done⟩
                    rw [show schaetzeEintritt table ⟨scope, UnitBody.done⟩ = 0 + 1 + main + 1 by
                      simp only [schaetzeEintritt, summeDeklarationen, befehlKosten,
                        Wirkungsklasse.kostenZeile_kosten, callee, Option.bind_eq_bind,
                        Option.bind_some]]
                    omega
                | step first rest =>
                    simp only at hdecls
                    simp only [unitBodyRestProfil] at hdecls
                    obtain ⟨left, leftProfile, tailProfile⟩ := Option.bind_eq_some_iff.mp hdecls
                    obtain ⟨right, rightProfile, sameRows'⟩ := Option.bind_eq_some_iff.mp tailProfile
                    cases sameRows'
                    have firstLen : 0 < (decl first).code.length := decl_code_pos first
                    have leftLength : left.length = (decl first).code.length :=
                      declRestProfil_laenge inner 0
                        (⟨summeDeklarationen rest + (1 + main + 1), []⟩ : KostenRestZeile)
                        first left leftProfile
                    have inFront : 0 < (left ++ right).length := by
                      rw [List.length_append]
                      omega
                    rw [List.getElem?_append_left inFront] at hslot
                    have leftHead : left[0]? = some (some place) := by
                      rw [← List.getElem?_append_left (by omega : 0 < left.length)]
                      exact hslot
                    have contFest := declRestProfil_firstFest inner 0
                      (⟨summeDeklarationen rest + (1 + main + 1), []⟩ : KostenRestZeile)
                      first (rows := left) (place := place) leftProfile leftHead owner
                    simp only [KostenRestZeile.wert] at value ⊢
                    simp only [schaetzeEintritt, summeDeklarationen, befehlKosten,
                      Wirkungsklasse.kostenZeile_kosten, callee, Option.bind_eq_bind,
                      Option.bind_some]
                    have paesseZero : place.zeile.paesse = [] := by
                      cases first with
                      | function name ordinary params result valid measure body distinct returns effects =>
                          simp only [declRestProfil, Option.bind_eq_some_iff] at leftProfile
                          obtain ⟨funRows, funProfile, sameFun⟩ := Option.bind_eq_some_iff.mp leftProfile
                          cases sameFun
                          simp only [List.getElem?_cons_zero] at leftHead
                          have eqPlace : place = ⟨none,
                            (⟨summeDeklarationen rest + (1 + main + 1), []⟩ : KostenRestZeile).zahle 1⟩ :=
                            (Option.some.inj leftHead).symm
                          subst place
                          rfl
                      | _ =>
                          simp only [declRestProfil, Option.some.injEq] at leftProfile
                          subst left
                          have eqPlace := vor_mapFest
                            (⟨summeDeklarationen rest + (1 + main + 1), []⟩ : KostenRestZeile)
                            (decl first).code.length 0 (decl_code_pos first) leftHead
                          subst place
                          rfl
                    simp only [paesseZero, List.map_nil, List.sum_nil, Nat.add_zero] at value ⊢
                    have costEq : (decl first).code.length = schaetzeDekl first := by
                      cases first with
                      | function name ordinary params result valid measure body distinct returns effects =>
                          simp only [schaetzeDekl, Wirkungsklasse.kostenZeile_kosten,
                            decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
                            List.length_append, List.length_cons, List.length_nil]
                      | _ =>
                          simp only [schaetzeDekl, fragmentKosten_laenge]
                    rw [← costEq] at contFest
                    omega
              · cases value

end Gabbro.Core.Beobachtung
