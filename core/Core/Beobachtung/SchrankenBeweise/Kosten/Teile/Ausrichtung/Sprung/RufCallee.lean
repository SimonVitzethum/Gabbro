/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/Sprung/RufCallee.lean
  Subject:   The callee-entry barrier for call costs. At the deeper level the
             first row of a function's prologue is priced by exactly the table
             entry the caller's call row reserves as the callee part. Hence the
             reached entry row is never more expensive than that reservation.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Funktionsort
public import Core.Beobachtung.SchrankenBeweise.Kosten.AufrufEbenen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufSupply

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The inner table a level uses to price calls of functions at that level. -/
private def innerBei (u : Ast.Unit) : Nat → Option KostenTabelle
  | 0 => none
  | n + 1 => (kostenEbene u n).map (fun t => some t)

/-- The level immediately above a level whose table is defined applies exactly
    one estimation layer. -/
private theorem kostenEbene_succ (u : Ast.Unit) (n : Nat)
    {inner : KostenTabelle} (defined : kostenEbene u n = some inner) :
    kostenEbene u (n + 1) = schaetzeAufrufebene (funktionsKerne u.2) inner := by
  unfold kostenEbene at defined ⊢
  rw [volleAufrufEbenen_add (kerne := funktionsKerne u.2) n 1]
  rw [defined]
  dsimp only
  cases layer : schaetzeAufrufebene (funktionsKerne u.2) inner
  · rfl
  · simp only [volleAufrufEbenen, layer, Option.bind_some]

/-- The prologue length is positive for a measured function and its pinned
    instruction cost equals the emitted length. -/
private theorem prolog_pos (m : Measure scope) :
    0 < (measurePrologue (some m)).code.length := by
  simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel, List.length_append,
    List.length_cons, List.length_nil]
  omega

private theorem prolog_kosten (m : Measure scope) :
    (measurePrologue (some m)).code.length = fragmentKosten (measurePrologue (some m)) := by
  simp only [fragmentKosten_laenge]

/-- At the entry of a measured function the first profile row has exactly the
    value of that function's entry in the cost table at the same level. At
    depth zero the body is disabled and only the prologue is charged; at a
    positive depth the prologue carries the estimated body and return cost. -/
theorem funktionEintritt_zeile_ist_tabelle
    (u : Ast.Unit) (d : Nat) (name : Identifier) {kern : FunktionsKern}
    {m : Measure kern.koerper.1} (found : findeKern u.2 name = some kern)
    (mass : kern.mass = some m)
    {table : KostenTabelle} (computed : kostenEbene u d = some table)
    {pc : Nat} {rows : List (Option KostenRestZeile)}
    (profile : funktionRestProfil (innerBei u d) pc (some m) kern.koerper.2.2 = some rows)
    {cost : Nat} (lookup : table.lookup name = some cost)
    (counts : Nat → Option Nat) :
    ∃ row, rows[0]? = some (some row) ∧ row.wert counts = cost := by
  cases d with
  | zero =>
      have basis : kostenEbene u 0 =
          (funktionsKerne u.2).map (fun (id, k) => (id, k.prologKosten)) := by
        rfl
      have tableEq : table = (funktionsKerne u.2).map (fun (id, k) => (id, k.prologKosten)) :=
        Option.some.inj (by rw [← computed, basis])
      have lookupBasis : table.lookup name = some (fragmentKosten (measurePrologue (some m))) := by
        rw [tableEq]
        rw [prologTabelle_lookup u name]
        rw [found]
        simp only [Option.map_some, FunktionsKern.prologKosten]
        congr 2
        exact mass.symm
      have costEq : cost = fragmentKosten (measurePrologue (some m)) :=
        Option.some.inj (lookupBasis.symm.trans lookup)
      let prolog := (measurePrologue (some m)).code.length
      have positive : 0 < prolog := by simpa only [prolog] using prolog_pos m
      simp only [funktionRestProfil] at profile
      cases profile
      refine ⟨(⟨0, []⟩ : KostenRestZeile).zahle prolog, ?_, ?_⟩
      · rw [List.getElem?_map, KostenRestZeile.vor_an _ _ 0 positive, Option.map_some]
        simp only [prolog, KostenRestZeile.zahle, Nat.sub_zero]
        rfl
      · simp only [KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil, List.sum_nil,
          Nat.add_zero]
        rw [costEq]
        exact prolog_kosten m
  | succ n =>
      let inner : KostenTabelle :=
        match (kostenEbene u n) with
        | some t => t
        | none => []
      have innerDefined : kostenEbene u n = some inner := by
        dsimp only [inner]
        cases computed : kostenEbene u n with
        | none =>
            have impossible : kostenEbene u (n + 1) = none := by
              unfold kostenEbene
              rw [volleAufrufEbenen_add (kerne := funktionsKerne u.2) n 1, computed]
              rfl
            rw [impossible] at computed
            cases computed
        | some t => rfl
      have succEq : table = schaetzeAufrufebene (funktionsKerne u.2) inner :=
        Option.some.inj ((kostenEbene_succ u n innerDefined).symm.trans computed)
      have layer : schaetzeAufrufebene (funktionsKerne u.2) inner = some table := by
        rw [← succEq]
        exact computed
      have layerLookup := schaetzeAufrufebene_lookup layer name
      rw [found] at layerLookup
      dsimp only at layerLookup
      let oracle := fun callee site => (inner.lookup callee).map (site + ·)
      obtain ⟨bodyCost, bodyEstimate, costEq⟩ :=
        Option.bind_eq_some_iff.mp (by
          have : (schaetzeBracedBlock oracle kern.koerper.2.2).map
              (fun ticks => kern.prologKosten + ticks + befehlKosten .rueckVoid) = some cost := by
            simpa only [oracle] using layerLookup.symm.trans lookup
          exact this)
      let returnRow : KostenRestZeile := ⟨1, []⟩
      let prolog := (measurePrologue (some m)).code.length
      have positive : 0 < prolog := by simpa only [prolog] using prolog_pos m
      simp only [innerBei, funktionRestProfil, innerDefined, Option.map_some, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, Option.some.injEq] at profile
      obtain ⟨profileCost, profileEstimate, rowsEq⟩ := profile
      subst rows
      have costBody : profileCost = bodyCost :=
        Option.some.inj (profileEstimate.symm.trans bodyEstimate)
      subst profileCost
      have valueEq : cost = prolog + (bodyCost + 1) := by
        rw [costEq]
        simp only [befehlKosten, Wirkungsklasse.kostenZeile_kosten]
        simp only [FunktionsKern.prologKosten, prolog_kosten]
        omega
      refine ⟨(returnRow.zahle bodyCost).zahle prolog, ?_, ?_⟩
      · rw [List.getElem?_map, KostenRestZeile.vor_an _ _ 0 positive, Option.map_some]
        simp only [prolog, KostenRestZeile.zahle, Nat.sub_zero]
        rfl
      · simp only [KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil, List.sum_nil,
          Nat.add_zero]
        exact valueEq

end Gabbro.Core.Beobachtung
