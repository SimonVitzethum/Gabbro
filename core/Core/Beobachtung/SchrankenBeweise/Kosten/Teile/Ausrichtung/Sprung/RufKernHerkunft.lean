/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/Sprung/RufKernHerkunft.lean
  Subject:   A cost table entry for a name can only come from a source function
             kernel of that name. At depth zero the table is the prologue table,
             at higher depth it is one applied estimation layer, and both lookups
             resolve through the source-function lookup.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufCalleeOhneMass

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A cost table entry of a reachable level names a declared function kernel. -/
theorem kostenEbene_lookup_findeKern (u : Ast.Unit) {d : Nat} {table : KostenTabelle}
    (computed : kostenEbene u d = some table) {name : Identifier} {cost : Nat}
    (lookup : table.lookup name = some cost) :
    ∃ kern : FunktionsKern, findeKern u.2 name = some kern := by
  have clean : unitHasAsyncLoop u.2 = false := by
    unfold kostenEbene at computed
    dsimp only at computed
    split at computed
    · rename_i hasLoop
      cases computed
    · rename_i h
      exact Bool.eq_false_iff.mpr h
  cases d with
  | zero =>
      have basis : kostenEbene u 0 =
          (funktionsKerne u.2).map (fun (id, kern) => (id, kern.prologKosten)) := by
        unfold kostenEbene
        dsimp only
        simp only [clean, Bool.false_eq_true, if_false]
        rfl
      have tableEq : table =
          (funktionsKerne u.2).map (fun (id, kern) => (id, kern.prologKosten)) :=
        Option.some.inj (by rw [← computed, basis])
      have basisLookup := prologTabelle_lookup u name
      rw [← tableEq] at basisLookup
      have resolved : (findeKern u.2 name).map FunktionsKern.prologKosten = some cost :=
        basisLookup.symm.trans lookup
      cases found : findeKern u.2 name with
      | none => simp only [found, Option.map_none, reduceCtorEq] at resolved
      | some kern => exact ⟨kern, rfl⟩
  | succ n =>
      have levelStep : kostenEbene u (n + 1) =
          (kostenEbene u n).bind (schaetzeAufrufebene (funktionsKerne u.2)) := by
        unfold kostenEbene
        dsimp only
        simp only [clean, Bool.false_eq_true, if_false]
        rw [volleAufrufEbenen_add]
        have oneLayer (inner : KostenTabelle) :
            volleAufrufEbenen (funktionsKerne u.2) 1 inner =
              schaetzeAufrufebene (funktionsKerne u.2) inner := by
          simp only [volleAufrufEbenen]
          cases layer : schaetzeAufrufebene (funktionsKerne u.2) inner <;> rfl
        cases hA : volleAufrufEbenen (funktionsKerne u.2) n
            ((funktionsKerne u.2).map fun entry => (entry.1, entry.2.prologKosten)) with
        | none => rfl
        | some inner => simp only [Option.bind_none, Option.bind_some, oneLayer inner]
      have bound := computed
      rw [levelStep] at bound
      obtain ⟨inner, innerDefined, layerEq⟩ := Option.bind_eq_some_iff.mp bound
      have layer : schaetzeAufrufebene (funktionsKerne u.2) inner = some table := layerEq
      have layerLookup := schaetzeAufrufebene_lookup layer name
      rw [lookup] at layerLookup
      cases found : findeKern u.2 name with
      | none => simp only [found, Option.bind_none, reduceCtorEq] at layerLookup
      | some kern => exact ⟨kern, rfl⟩

/-- The cost oracle of a finite unit prices a name only when it has a source
     kernel. The estimator's success supplies the finite unit. -/
theorem findeKern_aus_schaetzeEinheit {z : Wirkungsklasse → KlassenKostenzeile}
    {tab : KostenTabelle} {u : Ast.Unit} {E : Nat}
    (estimate : schaetzeEinheit z tab u = some E) {d : Nat} {table : KostenTabelle}
    (computed : kostenEbene u d = some table) {name : Identifier} {cost : Nat}
    (lookup : table.lookup name = some cost) :
    ∃ kern : FunktionsKern, findeKern u.2 name = some kern := by
  exact kostenEbene_lookup_findeKern u computed lookup

end Gabbro.Core.Beobachtung
