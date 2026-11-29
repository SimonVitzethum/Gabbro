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

/-- The table a level uses to price calls of functions at that level. -/
def innerBei (u : Ast.Unit) : Nat → Option (Option KostenTabelle)
  | 0 => some none
  | n + 1 => (kostenEbene u n).map (fun t => some t)

/-- The level immediately above a level whose table is defined applies exactly
    one estimation layer. -/
private theorem kostenEbene_succ (u : Ast.Unit) (n : Nat)
    {inner : KostenTabelle} (defined : kostenEbene u n = some inner) :
    kostenEbene u (n + 1) = schaetzeAufrufebene (funktionsKerne u.2) inner := by
  have clean : unitHasAsyncLoop u.2 = false := by
    have probed := defined
    unfold kostenEbene at probed
    dsimp only at probed
    split at probed
    · rename_i hasLoop
      cases probed
    · rename_i h
      exact Bool.eq_false_iff.mpr h
  unfold kostenEbene at defined ⊢
  simp only [clean, Bool.false_eq_true, if_false] at defined ⊢
  rw [volleAufrufEbenen_add (kerne := funktionsKerne u.2) n 1]
  rw [defined]
  change volleAufrufEbenen (funktionsKerne u.2) 1 inner =
    schaetzeAufrufebene (funktionsKerne u.2) inner
  cases layer : schaetzeAufrufebene (funktionsKerne u.2) inner
  · simp only [volleAufrufEbenen, layer, Option.bind_none]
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
    {inner : Option KostenTabelle} (innerEq : innerBei u d = some inner)
    {pc : Nat} {rows : List (Option KostenRestZeile)}
    (profile : funktionRestProfil inner pc (some m) kern.koerper.2.2 = some rows)
    {cost : Nat} (lookup : table.lookup name = some cost)
    (counts : Nat → Option Nat) :
    ∃ row, rows[0]? = some (some row) ∧ row.wert counts = cost := by
  have clean : unitHasAsyncLoop u.2 = false := by
    have probed := computed
    unfold kostenEbene at probed
    dsimp only at probed
    split at probed
    · rename_i hasLoop
      cases probed
    · rename_i h
      exact Bool.eq_false_iff.mpr h
  cases d with
  | zero =>
      simp only [innerBei, Option.some.injEq] at innerEq
      subst inner
      have basis : kostenEbene u 0 =
          (funktionsKerne u.2).map (fun (id, k) => (id, k.prologKosten)) := by
        unfold kostenEbene
        dsimp only
        simp only [clean, Bool.false_eq_true, if_false]
        rfl
      have tableEq : table = (funktionsKerne u.2).map (fun (id, k) => (id, k.prologKosten)) :=
        Option.some.inj (by rw [← computed, basis])
      have lookupBasis : table.lookup name = some (fragmentKosten (measurePrologue (some m))) := by
        rw [tableEq]
        rw [prologTabelle_lookup u name]
        rw [found]
        simp only [Option.map_some, FunktionsKern.prologKosten]
        rw [mass]
      have costEq : cost = fragmentKosten (measurePrologue (some m)) :=
        (Option.some.inj (lookupBasis.symm.trans lookup)).symm
      let prolog := (measurePrologue (some m)).code.length
      have positive : 0 < prolog := by simpa only [prolog] using prolog_pos m
      simp only [funktionRestProfil] at profile
      cases profile
      refine ⟨(⟨0, []⟩ : KostenRestZeile).zahle prolog, ?_, ?_⟩
      · rw [List.getElem?_append_left (by
          simp only [List.length_map, KostenRestZeile.vor_laenge]
          exact positive)]
        rw [List.getElem?_map, KostenRestZeile.vor_an _ _ 0 positive, Option.map_some]
        simp only [prolog, KostenRestZeile.zahle, Nat.sub_zero]
      · simp only [KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil, List.sum_nil,
          Nat.add_zero]
        rw [costEq]
        exact prolog_kosten m
  | succ n =>
      obtain ⟨innerTable, innerDefined, innerNow⟩ :
          ∃ t : KostenTabelle, kostenEbene u n = some t ∧ inner = some t := by
        simp only [innerBei] at innerEq
        cases tableBefore : kostenEbene u n with
        | none => simp only [tableBefore, Option.map_none, reduceCtorEq] at innerEq
        | some t =>
            simp only [tableBefore, Option.map_some, Option.some.injEq] at innerEq
            exact ⟨t, rfl, innerEq.symm⟩
      subst inner
      let oracle := fun callee site => (innerTable.lookup callee).map (site + ·)
      have layer : schaetzeAufrufebene (funktionsKerne u.2) innerTable = some table :=
        (computed.symm.trans (kostenEbene_succ u n innerDefined)).symm
      have layerLookup := schaetzeAufrufebene_lookup layer name
      rw [found] at layerLookup
      simp only [Option.bind_some] at layerLookup
      have mappedCost : (schaetzeBracedBlock oracle kern.koerper.2.2).map
          (fun ticks => kern.prologKosten + ticks + befehlKosten .rueckVoid) = some cost := by
        simpa only [oracle] using layerLookup.symm.trans lookup
      cases hbody : schaetzeBracedBlock oracle kern.koerper.2.2 with
      | none => simp only [hbody, Option.map_none, reduceCtorEq] at mappedCost
      | some bodyCost =>
          have hc : some cost =
              some (kern.prologKosten + bodyCost + befehlKosten .rueckVoid) := by
            simpa only [hbody, Option.map_some] using mappedCost.symm
          have costEq : cost = kern.prologKosten + bodyCost + befehlKosten .rueckVoid :=
            Option.some.inj hc
          let returnRow : KostenRestZeile := ⟨1, []⟩
          let prolog := (measurePrologue (some m)).code.length
          have positive : 0 < prolog := by simpa only [prolog] using prolog_pos m
          simp only [funktionRestProfil, innerDefined, Option.bind_eq_bind] at profile
          obtain ⟨profileCost, profileEstimate, profile2⟩ := Option.bind_eq_some_iff.mp profile
          obtain ⟨bodyRows, hrows, rowsEq⟩ := Option.bind_eq_some_iff.mp profile2
          cases rowsEq
          have costBody : profileCost = bodyCost :=
            Option.some.inj (profileEstimate.symm.trans (by simpa only [oracle] using hbody))
          subst profileCost
          have prologEq : kern.prologKosten = prolog := by
            simp only [FunktionsKern.prologKosten, mass, prolog, prolog_kosten]
          have valueEq : cost = prolog + (bodyCost + 1) := by
            rw [costEq, prologEq]
            simp only [befehlKosten, Wirkungsklasse.kostenZeile_kosten]
            omega
          refine ⟨(returnRow.zahle bodyCost).zahle prolog, ?_, ?_⟩
          · rw [List.getElem?_map]
            rw [List.getElem?_append_left (by
              simp only [List.length_append, List.length_map, KostenRestZeile.vor_laenge]
              omega)]
            rw [List.getElem?_append_left (by
              simpa only [KostenRestZeile.vor_laenge] using positive)]
            rw [KostenRestZeile.vor_an _ _ 0 positive, Option.map_some]
            simp only [prolog, returnRow, KostenRestZeile.zahle, Nat.sub_zero]
          · simp only [returnRow, KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil,
              List.sum_nil, Nat.add_zero]
            exact valueEq.symm

/-- Split the generated unit rows into the cost table, the loader cost, the
    inner call table and the declaration rows, including the level oracle. -/
private theorem profilDaten {u : Ast.Unit} {d : Nat} {unitRows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u d = some unitRows) :
    ∃ table main inner declRows,
      kostenEbene u d = some table ∧
      table.lookup mainName = some main ∧
      innerBei u d = some inner ∧
      unitBodyRestProfil inner 0 (1 + main + 1) u.2 = some declRows ∧
      unitRows = declRows ++ [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩] := by
  unfold unitRestProfil at profile
  cases d with
  | zero =>
      simp only [innerBei] at profile
      obtain ⟨table, htable, p1⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨main, hmain, p2⟩ := Option.bind_eq_some_iff.mp p1
      obtain ⟨inner, innerBind, p3⟩ := Option.bind_eq_some_iff.mp p2
      obtain ⟨declRows, hdecls, same⟩ := Option.bind_eq_some_iff.mp p3
      refine ⟨table, main, inner, declRows, htable, hmain, ?_, hdecls, ?_⟩
      · simpa only [innerBei] using innerBind
      · exact Option.some.inj same.symm
  | succ n =>
      simp only [innerBei] at profile
      obtain ⟨table, htable, p1⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨main, hmain, p2⟩ := Option.bind_eq_some_iff.mp p1
      obtain ⟨inner, innerBind, p3⟩ := Option.bind_eq_some_iff.mp p2
      obtain ⟨declRows, hdecls, same⟩ := Option.bind_eq_some_iff.mp p3
      refine ⟨table, main, inner, declRows, htable, hmain, ?_, hdecls, ?_⟩
      · simpa only [innerBei] using innerBind
      · exact Option.some.inj same.symm

/-- The residual slot at a function's source entry carries exactly that
    function's table cost. The address is the start of the emitted prologue,
    one past the definition header of the source declaration. -/
theorem kostenRestAmOrt_eintritt_ist_tabelle
    (u : Ast.Unit) (d : Nat) (name : Identifier) {kern : FunktionsKern}
    {m : Measure kern.koerper.1} (found : findeKern u.2 name = some kern)
    (mass : kern.mass = some m)
    {unitRows : List (Option KostenRestOrt)} (profile : unitRestProfil u d = some unitRows)
    {table : KostenTabelle} (computed : kostenEbene u d = some table)
    {cost : Nat} (lookup : table.lookup name = some cost)
    (counts : Nat → Option Nat) :
    ∃ (adresse : Nat),
      kostenRestAmOrt u d adresse (some name) counts = some cost := by
  obtain ⟨table', main, inner, declRows, htable', hmain, innerEq, hdecls, unitRowsEq⟩ :=
    profilDaten profile
  obtain ⟨pre, post, preRows, postRows, functionRows, codeEq, declRowsEq,
    lenEq, funProfile⟩ :=
    unitBodyRestProfil_findeKern inner (1 + main + 1) u.2 found hdecls
  obtain ⟨row, atRow, valueEq⟩ :=
    funktionEintritt_zeile_ist_tabelle u d name found mass computed innerEq
      (by simpa only [mass, Nat.zero_add] using funProfile) lookup counts
  refine ⟨pre.length, ?_⟩
  have functionNonempty : 0 < functionRows.length :=
    (List.getElem?_eq_some_iff.mp atRow).1
  have declSlot : declRows[pre.length]? = some (some ⟨some name, row⟩) := by
    rw [declRowsEq]
    change ((preRows ++ List.map (Option.map (KostenRestOrt.mk (some name))) functionRows) ++
      postRows)[pre.length]? = some (some ⟨some name, row⟩)
    rw [List.getElem?_append_left (by
      simp only [List.length_append, List.length_map, lenEq]
      omega)]
    rw [List.getElem?_append_right (by rw [lenEq])]
    have idx : pre.length - preRows.length = 0 := by omega
    rw [idx]
    rw [List.getElem?_map, atRow]
    rfl
  have hslot : unitRows[pre.length]? = some (some ⟨some name, row⟩) := by
    rw [unitRowsEq]
    rw [List.getElem?_append_left (by
      rw [declRowsEq, List.length_append, List.length_append, List.length_map, lenEq]
      omega)]
    exact declSlot
  rw [kostenRestAmOrt_ausZeile profile hslot rfl counts, valueEq]

/-- The callee-entry barrier for a direct call. The caller's call row reserves
    `tail + 1 + calleeCost` where `calleeCost` is the lookup of the callee in the
    call oracle of the caller's level; that oracle is the cost table of the
    deeper level. The first row of the callee's prologue at that deeper level
    is priced by the very same lookup, so the reached entry never exceeds the
    reserved callee part. A callee without a source kernel (an async head) is
    excluded by the two explicit kernel hypotheses. -/
theorem rufCallee_entry_le
    (u : Ast.Unit) (d : Nat) (name : Identifier)
    {callerTable : KostenTabelle} (computed : kostenEbene u d = some callerTable)
    {calleeCost : Nat} (callCost : callerTable.lookup name = some calleeCost)
    {kern : FunktionsKern} {m : Measure kern.koerper.1}
    (found : findeKern u.2 name = some kern) (mass : kern.mass = some m)
    {unitRows : List (Option KostenRestOrt)} (profile : unitRestProfil u d = some unitRows)
    (counts : Nat → Option Nat) :
    ∃ (adresse : Nat) (calleeEntry : Nat),
      kostenRestAmOrt u d adresse (some name) counts = some calleeEntry ∧
      calleeEntry ≤ calleeCost := by
  obtain ⟨adresse, entry⟩ :=
    kostenRestAmOrt_eintritt_ist_tabelle u d name found mass profile computed callCost counts
  exact ⟨adresse, calleeCost, entry, le_rfl⟩

end Gabbro.Core.Beobachtung
