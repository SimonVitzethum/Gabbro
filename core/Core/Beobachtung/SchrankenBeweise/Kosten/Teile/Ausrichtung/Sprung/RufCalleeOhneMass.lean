/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/Sprung/RufCalleeOhneMass.lean
  Subject:   The callee-entry barrier without a source measure premise. A
             synchronous function may be unmeasured; the first row of its
             prologue is still priced by its own table entry. The equality with
             the prologue length holds by `fragmentKosten_laenge` for every
             optional measure.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufCallee
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.ErsteZeile

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem kostenEbene_succ_ohneMass (u : Ast.Unit) (n : Nat)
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

private theorem tabelle_oracleGut_ohneMass (table : KostenTabelle) :
    oracleGut (fun callee site => (table.lookup callee).map (site + ·)) := by
  intro name site v lookup
  cases hit : table.lookup name with
  | none => simp only [hit, Option.map_none, reduceCtorEq] at lookup
  | some n =>
      simp only [hit, Option.map_some, Option.some.injEq] at lookup
      subst v
      omega

private theorem profilDaten_ohneMass {u : Ast.Unit} {d : Nat} {unitRows : List (Option KostenRestOrt)}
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

/-- At the entry of a synchronous function the first profile row is priced by
    the function's own table entry, whether or not it declares a measure. -/
theorem funktionEintritt_zeile_ist_tabelle_ohneMass
    (u : Ast.Unit) {d : Nat} (positive : 0 < d) (name : Identifier) {kern : FunktionsKern}
    (found : findeKern u.2 name = some kern)
    {table : KostenTabelle} (computed : kostenEbene u d = some table)
    {inner : Option KostenTabelle} (innerEq : innerBei u d = some inner)
    {pc : Nat} {rows : List (Option KostenRestZeile)}
    (profile : funktionRestProfil inner pc kern.mass kern.koerper.2.2 = some rows)
    {cost : Nat} (lookup : table.lookup name = some cost)
    (counts : Nat → Option Nat) :
    ∃ row, rows[0]? = some (some row) ∧ row.wert counts = cost := by
  cases d with
  | zero => omega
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
        (computed.symm.trans (kostenEbene_succ_ohneMass u n innerDefined)).symm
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
          let prolog := (measurePrologue kern.mass).code.length
          have prologEq : kern.prologKosten = prolog := by
            simp only [FunktionsKern.prologKosten, prolog, fragmentKosten_laenge]
          simp only [funktionRestProfil, innerDefined, Option.bind_eq_bind] at profile
          obtain ⟨profileCost, profileEstimate, profile2⟩ := Option.bind_eq_some_iff.mp profile
          obtain ⟨bodyRows, hrows, rowsEq⟩ := Option.bind_eq_some_iff.mp profile2
          cases rowsEq
          have costBody : profileCost = bodyCost :=
            Option.some.inj (profileEstimate.symm.trans (by simpa only [oracle] using hbody))
          subst profileCost
          have valueEq : cost = prolog + (bodyCost + 1) := by
            rw [costEq, prologEq]
            simp only [befehlKosten, Wirkungsklasse.kostenZeile_kosten]
            omega
          by_cases zeroProlog : prolog = 0
          · have prologLenZero : (measurePrologue kern.mass).code.length = 0 := by
              simpa only [prolog] using zeroProlog
            rw [prologLenZero, Nat.add_zero] at hrows
            have firstBody := bracedRestProfil_ersteZeile oracle (tabelle_oracleGut_ohneMass innerTable)
              pc returnRow kern.koerper.2.2 hrows hbody
            refine ⟨returnRow.zahle bodyCost, ?_, ?_⟩
            · simp only [KostenRestZeile.vor, prologLenZero, List.range_zero, List.map_nil,
                List.nil_append]
              rw [List.getElem?_map]
              rw [List.getElem?_append_left (by
                have bl := (List.getElem?_eq_some_iff.mp firstBody).1
                omega)]
              rw [firstBody]
              rfl
            · simp only [returnRow, KostenRestZeile.zahle, KostenRestZeile.wert,
                List.map_nil, List.sum_nil, Nat.add_zero]
              omega
          · have positive : 0 < prolog := Nat.pos_of_ne_zero zeroProlog
            refine ⟨(returnRow.zahle bodyCost).zahle prolog, ?_, ?_⟩
            · rw [List.getElem?_map]
              rw [List.getElem?_append_left (by
                simp only [List.length_append, List.length_map, KostenRestZeile.vor_laenge]
                omega)]
              rw [List.getElem?_append_left (by
                simpa only [KostenRestZeile.vor_laenge] using positive)]
              rw [KostenRestZeile.vor_an _ _ 0 positive, Option.map_some]
              simp only [prolog, returnRow, KostenRestZeile.zahle, Nat.sub_zero]
            · simp only [returnRow, KostenRestZeile.zahle, KostenRestZeile.wert,
                List.map_nil, List.sum_nil, Nat.add_zero]
              exact valueEq.symm

/-- The residual slot at a function's source entry carries its table cost. No
    source measure premise is needed. -/
theorem kostenRestAmOrt_eintritt_ist_tabelle_ohneMass
    (u : Ast.Unit) {d : Nat} (positive : 0 < d) (name : Identifier) {kern : FunktionsKern}
    (found : findeKern u.2 name = some kern)
    {unitRows : List (Option KostenRestOrt)} (profile : unitRestProfil u d = some unitRows)
    {table : KostenTabelle} (computed : kostenEbene u d = some table)
    {cost : Nat} (lookup : table.lookup name = some cost)
    (counts : Nat → Option Nat) :
    ∃ (adresse : Nat), kostenRestAmOrt u d adresse (some name) counts = some cost := by
  obtain ⟨table', main, inner, declRows, htable', hmain, innerEq, hdecls, unitRowsEq⟩ :=
    profilDaten_ohneMass profile
  obtain ⟨pre, post, preRows, postRows, functionRows, codeEq, declRowsEq,
    lenEq, funProfile⟩ :=
    unitBodyRestProfil_findeKern inner (1 + main + 1) u.2 found hdecls
  obtain ⟨row, atRow, valueEq⟩ :=
    funktionEintritt_zeile_ist_tabelle_ohneMass u positive name found computed innerEq
      (by simpa only [Nat.zero_add] using funProfile) lookup counts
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

/-- The callee-entry barrier without a measure premise. -/
theorem rufCallee_entry_le_ohneMass
    (u : Ast.Unit) {d : Nat} (positive : 0 < d) (name : Identifier)
    {callerTable : KostenTabelle} (computed : kostenEbene u d = some callerTable)
    {calleeCost : Nat} (callCost : callerTable.lookup name = some calleeCost)
    {kern : FunktionsKern} (found : findeKern u.2 name = some kern)
    {unitRows : List (Option KostenRestOrt)} (profile : unitRestProfil u d = some unitRows)
    (counts : Nat → Option Nat) :
    ∃ (adresse : Nat) (calleeEntry : Nat),
      kostenRestAmOrt u d adresse (some name) counts = some calleeEntry ∧
      calleeEntry ≤ calleeCost := by
  obtain ⟨adresse, entry⟩ :=
    kostenRestAmOrt_eintritt_ist_tabelle_ohneMass u positive name found profile computed callCost counts
  exact ⟨adresse, calleeCost, entry, le_rfl⟩

end Gabbro.Core.Beobachtung
