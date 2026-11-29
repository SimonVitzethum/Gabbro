module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Orte
public import Core.Ast.Semantik.Runtime.Mehrkontext.Start

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine Gabbro.Core.Katalog

/-- The loader and the profile use the same address for every initial frame,
    including any context with a separately declared entry. -/
theorem kostenEintrittsPc_startdaten (u : Ast.Unit) (kern : Option Nat)
    (plattform : Plattform) (regions : List Strecke) (kanaele : Endpunkt → Nat → Option Handle)
    (c : Kontext) :
    ((startdaten (programm u).eingang (programm u).eintritte kern plattform regions kanaele).lokal c).pc =
      kostenEintrittsPc u c := by
  by_cases entry : c = eintritt
  · subst c
    simpa only [kostenEintrittsPc, if_pos rfl, if_true] using
      startdaten_eintritt_pc (programm u).eingang (programm u).eintritte kern plattform regions kanaele
  · simpa only [kostenEintrittsPc, if_neg entry] using
      startdaten_rumpf_pc (programm u).eingang (programm u).eintritte kern plattform regions
        kanaele entry

/-- The loader dispatch has its full callee reservation plus its own tick and
    the continuation tick. The latter is at the very next address. -/
theorem unitRestProfil_dispatch {u : Ast.Unit} {depth main : Nat} {table : KostenTabelle}
    {rows : List (Option KostenRestOrt)}
    (computed : kostenEbene u depth = some table) (callee : table.lookup mainName = some main)
    (profile : unitRestProfil u depth = some rows) :
    let pc := (unitBody u.2).code.length
    (programm u).code[pc]? = some (.starte mainName) ∧
    (programm u).code[pc + 1]? = some .ende ∧
    rows[pc]? = some (some ⟨none, ⟨1 + main + 1, []⟩⟩) ∧
    rows[pc + 1]? = some (some ⟨none, ⟨1, []⟩⟩) := by
  dsimp only
  obtain ⟨found, selected, inner, declRows, atDepth, lookup, blank, hdecls, rfl⟩ :=
    unitRestProfil_zerlegung profile
  have eqTable : found = table := Option.some.inj (atDepth.symm.trans computed)
  subst found
  have eqMain : selected = main := Option.some.inj (lookup.symm.trans callee)
  subst selected
  have declLength := (unitBodyRestProfil_band inner blank 0 _ u.2 _ hdecls).laenge
  simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel]
  rw [List.append_assoc]
  have atStart : (unitBody u.2).code.length ≤ (unitBody u.2).code.length := Nat.le_refl _
  have atEnd : (unitBody u.2).code.length ≤ (unitBody u.2).code.length + 1 := by omega
  rw [List.getElem?_append_right atStart, List.getElem?_append_right atEnd, Nat.sub_self]
  rw [show (unitBody u.2).code.length + 1 - (unitBody u.2).code.length = 1 by omega]
  rw [← declLength]
  have next : declRows.length ≤ declRows.length + 1 := by omega
  rw [List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right next, Nat.sub_self]
  rw [show declRows.length + 1 - declRows.length = 1 by omega]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A typed unit with a main function jointly supplies an emitted instruction
    and a successful positive-depth profile at that instruction. -/
theorem unitRestProfil_zeilenform_erfuellbar :
    ∃ (u : Ast.Unit) (rows : List (Option KostenRestOrt)),
      unitRestProfil u 1 = some rows ∧
        (programm u).code[(unitBody u.2).code.length]? = some (.starte mainName) := by
  let u : Ast.Unit := ⟨[], .step
    (.function mainName mainName_direct [] none
      (fun _ mem => (List.not_mem_nil mem).elim) none (.braces .done)
      List.nodup_nil (fun h => nomatch h) none)
    .done⟩
  exact ⟨u, _, rfl, rfl⟩

end Gabbro.Core.Beobachtung
