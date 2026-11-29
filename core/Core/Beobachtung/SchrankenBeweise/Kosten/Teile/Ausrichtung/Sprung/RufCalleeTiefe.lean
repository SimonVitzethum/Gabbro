/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/Sprung/RufCalleeTiefe.lean
  Subject:   The callee-entry barrier at the frame actually reached by a call.
              At a positive level the first prologue row carries the table
              entry of the callee; at level zero it carries the charged
              prologue row of a measured kernel.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufEintrittAdresse
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufZielBasis

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The entry row of the reached callee is priced by the reservation of the
    call site. At a positive level the whole entry table is charged; at level
    zero the prologue row of a measured kernel is charged. -/
theorem rufCallee_entry_le_amZiel
    (u : Ast.Unit) (r : Rahmen)
    (nodup : (programm u).funktionsnamen.Nodup) (herkunft : FunktionenHerkunft u r)
    {d : Nat} (name : Identifier) {callee : Funktion}
    (foundF : Funktion.finde r.funktionen name = some callee)
    {out : Rahmen} (outF : out.funktion = some name) (outPc : out.pc = callee.adresse)
    {unitRows : List (Option KostenRestOrt)} (profile : unitRestProfil u d = some unitRows)
    {table : KostenTabelle} (computed : kostenEbene u d = some table)
    {calleeCost : Nat} (callCost : table.lookup name = some calleeCost)
    {kern : FunktionsKern} (foundK : findeKern u.2 name = some kern)
    (measured : d = 0 → ∃ m, kern.mass = some m)
    (counts : Nat → Option Nat) :
    ∃ calleeEntry, kostenRestAmOrt u d out.pc out.funktion counts = some calleeEntry ∧
      calleeEntry ≤ calleeCost := by
  cases d with
  | zero =>
      obtain ⟨m, hm⟩ := measured rfl
      obtain ⟨table', main, inner, declRows, htable', hmain, innerEq, hdecls, unitRowsEq⟩ :=
        profilDaten_ohneMass profile
      obtain ⟨pre, post, header, preRows, postRows, functionRows,
        codeU, rowsU, prefixLen, headName, funProfile⟩ :=
        findeKern_profilVorlauf inner 0 (1 + main + 1) u.2 foundK hdecls
      have calleeMem : callee ∈ r.funktionen := by
        have h := foundF
        unfold Funktion.finde at h
        exact List.mem_of_find?_eq_some h
      have calleeName : callee.name = name := by
        have h := foundF
        unfold Funktion.finde at h
        exact Subtype.ext (beq_iff_eq.mp (List.find?_some
          (p := fun f : Funktion => f.name.val == name.val) h))
      let tail := (measurePrologue kern.mass).code ++ (bracedBlock kern.koerper.2.2).code ++
        [.rueckVoid] ++ post ++ [.starte mainName] ++ [.ende]
      have layout : (programm u).code = (pre ++ [header]) ++ tail := by
        dsimp only [tail]
        simp only [programm, Fragment.mitScope, Fragment.mitGrenzen, Fragment.anhaengen,
          Fragment.einzel, List.append_assoc]
        rw [codeU]
        simp only [List.append_assoc]
      have adresseEq : callee.adresse = pre.length + 1 :=
        funktion_adresse_istKopfPosition u r nodup herkunft calleeMem
          (layout := layout) (headName := by simpa only [calleeName] using headName)
      obtain ⟨row, atRow, valueEq⟩ :=
        funktionEintritt_zeile_ist_tabelle u 0 name foundK hm computed innerEq
          (by simpa only [hm, Nat.zero_add] using funProfile) callCost counts
      have funPos : 0 < functionRows.length := (List.getElem?_eq_some_iff.mp atRow).1
      have functionStart : declRows[pre.length + 1]? = some (some ⟨some name, row⟩) := by
        rw [rowsU]
        rw [List.getElem?_append_left (by
          simp only [List.length_append, List.length_map, prefixLen]
          omega)]
        rw [List.getElem?_append_right (by rw [prefixLen])]
        rw [show pre.length + 1 - preRows.length = 0 by omega]
        rw [List.getElem?_map, atRow]
        simp only [Option.map_some]
      have unitSlot : unitRows[pre.length + 1]? = some (some ⟨some name, row⟩) := by
        rw [unitRowsEq]
        rw [List.getElem?_append_left (by
          rw [rowsU, List.length_append, List.length_append, List.length_map, prefixLen]
          omega)]
        exact functionStart
      have atAdresse : kostenRestAmOrt u 0 callee.adresse (some name) counts = some calleeCost := by
        rw [adresseEq]
        rw [kostenRestAmOrt_ausZeile profile unitSlot rfl counts, valueEq]
      refine ⟨calleeCost, ?_, le_rfl⟩
      rwa [outF, outPc]
  | succ n =>
      have positive : 0 < Nat.succ n := Nat.zero_lt_succ n
      have atAdresse := kostenRestAmOrt_calleeAdresse_ist_tabelle
        u r nodup herkunft positive name foundF foundK profile computed callCost counts
      refine ⟨calleeCost, ?_, le_rfl⟩
      rwa [outF, outPc]

end Gabbro.Core.Beobachtung
