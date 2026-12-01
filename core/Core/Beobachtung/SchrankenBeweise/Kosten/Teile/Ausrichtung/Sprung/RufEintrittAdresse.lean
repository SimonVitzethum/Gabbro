/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/Sprung/RufEintrittAdresse.lean
  Subject:   The residual row at the entry address of a reached callee. The
              header position of an installed function coincides with the source
              declaration selected by the estimator, so the entry address after
              that header carries exactly the function's table cost.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufAdresse
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufCalleeOhneMass
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.FunktionenHerkunftLauf

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The source declaration selected by the estimator sits in the profile at the
    position immediately after its definition header. The prefix before the
    header includes every preceding declaration, and the profile prefix has the
    same length. -/
theorem findeKern_profilVorlauf
    (inner : Option KostenTabelle) (pc dispatch : Nat)
    (source : UnitBody before after) {name : Identifier} {kern : FunktionsKern}
    (found : findeKern source name = some kern)
    {rows : List (Option KostenRestOrt)}
    (profile : unitBodyRestProfil inner pc dispatch source = some rows) :
    ∃ (pre post : List Befehl) (header : Befehl)
      (preRows postRows : List (Option KostenRestOrt))
      (functionRows : List (Option KostenRestZeile)),
      (unitBody source).code = (pre ++ [header]) ++ (measurePrologue kern.mass).code ++
        (bracedBlock kern.koerper.2.2).code ++ [.rueckVoid] ++ post ∧
      rows = preRows ++ functionRows.map (Option.map (KostenRestOrt.mk (some name))) ++ postRows ∧
      preRows.length = pre.length + 1 ∧
      Befehl.funktionsname header = some name.val ∧
      funktionRestProfil inner (pc + pre.length + 1) kern.mass kern.koerper.2.2 = some functionRows := by
  induction source generalizing pc rows with
  | done => cases found
  | @step before middle after first rest ih =>
      simp only [unitBodyRestProfil] at profile
      obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      clear profile
      let firstCode := (decl first).code
      have firstLength : left.length = firstCode.length :=
        declRestProfil_laenge inner pc _ first left hleft
      have appendCode : (unitBody (.step first rest)).code = firstCode ++ (unitBody rest).code := rfl
      have descend (lookup : findeKern rest name = some kern) :
          ∃ (pre post : List Befehl) (header : Befehl)
            (preRows postRows : List (Option KostenRestOrt))
            (functionRows : List (Option KostenRestZeile)),
            (unitBody (.step first rest)).code =
              (pre ++ [header]) ++ (measurePrologue kern.mass).code ++
                (bracedBlock kern.koerper.2.2).code ++ [.rueckVoid] ++ post ∧
            left ++ right =
              preRows ++ functionRows.map (Option.map (KostenRestOrt.mk (some name))) ++ postRows ∧
            preRows.length = pre.length + 1 ∧
            Befehl.funktionsname header = some name.val ∧
            funktionRestProfil inner (pc + pre.length + 1) kern.mass kern.koerper.2.2 = some functionRows := by
        obtain ⟨pre, post, header, preRows, postRows, functionRows,
          code, rowsEq, lenEq, headName, funProfile⟩ := ih (pc + left.length) lookup hright
        refine ⟨firstCode ++ pre, post, header, left ++ preRows, postRows, functionRows, ?_, ?_, ?_, headName, ?_⟩
        · rw [appendCode, code]
          simp only [List.append_assoc]
        · rw [rowsEq]
          simp only [List.append_assoc]
        · simp only [List.length_append, firstLength, lenEq]
          omega
        · simpa only [List.length_append, firstLength, Nat.add_assoc] using funProfile
      cases first with
      | function fn ordinary params result valid measure body distinct returns effects _ =>
          rw [findeKern] at found
          split at found
          · rename_i names
            have sameName : fn = name := Subtype.ext (beq_iff_eq.mp names)
            subst name
            cases found
            simp only [declRestProfil] at hleft
            obtain ⟨functionRows, functionProfile, same⟩ := Option.bind_eq_some_iff.mp hleft
            cases same
            let header := functionInstruction before fn params result measure.isSome
              (functionCode result measure body) (declaredEffects effects)
            let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
            refine ⟨[], (unitBody rest).code, header,
              [some ⟨none, continuation.zahle 1⟩], right, functionRows, ?_, rfl, rfl, ?_, ?_⟩
            · simp only [unitBody, decl, functionCode, Fragment.anhaengen, Fragment.einzel,
                Fragment.mitScope_code, header, List.nil_append, List.append_assoc]
            · simp only [header, Befehl.funktionsname, functionInstruction, Fragment.functionHeader]
            · simpa only [List.length_nil, Nat.zero_add] using functionProfile
          · exact descend found
      | _ => exact descend found

/-- The row at the entry address of a function installed in a reached frame is
    priced at exactly that function's entry in the cost table of the deeper
    level. -/
theorem kostenRestAmOrt_calleeAdresse_ist_tabelle
    (u : Ast.Unit) (r : Rahmen)
    (nodup : (programm u).funktionsnamen.Nodup) (herkunft : FunktionenHerkunft u r)
    {d : Nat} (positive : 0 < d) (name : Identifier)
    {callee : Funktion} (foundF : Funktion.finde r.funktionen name = some callee)
    {kern : FunktionsKern} (foundK : findeKern u.2 name = some kern)
    {unitRows : List (Option KostenRestOrt)} (profile : unitRestProfil u d = some unitRows)
    {table : KostenTabelle} (computed : kostenEbene u d = some table)
    {cost : Nat} (lookup : table.lookup name = some cost)
    (counts : Nat → Option Nat) :
    kostenRestAmOrt u d callee.adresse (some name) counts = some cost := by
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
    funktionEintritt_zeile_ist_tabelle_ohneMass u positive name foundK computed innerEq
      (by simpa only [Nat.zero_add] using funProfile) lookup counts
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
  rw [adresseEq]
  rw [kostenRestAmOrt_ausZeile profile unitSlot rfl counts, valueEq]

end Gabbro.Core.Beobachtung
