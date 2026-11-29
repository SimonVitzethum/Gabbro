/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/Sprung/RufAdresse.lean
  Subject:   The address a direct call enters equals the profile entry address
             of its callee. An installed function records the position of its
             definition header; uniqueness of emitted header names ties that
             position to the source declaration selected by the estimator.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufCallee
public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenEinrichtung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.FunktionenHerkunft

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A name emitted by two definition headers fixes one header position. -/
private theorem funktionsname_nodup_position (code : List Befehl)
    (nodup : (code.filterMap Befehl.funktionsname).Nodup)
    {i j : Nat} {b1 b2 : Befehl} {name : List Char}
    (hi : code[i]? = some b1) (h1 : Befehl.funktionsname b1 = some name)
    (hj : code[j]? = some b2) (h2 : Befehl.funktionsname b2 = some name) : i = j := by
  induction code generalizing i j b1 b2 with
  | nil => simp at hi
  | cons x xs ih =>
      have tailNodup : (xs.filterMap Befehl.funktionsname).Nodup := by
        cases hx : Befehl.funktionsname x with
        | none => simpa only [List.filterMap, hx] using nodup
        | some v =>
            have hnd : (v :: xs.filterMap Befehl.funktionsname).Nodup := by
              simpa only [List.filterMap, hx] using nodup
            exact hnd.of_cons
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst b1
          cases j with
          | zero => rfl
          | succ j =>
              simp only [List.getElem?_cons_succ] at hj
              exfalso
              have mem : name ∈ xs.filterMap Befehl.funktionsname := by
                rw [List.mem_filterMap]
                exact ⟨b2, List.mem_iff_getElem?.mpr ⟨j, hj⟩, h2⟩
              cases hxv : Befehl.funktionsname x with
              | none =>
                  have impossible : none = some name := by simpa only [hxv] using h1
                  cases impossible
              | some v =>
                  have vEq : v = name := Option.some.inj (by simpa only [hxv] using h1)
                  have hnd2 : (v :: xs.filterMap Befehl.funktionsname).Nodup := by
                    simpa only [List.filterMap, hxv] using nodup
                  have hmemv : v ∈ xs.filterMap Befehl.funktionsname := by
                    simpa only [vEq] using mem
                  exact hnd2.notMem hmemv
      | succ i =>
          cases j with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
              subst b2
              exfalso
              have mem : name ∈ xs.filterMap Befehl.funktionsname := by
                rw [List.mem_filterMap]
                exact ⟨b1, List.mem_iff_getElem?.mpr ⟨i, hi⟩, h1⟩
              cases hxv : Befehl.funktionsname x with
              | none =>
                  have impossible : none = some name := by simpa only [hxv] using h2
                  cases impossible
              | some v =>
                  have vEq : v = name := Option.some.inj (by simpa only [hxv] using h2)
                  have hnd2 : (v :: xs.filterMap Befehl.funktionsname).Nodup := by
                    simpa only [List.filterMap, hxv] using nodup
                  have hmemv : v ∈ xs.filterMap Befehl.funktionsname := by
                    simpa only [vEq] using mem
                  exact hnd2.notMem hmemv
          | succ j =>
              simp only [List.getElem?_cons_succ] at hi hj
              exact congrArg Nat.succ (ih tailNodup hi h1 hj h2)

/-- A header emitted for the kernel found by the estimator carries that
    kernel's name and is followed immediately by its measure prologue. -/
private theorem findeKern_prologMitKopf_body {before after : Scope}
    {source : UnitBody before after} {name : Identifier} {kern : FunktionsKern}
    (found : findeKern source name = some kern) :
    ∃ (pre post : List Befehl) (header : Befehl),
      (unitBody source).code = (pre ++ [header]) ++ (measurePrologue kern.mass).code ++ post ∧
      Befehl.funktionsname header = some name.val := by
  induction source with
  | done => cases found
  | @step before middle after first rest ih =>
      have next (lookup : findeKern rest name = some kern) :
          ∃ (pre post : List Befehl) (header : Befehl),
            (unitBody (.step first rest)).code =
              (pre ++ [header]) ++ (measurePrologue kern.mass).code ++ post ∧
            Befehl.funktionsname header = some name.val := by
        obtain ⟨pre, post, header, layout, head⟩ := ih lookup
        refine ⟨(decl first).code ++ pre, post, header, ?_, head⟩
        simp only [unitBody, Fragment.anhaengen, layout, List.append_assoc]
      cases first with
      | function fn ordinary params result valid measure body distinct returns effects =>
          rw [findeKern] at found
          split at found
          · cases found
            rename_i names
            have fnEq : fn = name := Subtype.ext (beq_iff_eq.mp names)
            subst fn
            let code := functionCode result measure body
            refine ⟨[], (bracedBlock body).code ++ [.rueckVoid] ++ (unitBody rest).code,
              functionInstruction before name params result measure.isSome code
                (declaredEffects effects), ?_, ?_⟩
            · simp only [Fragment.mitScope, Fragment.mitGrenzen, unitBody, decl, code,
                functionCode, Fragment.anhaengen, Fragment.einzel, List.nil_append,
                List.append_assoc]
            · simp only [Befehl.funktionsname, functionInstruction,
                Fragment.functionHeader]
          · exact next found
      | _ => exact next found

theorem findeKern_prologMitKopf {u : Ast.Unit} {name : Identifier}
    {kern : FunktionsKern} {m : Measure kern.koerper.1}
    (found : findeKern u.2 name = some kern) (declared : kern.mass = some m) :
    ∃ (pre post : List Befehl) (header : Befehl),
      (programm u).code = (pre ++ [header]) ++ (measurePrologue (some m)).code ++ post ∧
      Befehl.funktionsname header = some name.val := by
  obtain ⟨pre, post, header, layout, head⟩ := findeKern_prologMitKopf_body found
  refine ⟨pre, post ++ [.starte mainName, .ende], header, ?_, head⟩
  simp only [Fragment.mitScope, Fragment.mitGrenzen, programm, Fragment.anhaengen,
    Fragment.einzel, layout, declared, List.append_assoc, List.singleton_append]

/-- The entry address of an installed function is one past its definition
    header. Header-name uniqueness makes that position the one selected by the
    source lookup, independently of how the function was installed. -/
theorem funktion_adresse_istKopfPosition (u : Ast.Unit) (r : Rahmen)
    (nodup : (programm u).funktionsnamen.Nodup) (herkunft : FunktionenHerkunft u r)
    {f : Funktion} (mem : f ∈ r.funktionen)
    {pre post : List Befehl} {header : Befehl} {tail : List Befehl}
    (layout : (programm u).code = (pre ++ [header]) ++ tail)
    (headName : Befehl.funktionsname header = some f.name.val) :
    f.adresse = pre.length + 1 := by
  obtain ⟨d, skip, atD, adresse⟩ := herkunft f mem
  have atPre : (programm u).code[pre.length]? = some header := by
    rw [layout]
    rw [List.getElem?_append_left (by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega)]
    rw [List.getElem?_append_right (by omega)]
    rw [Nat.sub_self]
    simp only [List.getElem?_cons_zero]
  have eqPos : d = pre.length :=
    funktionsname_nodup_position (programm u).code
      (by simpa only [Fragment.funktionsnamen] using nodup)
      (b1 := Befehl.definiere f.name f.parameter f.result f.konstanten skip
        f.misstAbstieg f.ruft f.effects) (b2 := header) (name := f.name.val)
      atD (by simp only [Befehl.funktionsname]) atPre headName
  rw [adresse, eqPos]

end Gabbro.Core.Beobachtung
