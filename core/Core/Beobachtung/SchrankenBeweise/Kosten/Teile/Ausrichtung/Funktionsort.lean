module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Orte

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Source function lookup selects the same declaration in code and in the
    residual profile. The prefix includes the declaration instruction. -/
theorem unitBodyRestProfil_findeKern (inner : Option KostenTabelle) (dispatch : Nat)
    (source : UnitBody before after) {name : Identifier} {kern : FunktionsKern}
    (found : findeKern source name = some kern) {pc : Nat} {rows : List (Option KostenRestOrt)}
    (profile : unitBodyRestProfil inner pc dispatch source = some rows) :
    ∃ (pre post : List Befehl) (preRows postRows : List (Option KostenRestOrt))
      (functionRows : List (Option KostenRestZeile)),
      (unitBody source).code = pre ++ (measurePrologue kern.mass).code ++
        (bracedBlock kern.koerper.2.2).code ++ [.rueckVoid] ++ post ∧
      rows = preRows ++ functionRows.map (Option.map (KostenRestOrt.mk (some name))) ++ postRows ∧
      preRows.length = pre.length ∧
      funktionRestProfil inner (pc + pre.length) kern.mass kern.koerper.2.2 = some functionRows := by
  induction source generalizing pc rows with
  | done => cases found
  | @step before middle after first rest ih =>
    simp only [unitBodyRestProfil] at profile
    obtain ⟨left, leftProfile, restProfile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨right, rightProfile, combined⟩ := Option.bind_eq_some_iff.mp restProfile
    cases combined
    clear profile restProfile
    let firstCode := (decl first).code
    have firstLength : left.length = firstCode.length :=
      declRestProfil_laenge inner pc _ first left leftProfile
    have appendCode : (unitBody (.step first rest)).code = firstCode ++ (unitBody rest).code := rfl
    have descend (lookup : findeKern rest name = some kern) :
        ∃ (pre post : List Befehl) (preRows postRows : List (Option KostenRestOrt))
          (functionRows : List (Option KostenRestZeile)),
          (unitBody (.step first rest)).code = pre ++ (measurePrologue kern.mass).code ++
            (bracedBlock kern.koerper.2.2).code ++ [.rueckVoid] ++ post ∧
          left ++ right = preRows ++ functionRows.map (Option.map (KostenRestOrt.mk (some name))) ++
            postRows ∧ preRows.length = pre.length ∧
          funktionRestProfil inner (pc + pre.length) kern.mass kern.koerper.2.2 = some functionRows := by
      obtain ⟨pre, post, preRows, postRows, functionRows, code, rows, length, functionProfile⟩ :=
        ih lookup rightProfile
      refine ⟨firstCode ++ pre, post, left ++ preRows, postRows, functionRows, ?_, ?_, ?_, ?_⟩
      · simp only [appendCode, code, List.append_assoc]
      · simp only [rows, List.append_assoc]
      · simp only [List.length_append, firstLength, length]
      · simpa only [List.length_append, firstLength, Nat.add_assoc] using functionProfile
    cases first
    case function =>
      rename_i fn ordinary params result valid measure body distinct returns effects vertrag
      rw [findeKern] at found
      split at found
      · rename_i names
        have sameName : fn = name := Subtype.ext (beq_iff_eq.mp names)
        subst name
        cases found
        simp only [declRestProfil] at leftProfile
        obtain ⟨functionRows, functionProfile, same⟩ := Option.bind_eq_some_iff.mp leftProfile
        cases same
        let header := functionInstruction before fn params result measure.isSome
          (functionCode result measure body) (declaredEffects effects)
        let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
        refine ⟨[header], (unitBody rest).code, [some ⟨none, continuation.zahle 1⟩],
          right, functionRows, ?_, rfl, rfl, functionProfile⟩
        simp only [unitBody, decl, functionCode, Fragment.anhaengen, Fragment.einzel,
          Fragment.mitScope_code, header, List.append_assoc]
      · exact descend found
    all_goals exact descend found

end Gabbro.Core.Beobachtung
