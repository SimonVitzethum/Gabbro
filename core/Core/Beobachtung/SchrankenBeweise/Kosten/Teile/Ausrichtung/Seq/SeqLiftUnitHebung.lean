module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restprofil
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqBandNamed
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqLiftUnitHilfe
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.ProfilDefiniert

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Static lifting of a braced function body to a named sequential band. This
    is the premise supplied by the statement-level lifting theorem; it is kept
    as a hypothesis here so the declaration and unit lifts stay independent of
    that proof. The oracle must charge at least the call site and the body cost
    must be the estimator's, exactly as for `bracedRestProfil_seqNamed`; with an
    arbitrary oracle the claim is false. -/
def SeqBracedHebung : Prop :=
  ∀ {result : Option (Ty .value)} {before : Scope}
    (oracle : Identifier → Nat → Option Nat) (gut : oracleGut oracle)
    (owner : Option Identifier) (tree : BracedBlock result before)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeBracedBlock oracle tree = some cost) {rows : KostenRestProfil},
    bracedRestProfil oracle pc tail tree = some rows →
      SeqBandNamed (bracedBlock tree).code (rows.map (fun row => some ⟨owner, row⟩))

/-- A depth table charges the call site on top of the callee's own cost, so the
    oracle built from it is good in the sense the statement lift needs. -/
theorem tabelleOracleGut (table : KostenTabelle) :
    oracleGut (fun callee site => (table.lookup callee).map (site + ·)) := by
  intro name site value found
  cases lookup : table.lookup name with
  | none => simp only [lookup, Option.map_none, reduceCtorEq] at found
  | some cost =>
      simp only [lookup, Option.map_some, Option.some.injEq] at found
      subst value
      omega

/-- A measured function's prologue, body and generated return form one named
    sequential band. The prologue ends with a non-sequential measure check and
    the generated return is non-sequential, so neither boundary needs a row
    hand-off; the body boundary releases the single continuation tick. -/
theorem funktionRestProfil_seqNamed (hbraced : SeqBracedHebung) (inner : Option KostenTabelle)
    (pc : Nat) (measure : Option (Measure scope)) (body : BracedBlock result scope)
    (name : Identifier) {rows : List (Option KostenRestZeile)}
    (profile : funktionRestProfil inner pc measure body = some rows) :
    SeqBandNamed
      ((measurePrologue measure).code ++ (bracedBlock body).code ++ [Befehl.rueckVoid])
      (rows.map (fun row => Option.map (KostenRestOrt.mk (some name)) row)) := by
  unfold funktionRestProfil at profile
  cases inner with
  | none =>
      cases profile
      let tail0 : KostenRestZeile := ⟨0, []⟩
      let prologCode := (measurePrologue measure).code
      let bodyCode := (bracedBlock body).code
      rw [List.map_append, mapSome_seq]
      simp only [List.map_replicate, Option.map_none]
      have prolog : SeqBandNamed prologCode
          ((tail0.vor prologCode.length).map (fun r => some ⟨some name, r⟩)) :=
        seqBandNamed_vor tail0 prologCode (some name) rfl
      have rest : SeqBandNamed (bodyCode ++ [Befehl.rueckVoid])
          (List.replicate (bodyCode.length + 1) none) := by
        apply SeqBandNamed.keinNamed
        · simp only [List.length_replicate, List.length_append, List.length_singleton]
        · intro i inside
          simp only [List.length_replicate] at inside
          simp only [List.getElem?_replicate, if_pos (by omega)]
      simpa only [prologCode, bodyCode, tail0, List.append_assoc] using
        (SeqBandNamed.append prolog rest
          (seqBandNamedSeam_nichtSeq (c2 := bodyCode ++ [Befehl.rueckVoid])
            (measurePrologue_letzte_nichtSeq measure)))
  | some table =>
      dsimp only at profile
      obtain ⟨bodyCost, hcost, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let oracle := fun callee cost => (table.lookup callee).map (cost + ·)
      let returnRow : KostenRestZeile := ⟨1, []⟩
      let prologCode := (measurePrologue measure).code
      let bodyCode := (bracedBlock body).code
      have prolog : SeqBandNamed prologCode
          (((returnRow.zahle bodyCost).vor prologCode.length).map
            (fun r => some ⟨some name, r⟩)) :=
        seqBandNamed_vor (returnRow.zahle bodyCost) prologCode (some name) rfl
      have bodyS : SeqBandNamed bodyCode (bodyRows.map (fun row => some ⟨some name, row⟩)) := by
        exact hbraced oracle (tabelleOracleGut table) (some name) body
          (pc + prologCode.length) returnRow bodyCost hcost bodyProfile
      have ret : SeqBandNamed [Befehl.rueckVoid] [some ⟨some name, returnRow⟩] :=
        seqBandNamed_einzel Befehl.rueckVoid returnRow (some name)
      have bodyRowsLast : bodyRows[bodyRows.length - 1]? = some (returnRow.zahle 1) := by
        simpa only [returnRow] using bracedRestProfil_letzteZeile oracle
          (pc + prologCode.length) returnRow body bodyProfile
      have seamBodyRet : ∀ b counts, bodyCode[bodyCode.length - 1]? = some b →
          sequentialArt b → ∀ p : KostenRestOrt,
          (bodyRows.map (fun row => some (KostenRestOrt.mk (some name) row)))[
            (bodyRows.map (fun row => some (KostenRestOrt.mk (some name) row))).length - 1]? =
              some (some p) →
          ∃ p', [some ⟨some name, returnRow⟩][0]? = some (some p') ∧
            SeqSprung p p' counts := by
        intro b counts last seq p atLast
        have mapLen : (bodyRows.map (fun row => some (KostenRestOrt.mk (some name) row))).length - 1 =
            bodyRows.length - 1 := by simp only [List.length_map]
        rw [mapLen, List.getElem?_map, bodyRowsLast] at atLast
        simp only [Option.map_some, Option.some.injEq] at atLast
        cases atLast
        refine ⟨⟨some name, returnRow⟩, rfl, ?_⟩
        exact seqSprung_eins (some name) returnRow counts
      have bodyRet := SeqBandNamed.append bodyS ret seamBodyRet
      have joined := SeqBandNamed.append prolog bodyRet
        (seqBandNamedSeam_nichtSeq (c2 := bodyCode ++ [Befehl.rueckVoid])
          (measurePrologue_letzte_nichtSeq measure))
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [mapSome_seq, mapSome_seq]
      simp only [Option.map_some]
      simpa only [prologCode, bodyCode, returnRow, List.append_assoc] using joined

/-- A declaration profile is a named sequential band: a function contributes
    its own named band behind the non-sequential header; every other
    declaration is a straight-line loader band. -/
theorem declRestProfil_seqNamed (hbraced : SeqBracedHebung) (inner : Option KostenTabelle)
    (pc : Nat) (continuation : KostenRestZeile) (tree : Decl before after)
    {rows : List (Option KostenRestOrt)}
    (profile : declRestProfil inner pc continuation tree = some rows) :
    SeqBandNamed (decl tree).code rows := by
  cases htree : tree
  case function fn ordinary params result valid decreases body distinct returns effects vertrag =>
      simp only [htree, declRestProfil] at profile
      obtain ⟨functionRows, hfun, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let header := functionInstruction before fn params result decreases.isSome
        (functionCode result decreases body) (declaredEffects effects)
      let bodyCode := (measurePrologue decreases).code ++ (bracedBlock body).code ++ [Befehl.rueckVoid]
      have headerBand : SeqBandNamed [header] [some ⟨none, continuation.zahle 1⟩] :=
        seqBandNamed_einzel header (continuation.zahle 1) none
      have bodyBand : SeqBandNamed bodyCode
          (functionRows.map (fun row => Option.map (KostenRestOrt.mk (some fn)) row)) := by
        exact funktionRestProfil_seqNamed hbraced inner (pc + 1) decreases body fn hfun
      have headerLast : ∀ b, [header][[header].length - 1]? = some b → ¬ sequentialArt b := by
        intro b atLast
        simp only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at atLast
        subst b
        simp only [header, functionInstruction, Fragment.functionHeader, sequentialArt,
          kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]
      have joined := SeqBandNamed.append headerBand bodyBand
        (seqBandNamedSeam_nichtSeq (c2 := bodyCode) headerLast)
      have codeEq : (decl (Decl.function fn ordinary params result valid decreases body
          distinct returns effects vertrag)).code = [header] ++ bodyCode := by
        simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
          functionCode, header, bodyCode, List.append_assoc]
      rw [codeEq]
      simpa only [bodyCode, List.map_append, mapSome_seq, List.append_assoc,
        List.cons_append, List.nil_append] using joined
  all_goals
    simp only [htree, declRestProfil] at profile
    cases profile
    simpa only [htree] using (seqBandNamed_vor continuation (decl tree).code none rfl)

/-- A whole unit body is a named sequential band when every braced function
    body is. The seams between declarations are discharged by the loader's
    own decreasing continuation rows. -/
theorem unitBodyRestProfil_seqNamed (hbraced : SeqBracedHebung) (inner : Option KostenTabelle)
    (pc : Nat) (dispatch : Nat) (tree : UnitBody before after)
    {rows : List (Option KostenRestOrt)}
    (profile : unitBodyRestProfil inner pc dispatch tree = some rows) :
    SeqBandNamed (unitBody tree).code rows := by
  induction tree generalizing pc rows with
  | done =>
      cases profile
      exact SeqBandNamed.nil
  | @step before middle after first rest ih =>
      simp only [unitBodyRestProfil] at profile
      obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
      have leftS : SeqBandNamed (decl first).code left :=
        declRestProfil_seqNamed hbraced inner pc continuation first hleft
      have rightS : SeqBandNamed (unitBody rest).code right :=
        ih (pc := pc + left.length) (rows := right) hright
      cases hrest : rest with
      | done =>
          simp only [unitBodyRestProfil, hrest] at hright
          cases hright
          simpa only [unitBody, hrest, Fragment.anhaengen, Fragment.leer, List.append_nil] using leftS
      | step d' rest' =>
          subst rest
          let cont' : KostenRestZeile := ⟨summeDeklarationen rest' + dispatch, []⟩
          have rightFirst : ∃ n : Nat, 1 ≤ n ∧ n ≤ schaetzeDekl d' ∧
              right[0]? = some (some ⟨none, cont'.zahle n⟩) := by
            simp only [unitBodyRestProfil] at hright
            obtain ⟨rl, hrl, hright'⟩ := Option.bind_eq_some_iff.mp hright
            obtain ⟨rr, hrr, sameR⟩ := Option.bind_eq_some_iff.mp hright'
            cases sameR
            obtain ⟨n, hn1, hn2, at0⟩ :=
              declRestProfil_ersteZeile inner (pc + left.length) cont' d' hrl
            have lenPos : 0 < rl.length := (List.getElem?_eq_some_iff.mp at0).1
            refine ⟨n, hn1, hn2, ?_⟩
            rwa [List.getElem?_append_left lenPos]
          have seam : ∀ b counts, (decl first).code[(decl first).code.length - 1]? = some b →
              sequentialArt b → ∀ p : KostenRestOrt, left[left.length - 1]? = some (some p) →
              ∃ p', right[0]? = some (some p') ∧ SeqSprung p p' counts := by
            intro b counts last seq p atLeft
            obtain ⟨n, hn1, hn2, at0⟩ := rightFirst
            refine ⟨⟨none, cont'.zahle n⟩, at0, ?_⟩
            cases hd : first with
            | function fn ordinary params result valid measure body distinct returns effects vertrag =>
                have nonseq := declFunction_letzte_nichtSeq first
                  ⟨fn, ordinary, params, result, valid, measure, body, distinct, returns, effects, vertrag, hd⟩
                exact (nonseq b (by simpa only [hd] using last) seq).elim
            | _ =>
              have hleftNon : left = (continuation.vor (decl first).code.length).map
                  (fun row => some ⟨none, row⟩) := by
                simp only [hd, declRestProfil] at hleft
                cases hleft
                simpa only [hd, continuation]
              have hpos : 0 < (decl first).code.length := declCode_pos_seq first
              have leftLast : left[left.length - 1]? = some (some ⟨none, continuation.zahle 1⟩) := by
                rw [hleftNon, List.length_map, KostenRestZeile.vor_laenge]
                rw [List.getElem?_map]
                rw [KostenRestZeile.vor_an continuation (decl first).code.length
                    ((decl first).code.length - 1) (by omega)]
                have hlast : (decl first).code.length - ((decl first).code.length - 1) = 1 := by omega
                rw [hlast]
                simp only [Option.map_some]
              rw [leftLast] at atLeft
              simp only [Option.some.injEq] at atLeft
              cases atLeft
              refine ⟨rfl, ?_⟩
              simp only [SeqSprung, KostenRestOrt.name, Option.map_none, KostenRestOrt.zeile,
                cont', continuation, KostenRestZeile.zahle, KostenRestZeile.wert, List.sum_nil]
              simp only [summeDeklarationen]
              omega
          have appended := SeqBandNamed.append leftS rightS seam
          simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using appended

/-- The generated program is a named sequential band at every depth for which
    its cost table exists. -/
theorem unitRestProfil_seqNamed (hbraced : SeqBracedHebung) {u : Ast.Unit} {depth : Nat}
    {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows) :
    SeqBandNamed (programm u).code rows := by
  obtain ⟨table, main, inner, declRows, htable, hmain, blank, hdecls, rowsEq⟩ :=
    unitRestProfil_zerlegung profile
  subst rows
  have declS : SeqBandNamed (unitBody u.2).code declRows :=
    unitBodyRestProfil_seqNamed hbraced inner 0 (1 + main + 1) u.2 hdecls
  have tailS : SeqBandNamed [Befehl.starte mainName, Befehl.ende]
      [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩] := by
    refine ⟨rfl, ?_⟩
    intro i b counts hi head seq p here
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at head
        subst b
        simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false,
          not_false_eq_true] at seq
    | succ i =>
        cases i with
        | zero =>
            simp only [List.length_cons, List.length_nil] at hi
            omega
        | succ i =>
            simp only [List.length_cons, List.length_nil] at hi
            omega
  have seam : ∀ b counts, (unitBody u.2).code[(unitBody u.2).code.length - 1]? = some b →
      sequentialArt b → ∀ p : KostenRestOrt,
        declRows[declRows.length - 1]? = some (some p) →
      ∃ p', [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩][0]? = some (some p') ∧
        SeqSprung p p' counts := by
    intro b counts last seq p atLast
    have rowLast := unitBodyRestProfil_letzteZeile inner 0 (1 + main + 1) u.2 hdecls b last seq
    rw [rowLast] at atLast
    simp only [Option.some.injEq] at atLast
    cases atLast
    refine ⟨⟨none, ⟨1 + main + 1, []⟩⟩, rfl, ?_⟩
    simp only [SeqSprung, KostenRestOrt.name, Option.map_none, KostenRestOrt.zeile,
      KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil, List.sum_nil,
      Nat.add_zero, Nat.zero_add]
    exact ⟨trivial, by omega⟩
  have joined := SeqBandNamed.append declS tailS seam
  simpa only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
    List.append_assoc, List.cons_append, List.nil_append] using joined

end Gabbro.Core.Beobachtung
