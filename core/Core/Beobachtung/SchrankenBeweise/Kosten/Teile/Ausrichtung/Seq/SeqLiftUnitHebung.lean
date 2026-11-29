module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restprofil
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqBandNamed
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqLiftUnitHilfe

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Static lifting of a braced function body to a named sequential band. This
    is the premise supplied by the statement-level lifting theorem; it is kept
    as a hypothesis here so the declaration and unit lifts stay independent of
    that proof. -/
def SeqBracedHebung : Prop :=
  ∀ {result : Option (Ty .value)} {before : Scope}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (owner : Option Identifier) (tree : BracedBlock result before) {rows : KostenRestProfil},
    bracedRestProfil oracle pc tail tree = some rows →
      SeqBandNamed (bracedBlock tree).code (rows.map (fun row => some ⟨owner, row⟩))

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
        exact hbraced oracle (pc + prologCode.length) returnRow (some name) body bodyProfile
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

end Gabbro.Core.Beobachtung
