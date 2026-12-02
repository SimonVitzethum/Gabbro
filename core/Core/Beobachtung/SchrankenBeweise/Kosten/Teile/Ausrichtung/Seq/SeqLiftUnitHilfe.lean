module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqBandLiftHelp
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenLiftOrt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Einstiege
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SequentialRest
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetSchritt
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A seam whose left end is not sequential asks for no successor row. -/
theorem seqBandNamedSeam_nichtSeq {c1 c2 : List Befehl}
    {p1 p2 : List (Option KostenRestOrt)}
    (lastNichtSeq : ∀ b, c1[c1.length - 1]? = some b → ¬ sequentialArt b) :
    ∀ b counts, c1[c1.length - 1]? = some b → sequentialArt b →
      ∀ p : KostenRestOrt, p1[p1.length - 1]? = some (some p) →
      ∃ p', p2[0]? = some (some p') ∧ SeqSprung p p' counts := by
  intro b counts last seq p here
  exact (lastNichtSeq b last seq).elim

private theorem nichtSeq_pruefeMass_local (slot : Nat) : ¬ sequentialArt (Befehl.pruefeMass slot) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

private theorem nichtSeq_rueckVoid_local : ¬ sequentialArt .rueckVoid := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

/-- The measure prologue has no sequential last instruction: it is empty or
    ends with the measure check. -/
theorem measurePrologue_letzte_nichtSeq (measure : Option (Measure scope)) :
    ∀ b, (measurePrologue measure).code[(measurePrologue measure).code.length - 1]? = some b →
      ¬ sequentialArt b := by
  intro b atLast
  cases measure with
  | none =>
      simp only [measurePrologue, Fragment.leer, List.length_nil, Nat.zero_sub,
        List.getElem?_nil] at atLast
      cases atLast
  | some m =>
      let code := (expr 0 m.expression).code
      have idx : (code ++ [Befehl.pruefeMass 0]).length - 1 = code.length := by
        simp only [List.length_append, List.length_singleton]
        omega
      simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel] at atLast
      rw [idx] at atLast
      rw [List.getElem?_append_right (Nat.le_refl _)] at atLast
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at atLast
      subst b
      exact nichtSeq_pruefeMass_local 0

/-- The generated return instruction is not sequential. -/
theorem nichtSeq_rueckVoid : ¬ sequentialArt .rueckVoid := nichtSeq_rueckVoid_local

theorem declCode_pos_seq (d : Decl before after) : 0 < (decl d).code.length := by
  cases d with
  | constant name ordinary written valid value static fits =>
      simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]
      omega
  | function name ordinary params result valid measure body distinct returns effects vertrag =>
      simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]
      omega
  | record exported name fields valid distinct =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel, List.length_singleton]
      omega
  | tagged exported name first tail valid distinct =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel, List.length_singleton]
      omega
  | table item =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel, List.length_singleton]
      omega
  | effectGroup item =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel, List.length_singleton]
      omega
  | environment name abi row secret =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel, List.length_singleton]
      omega
  | asyncFunction args =>
      simp only [decl, Fragment.mitScope_code, asyncFunctionFragment,
        Fragment.anhaengen, Fragment.einzel, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Every declaration pays for at least one tick. -/
theorem schaetzeDekl_pos_local (d : Decl before after) : 1 ≤ schaetzeDekl d := by
  cases d with
  | function name ordinary params result valid measure body distinct returns effects vertrag =>
      simp only [schaetzeDekl, Wirkungsklasse.kostenZeile_kosten]
      exact le_rfl
  | constant name ordinary written valid value static fits =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_seq (Decl.constant name ordinary written valid value static fits)
      omega
  | record exported name fields valid distinct =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_seq (Decl.record exported name fields valid distinct)
      omega
  | tagged exported name first tail valid distinct =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_seq (Decl.tagged exported name first tail valid distinct)
      omega
  | table item =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_seq (Decl.table item)
      omega
  | effectGroup item =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_seq (Decl.effectGroup item)
      omega
  | environment name abi row secret =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_seq (Decl.environment (before := before) name abi row secret)
      omega
  | asyncFunction args =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_seq (Decl.asyncFunction args)
      omega

/-- The profile of a braced block ends with exactly one reserved tick for the
    enclosing continuation. -/
theorem bracedRestProfil_letzteZeile
    {result : Option (Ty .value)} {before : Scope}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (body : BracedBlock result before) {rows : KostenRestProfil}
    (profile : bracedRestProfil oracle pc tail body = some rows) :
    rows[rows.length - 1]? = some (tail.zahle 1) := by
  cases body with
  | braces blk =>
      simp only [bracedRestProfil] at profile
      obtain ⟨innerRows, hinner, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have idx : (innerRows ++ [tail.zahle 1]).length - 1 = innerRows.length := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [idx, List.getElem?_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem?_cons_zero]

/-- Mapping a named-owner row list through a per-position owner does not
    change a list that already carries one owner everywhere. -/
theorem mapSome_seq (owner : Option Identifier) (rows : List KostenRestZeile) :
    List.map (fun row => Option.map (KostenRestOrt.mk owner) row) (List.map some rows) =
      List.map (fun row => some (KostenRestOrt.mk owner row)) rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp only [List.map_cons, Option.map_some, ih]

/-- The last instruction of a generated program is the frame-ending one. -/
theorem programm_letzte_ist_ende (u : Ast.Unit) {pc : Nat} {b : Befehl}
    (head : (programm u).code[pc]? = some b)
    (noSucc : ¬ pc + 1 < (programm u).code.length) : b = .ende := by
  have pcLt : pc < (programm u).code.length := (List.getElem?_eq_some_iff.mp head).1
  simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
    List.length_append, List.length_singleton] at head noSucc pcLt ⊢
  have pcEq : pc = (unitBody u.2).code.length + 1 := by omega
  subst pc
  have lenLeft : ((unitBody u.2).code ++ [Befehl.starte mainName]).length =
      (unitBody u.2).code.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  rw [← lenLeft] at head
  rw [List.getElem?_append_right (Nat.le_refl _)] at head
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at head
  exact head.symm

/-- The generated end instruction stops the acting frame. -/
theorem ende_uebertrag_nichtAktiv (r : Rahmen) (live : Nat → Bool) (value : Int) :
    ¬ (Befehl.ende.uebertrag r live value).Aktiv := by
  intro active
  simp only [Befehl.uebertrag, Befehl.auswerten, Rahmen.Aktiv] at active
  cases active.1

/-- A frame ending at its last instruction can pay its own tick: its row is
    positive and the stopped context has no residual continuation. -/
theorem kostenRestAbnahme_seqEnde {u : Ast.Unit} {c : Kontext} {s after : Zustand}
    {rest : Nat} (halted : ¬ (after.lokal c).Aktiv) (active0 : (s.lokal c).Aktiv)
    (budget : zustandRestbudget u c s = some rest) :
    ∃ next, zustandRestbudget u c after = some next ∧ next + 1 ≤ rest := by
  obtain ⟨depth, saved, current, stackBudget, here, restEq⟩ :=
    zustandRestbudget_ort active0 budget
  refine ⟨0, ?_, ?_⟩
  · simpa only [zustandRestbudget] using rahmenRestbudget_beendet halted
  · have positive := kostenRestAmOrt_ge_eins here
    omega

/-- The first row of any declaration profile belongs to the loader's own
    band: it is nameless, and its reserve fits inside the declaration's cost. -/
theorem declRestProfil_ersteZeile {before} (inner : Option KostenTabelle) (pc : Nat)
    (cont : KostenRestZeile) (d : Decl before after) {rows : List (Option KostenRestOrt)}
    (profile : declRestProfil inner pc cont d = some rows) :
    ∃ n : Nat, 1 ≤ n ∧ n ≤ schaetzeDekl d ∧
      rows[0]? = some (some ⟨none, cont.zahle n⟩) := by
  cases hd : d with
  | function name ordinary params result valid measure body distinct returns effects vertrag =>
      simp only [hd, declRestProfil] at profile
      obtain ⟨functionRows, hfun, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      refine ⟨1, le_rfl, ?_, rfl⟩
      simp only [schaetzeDekl, Wirkungsklasse.kostenZeile_kosten]
      exact le_rfl
  | _ =>
      simp only [hd, declRestProfil] at profile
      cases profile
      let n := (decl d).code.length
      have hpos : 0 < n := by
        dsimp only [n]
        exact declCode_pos_seq d
      have at0 : (((cont.vor n).map (fun row => some (KostenRestOrt.mk none row))))[0]? =
          some (some (KostenRestOrt.mk none (cont.zahle n))) := by
        rw [List.getElem?_map]
        rw [KostenRestZeile.vor_an cont n 0 hpos]
        simp only [Nat.sub_zero, Option.map_some]
      refine ⟨n, Nat.succ_le_of_lt hpos, ?_, ?_⟩
      · dsimp only [n]
        rw [hd]
        simp only [schaetzeDekl, fragmentKosten_laenge]
        exact le_rfl
      · simpa only [n, hd] using at0

/-- A generated function declaration ends with the non-sequential return
    instruction, so no successor row is owed at its last position. -/
theorem declFunction_letzte_nichtSeq {before} (d : Decl before before)
    (isFun : ∃ name ordinary params result valid measure body distinct returns effects vertrag,
      d = Decl.function name ordinary params result valid measure body distinct returns effects vertrag) :
    ∀ b, (decl d).code[(decl d).code.length - 1]? = some b → ¬ sequentialArt b := by
  obtain ⟨name, ordinary, params, result, valid, measure, body, distinct, returns, effects, vertrag, rfl⟩ := isFun
  intro b atLast
  let header := functionInstruction before name params result measure.isSome
    (functionCode result measure body) (declaredEffects effects)
  let c2 := (functionCode result measure body).code
  have c2Last : c2[c2.length - 1]? = some Befehl.rueckVoid := by
    dsimp only [c2]
    simp only [functionCode, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_singleton]
    have idx : (measurePrologue measure).code.length + (bracedBlock body).code.length + 1 - 1 =
        (measurePrologue measure).code.length + (bracedBlock body).code.length := by omega
    rw [idx]
    have lenEq : ((measurePrologue measure).code ++ (bracedBlock body).code).length =
        (measurePrologue measure).code.length + (bracedBlock body).code.length := by
      simp only [List.length_append]
    rw [← lenEq, List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  have sumIdx : ([header] ++ c2).length - 1 = c2.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel] at atLast
  rw [sumIdx] at atLast
  have c2pos : 0 < c2.length := by
    have inRange := (List.getElem?_eq_some_iff.mp c2Last).1
    omega
  rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at atLast
  have bEq : b = Befehl.rueckVoid := by
    have h : c2[c2.length - 1]? = some b := by
      simpa only [List.length_singleton, Nat.sub_self] using atLast
    exact (Option.some.inj (c2Last.symm.trans h)).symm
  subst b
  exact nichtSeq_rueckVoid_local

/-- A unit-body profile has exactly one row per emitted instruction. -/
theorem unitBodyRestProfil_laenge_seq {before} (inner : Option KostenTabelle) (pc : Nat)
    (dispatch : Nat) (tree : UnitBody before after) {rows : List (Option KostenRestOrt)}
    (profile : unitBodyRestProfil inner pc dispatch tree = some rows) :
    rows.length = (unitBody tree).code.length := by
  induction tree generalizing pc rows with
  | done =>
      cases profile
      rfl
  | @step before middle after first rest ih =>
      simp only [unitBodyRestProfil] at profile
      obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let cont : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
      have leftLen := declRestProfil_laenge inner pc cont first left hleft
      have rightLen := ih (pc := pc + left.length) (rows := right) hright
      simp only [List.length_append, leftLen, rightLen, unitBody, Fragment.anhaengen]

/-- At every sequential last instruction of a unit body the last row belongs
    to the loader's own band and holds exactly the dispatch reserve. -/
theorem unitBodyRestProfil_letzteZeile {before} (inner : Option KostenTabelle) (pc : Nat)
    (dispatch : Nat) (tree : UnitBody before after) {rows : List (Option KostenRestOrt)}
    (profile : unitBodyRestProfil inner pc dispatch tree = some rows) :
    ∀ b, (unitBody tree).code[(unitBody tree).code.length - 1]? = some b → sequentialArt b →
      rows[rows.length - 1]? = some (some ⟨none, (⟨dispatch, []⟩ : KostenRestZeile).zahle 1⟩) := by
  induction tree generalizing pc rows with
  | done =>
      intro b last seq
      simp only [unitBody, Fragment.leer, List.length_nil, Nat.zero_sub,
        List.getElem?_nil] at last
      cases last
  | @step before middle after first rest ih =>
      simp only [unitBodyRestProfil] at profile
      obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      cases hrest : rest with
      | done =>
          simp only [unitBodyRestProfil, hrest] at hright
          cases hright
          intro b last seq
          simp only [unitBody, hrest, Fragment.anhaengen, Fragment.leer, List.append_nil] at last
          cases hd : first with
          | function fn ordinary params result valid measure body distinct returns effects vertrag =>
              have nonseq := declFunction_letzte_nichtSeq first
                  ⟨fn, ordinary, params, result, valid, measure, body, distinct, returns, effects, vertrag, hd⟩
              exact (nonseq b (by simpa only [hd] using last) seq).elim
          | _ =>
              simp only [hd, declRestProfil] at hleft
              cases hleft
              simp only [List.append_nil]
              rw [← hd]
              let cont : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
              have hpos : 0 < (decl first).code.length := declCode_pos_seq first
              have lastOfRows : ((cont.vor (decl first).code.length).map
                  (fun row => some (KostenRestOrt.mk none row)))[
                    (decl first).code.length - 1]? =
                  some (some (KostenRestOrt.mk none (cont.zahle 1))) := by
                rw [List.getElem?_map]
                have hbound : (decl first).code.length - 1 < (decl first).code.length := by
                  omega
                rw [KostenRestZeile.vor_an cont (decl first).code.length
                    ((decl first).code.length - 1) hbound]
                have hlast : (decl first).code.length - ((decl first).code.length - 1) = 1 := by
                  omega
                rw [hlast]
                simp only [Option.map_some]
              have idxEq : ((cont.vor (decl first).code.length).map
                  (fun row => some (KostenRestOrt.mk none row))).length - 1 =
                  (decl first).code.length - 1 := by
                simp only [List.length_map, KostenRestZeile.vor_laenge]
              rw [idxEq]
              simpa only [cont, hrest, summeDeklarationen, Nat.zero_add] using lastOfRows
      | step d' rest' =>
          intro b last seq
          simp only [unitBody, Fragment.anhaengen, hrest] at last
          have rightLen := unitBodyRestProfil_laenge_seq inner (pc + left.length) dispatch rest hright
          have tailPos : 0 < ((decl d').code ++ (unitBody rest').code).length := by
            simp only [List.length_append]
            have hp := declCode_pos_seq d'
            omega
          have tailPos' : 0 < (decl d').code.length + (unitBody rest').code.length := by
            simpa only [List.length_append] using tailPos
          have codeIdx : ((decl first).code ++ ((decl d').code ++ (unitBody rest').code)).length - 1 =
              (decl first).code.length + (((decl d').code ++ (unitBody rest').code).length - 1) := by
            simp only [List.length_append]
            omega
          have lastRight : ((decl d').code ++ (unitBody rest').code)[
              (((decl d').code ++ (unitBody rest').code).length - 1)]? = some b := by
            rw [codeIdx, List.getElem?_append_right (by omega)] at last
            have idx : (decl first).code.length +
                (((decl d').code ++ (unitBody rest').code).length - 1) -
                (decl first).code.length =
                (((decl d').code ++ (unitBody rest').code).length - 1) := by omega
            rw [idx] at last
            exact last
          have lastRight' : (unitBody rest).code[(unitBody rest).code.length - 1]? = some b := by
            simpa only [unitBody, hrest, Fragment.anhaengen] using lastRight
          have rowLast := ih (pc := pc + left.length) (rows := right) hright b lastRight' seq
          have posRightRows : 0 < right.length := by
            rw [rightLen]
            simpa only [unitBody, hrest, Fragment.anhaengen] using tailPos
          rw [show (left ++ right).length - 1 = left.length + (right.length - 1) by
            simp only [List.length_append]
            omega]
          rw [List.getElem?_append_right (by omega)]
          have idx : left.length + (right.length - 1) - left.length = right.length - 1 := by omega
          rw [idx]
          exact rowLast

end Gabbro.Core.Beobachtung
