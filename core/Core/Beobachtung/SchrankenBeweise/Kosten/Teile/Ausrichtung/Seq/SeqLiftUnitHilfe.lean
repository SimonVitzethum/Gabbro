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

private theorem declCode_pos_local (d : Decl before after) : 0 < (decl d).code.length := by
  cases d with
  | constant name ordinary written valid value static fits =>
      simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]
      omega
  | function name ordinary params result valid measure body distinct returns effects =>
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
  | function name ordinary params result valid measure body distinct returns effects =>
      simp only [schaetzeDekl, Wirkungsklasse.kostenZeile_kosten]
      exact le_rfl
  | constant name ordinary written valid value static fits =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_local (Decl.constant name ordinary written valid value static fits)
      omega
  | record exported name fields valid distinct =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_local (Decl.record exported name fields valid distinct)
      omega
  | tagged exported name first tail valid distinct =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_local (Decl.tagged exported name first tail valid distinct)
      omega
  | table item =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_local (Decl.table item)
      omega
  | effectGroup item =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_local (Decl.effectGroup item)
      omega
  | environment name abi row secret =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_local (Decl.environment (before := before) name abi row secret)
      omega
  | asyncFunction args =>
      simp only [schaetzeDekl, fragmentKosten_laenge]
      have h := declCode_pos_local (Decl.asyncFunction args)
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

end Gabbro.Core.Beobachtung
