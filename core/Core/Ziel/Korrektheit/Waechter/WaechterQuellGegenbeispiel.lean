module

public import Core.Ziel.Korrektheit.Beweise.BegleitPruefer
public import Core.Ziel.Korrektheit.Waechter.WaechterLinearKorrekt

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse

open Gabbro.Core Ast Ast.Semantik Annahme Maschine Katalog

private abbrev capacity := (sourceUtf8 ['x']).size
private abbrev textScope : Scope := [(WrittenType.text capacity).binding indexName false true]

private def teilfolgeUnit : Ast.Unit :=
  let value : Expr [] (.text capacity) := .substring (.textLiteral ['x']) (.lit 0) (.lit 1)
  let unused : Decl textScope textScope :=
    .function indexName (directName_of_singleton rfl) [] none (fun _ h => (List.not_mem_nil h).elim)
      none (.braces .done) List.nodup_nil (fun h => by cases h) none
  ⟨textScope, .step (.constant indexName indexName_ordinary (.text capacity) trivial value
      ⟨trivial, trivial, trivial⟩ (Nat.le_refl _)) (.step unused .done)⟩

private abbrev teilfolgeFragment := fragment .unit teilfolgeUnit
private abbrev teilfolgeCode := teilfolgeFragment.code

private theorem teilfolgeCode_eq : teilfolgeCode =
    [.textLiteral 0 ['x'], .literal 1 0, .literal 2 1, .substring 0 capacity, .bindeWert 0 (.text capacity) true,
      .definiere indexName [] none 1 3 false [] none, .blockEnde 0, .rueckVoid, .starte mainName, .ende] := rfl

private theorem teilfolgeAltFragment : waechterFragmentCode teilfolgeCode = true := rfl
private theorem teilfolgeIntervalleRefusiert : pruefeIntervalle teilfolgeCode = false := rfl

/-- The function table may contain `x`, but never `main`. -/
private def KeinMain (r : Semantik.Rahmen) : Prop :=
  ∀ f ∈ r.funktionen, f.name = indexName

private theorem keinMain_find {r : Semantik.Rahmen} (table : KeinMain r) :
    Funktion.finde r.funktionen mainName = none := by
  unfold Funktion.finde
  apply List.find?_eq_none.mpr
  intro f mem selected
  rw [table f mem] at selected
  exact Bool.false_ne_true selected

private theorem teilfolge_normalisiert (b : Befehl) (mem : b ∈ teilfolgeCode) (r : Semantik.Rahmen)
    (table : KeinMain r) (live : Nat → Bool) :
    b.Privat ∧ KeinMain (b.auswerten r live) ∧
      linearRahmen (b.auswerten r live) = b.auswerten (linearRahmen r) := by
  rw [teilfolgeCode_eq] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl, table, rfl⟩ | skip
  · refine ⟨.inl rfl, ?_, linearRahmen_auswerten _ rfl r live (fun impossible => nomatch impossible)⟩
    simp only [Befehl.auswerten, Id.run]
    repeat first | exact table | split
  · refine ⟨.inl rfl, ?_, rfl⟩
    intro f present
    change f ∈ _ :: r.funktionen at present
    rcases List.mem_cons.mp present with rfl | rest
    · rfl
    · exact table f rest
  · refine ⟨.inl rfl, ?_⟩
    have sameStack : (linearRahmen r).fortsetzungen = r.fortsetzungen := rfl
    simp only [Befehl.auswerten, Rahmen.rueckkehr, sameStack]
    split <;> exact ⟨table, rfl⟩
  · refine ⟨.inr (.inl rfl), ?_⟩
    have sameTable : (linearRahmen r).funktionen = r.funktionen := rfl
    simp only [Befehl.auswerten, Id.run, sameTable, keinMain_find table]
    repeat first | exact ⟨table, rfl⟩ | split

private theorem teilfolgeWaechter : WaechterHalten (einheitVon .x86_64 teilfolgeUnit) := by
  let p := teilfolgeFragment
  refine ⟨?_, ?_, Linken.fragment_sperrhalter_halten p .x86_64⟩
  · intro run admits cut op args demand
    obtain ⟨c, b, head, guard⟩ : ∃ c b, kopf p.code (run.zeit.zustand cut.val) c = some b ∧
        b.guard ((run.zeit.zustand cut.val).lokal c) = some ⟨op, args⟩ := demand
    let invariant (r : Semantik.Rahmen) : Prop :=
      KeinMain r ∧ ∃ fuel, linearPruefe p.code fuel (linearRahmen r) = true
    have frame := privatRahmen_lauf p .x86_64 invariant ?_ ?_ run admits cut.val c
    · have active : (linearRahmen ((run.zeit.zustand cut.val).lokal c)).Aktiv := kopf_aktiv head
      have lookup := (linearKopf_aktiv active).trans (Gabbro.Core.Ast.Semantik.kopf_code head)
      rw [← linearRahmen_guard] at guard
      exact (linearBedarf_iff guard).mp (linearPruefe_head frame.2 lookup).1
    · intro k machine regions kanaele context
      refine ⟨fun _ present => (List.not_mem_nil present).elim, p.code.length, ?_⟩
      have pc : ((startdaten p.eingang p.eintritte k machine regions kanaele).lokal context).pc = 0 := by
        change (if context = eintritt then 0 else (none : Option Nat).getD 0) = 0
        split <;> rfl
      have normalized : linearRahmen ((startdaten p.eingang p.eintritte k machine regions kanaele).lokal context) =
          linearStart p 0 := congrArg (fun pos => { linearStart p 0 with pc := pos }) pc
      rw [normalized]
      rfl
    · intro b r live lookup active before
      obtain ⟨privat, table, normalized⟩ := teilfolge_normalisiert b (List.mem_of_getElem? lookup) r before.1 live
      refine ⟨privat, table, ?_⟩
      rw [normalized]
      have active' : (linearRahmen r).Aktiv := active
      exact (linearPruefe_head before.2 ((linearKopf_aktiv active').trans lookup)).2
  · intro run _ cut ⟨C, closed⟩
    exact Linken.fragment_geschlossen_wartend_leer p .x86_64 (run.zeit.zustand cut.val) C closed

/-- On elaborated source units, the old interval verdict misses a safe substring before a function. -/
theorem prueferWaechter_codeVollstaendigkeitWiderlegt : ¬ (∀ P t,
    waechterFragmentCode (fragment .unit t).code = true → WaechterHalten (einheitVon P t) →
      pruefeIntervalle (fragment .unit t).code = true) := by
  intro complete
  exact Bool.false_ne_true (teilfolgeIntervalleRefusiert.symm.trans
    (complete .x86_64 teilfolgeUnit teilfolgeAltFragment teilfolgeWaechter))

/-- The old combined checker still refused this unit after its local and clause components passed. -/
theorem prueferKombiniert_codeVollstaendigkeitWiderlegt :
    ¬ PrueferVollstaendigAussage
      { prueferKombiniert with
        pruefeWaechter := fun _ t => pruefeIntervalle (fragment .unit t).code
        fragmentWaechter := fun _ t => waechterFragmentCode (fragment .unit t).code } := by
  intro complete
  have clauses : KlauselnWahr (einheitVon .x86_64 teilfolgeUnit) := by
    rw [einheitVon_mitInvarianten]
    exact prueferKlauselnKorrekt_fuerDecidierbar .x86_64 ⟨teilfolgeUnit, []⟩ (pruefeEinheit_leer _)
  have localRule : Lokal (einheitVon .x86_64 teilfolgeUnit) :=
    prueferKombiniert_lokalKorrekt .x86_64 teilfolgeUnit rfl
  have verdict := complete .x86_64 teilfolgeUnit rfl ⟨localRule, clauses, teilfolgeWaechter⟩
  exact Bool.false_ne_true verdict

end Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse
