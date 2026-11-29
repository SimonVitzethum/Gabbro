module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestortPositiv
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- An active frame has no stop or return marker. -/
private theorem aktiv_nichtBeendet {r : Rahmen} (active : r.Aktiv) :
    (r.stopp.isSome || r.rueckgabe.isSome) = false := by
  rw [Rahmen.Aktiv] at active
  rcases active with ⟨stopped, returned⟩
  simp only [stopped, returned, Option.isSome_none, Bool.false_or]

/-- A return with a saved continuation keeps the caller's active markers. -/
private theorem aktiv_rueckkehr_keep {r : Rahmen} {k : Fortsetzung} {stack : List Fortsetzung}
    {value : Option Dynamisch} (fort : r.fortsetzungen = k :: stack) (active : r.Aktiv) :
    (r.rueckkehr value).Aktiv := by
  rw [Rahmen.Aktiv] at active ⊢
  rw [Rahmen.rueckkehr, fort]
  exact active

/-- A stopped context keeps no executable continuation. -/
private theorem rahmenRestbudget_nichtAktiv {u : Ast.Unit} {r : Rahmen}
    (inactive : ¬ r.Aktiv) : rahmenRestbudget u r = some 0 := by
  unfold rahmenRestbudget
  rw [Rahmen.Aktiv] at inactive
  by_cases stopped : r.stopp = none
  · have returned : r.rueckgabe ≠ none := by
      intro same
      exact inactive ⟨stopped, same⟩
    cases marker : r.rueckgabe with
    | none => exact (returned marker).elim
    | some _ => simp only [stopped, marker, Option.isSome_none, Option.isSome_some,
        Bool.false_or, Bool.true_or, if_true]
  · cases marker : r.stopp with
    | none => exact (stopped marker).elim
    | some _ => simp only [marker, Option.isSome_some, Bool.true_or, if_true]

/-- The stack decomposition of a savings profile adds the topmost row. -/
private theorem gespeichertesRestbudget_cons {u : Ast.Unit} {k : Fortsetzung}
    {stack : List Fortsetzung} {depth saved current : Nat}
    (base : gespeichertesRestbudget u stack = some (depth, saved))
    (here : kostenRestAmOrt u depth k.pc k.funktion k.zaehler = some current) :
    gespeichertesRestbudget u (k :: stack) =
      some (depth - (if k.funktion.isSome then 1 else 0), saved + current) := by
  simp only [gespeichertesRestbudget, base, Option.bind_eq_bind, Option.bind_some, here,
    Option.pure_def]

/-- A live activation's residual budget always covers its next tick. -/
private theorem rahmenRestbudget_positiv {u : Ast.Unit} {r : Rahmen} {rest : Nat}
    (active : r.Aktiv) (budget : rahmenRestbudget u r = some rest) : 1 ≤ rest := by
  rw [rahmenRestbudget, aktiv_nichtBeendet active] at budget
  rw [if_neg Bool.false_eq_true_eq_False] at budget
  cases stackBudget : gespeichertesRestbudget u r.fortsetzungen with
  | none =>
      simp only [stackBudget, Option.bind_eq_bind, Option.bind_none] at budget
      cases budget
  | some pair =>
      cases pair with
      | mk depth saved =>
          rw [stackBudget] at budget
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at budget
          cases here : kostenRestAmOrt u depth r.pc r.funktion r.zaehler with
          | none =>
              rw [here] at budget
              cases budget
          | some current =>
              rw [here] at budget
              simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                Option.pure_def] at budget
              subst rest
              have positive := kostenRestAmOrt_ge_eins here
              omega

/-- A return either stops the context or restores the saved caller. Both
    outcomes are funded by the removed activation's reservation. -/
private theorem kostenRestAbnahme_rueckkehr {u : Ast.Unit} {r out : Rahmen}
    {value : Option Dynamisch} {rest : Nat}
    (outcome : out = r.rueckkehr value ∨ ¬ out.Aktiv) (active : r.Aktiv)
    (budget : rahmenRestbudget u r = some rest) :
    ∃ next, rahmenRestbudget u out = some next ∧ next + 1 ≤ rest := by
  rcases outcome with restored | inactive
  · subst out
    rw [rahmenRestbudget, aktiv_nichtBeendet active] at budget
    rw [if_neg Bool.false_eq_true_eq_False] at budget
    cases stackBudget : gespeichertesRestbudget u r.fortsetzungen with
    | none =>
        simp only [stackBudget, Option.bind_eq_bind, Option.bind_none] at budget
        cases budget
    | some pair =>
        cases pair with
        | mk depth current =>
            rw [stackBudget] at budget
            simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at budget
            cases here : kostenRestAmOrt u depth r.pc r.funktion r.zaehler with
            | none =>
                rw [here] at budget
                cases budget
            | some currentValue =>
                rw [here] at budget
                simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                  Option.pure_def] at budget
                subst rest
                have positive := kostenRestAmOrt_ge_eins here
                cases savedStack : r.fortsetzungen with
                | nil =>
                    rw [savedStack] at stackBudget
                    change some (kostenTiefe u, 0) = some (depth, current) at stackBudget
                    rcases stackBudget with ⟨depthEq, savedEq⟩
                    have stopped : rahmenRestbudget u (r.rueckkehr value) = some 0 := by
                      rw [rahmenRestbudget, Rahmen.rueckkehr, savedStack]
                      cases value with
                      | none =>
                          simp only [Option.isSome_none]
                          rw [if_neg Bool.false_eq_true_eq_False]
                          simp only [Option.isSome_some, Bool.true_or, if_true]
                      | some _ =>
                          simp only [Option.isSome_some]
                          rw [if_pos trivial]
                          simp only [Option.isSome_none, Bool.false_or, if_true]
                    exact ⟨0, stopped, by omega⟩
                | cons k stack =>
                    cases base : gespeichertesRestbudget u stack with
                    | none =>
                        rw [savedStack, gespeichertesRestbudget, base] at stackBudget
                        cases stackBudget
                    | some basePair =>
                        cases basePair with
                        | mk depthSaved savedSaved =>
                            rw [savedStack, gespeichertesRestbudget, base] at stackBudget
                            simp only [Option.bind_eq_bind, Option.bind_some,
                              Option.pure_def] at stackBudget
                            cases top : kostenRestAmOrt u depthSaved k.pc k.funktion k.zaehler with
                            | none =>
                                rw [top] at stackBudget
                                cases stackBudget
                            | some topValue =>
                                rw [top] at stackBudget
                                simp only [Option.bind_eq_bind, Option.bind_some,
                                  Option.pure_def, Option.some.injEq] at stackBudget
                                rcases stackBudget with ⟨depthEq, savedEq⟩
                                have restoredActive : (r.rueckkehr value).Aktiv :=
                                  aktiv_rueckkehr_keep savedStack active
                                have restoredBudget : rahmenRestbudget u
                                    (r.rueckkehr value) = some (savedSaved + topValue) := by
                                  rw [rahmenRestbudget, aktiv_nichtBeendet restoredActive]
                                  rw [if_neg Bool.false_eq_true_eq_False]
                                  rw [Rahmen.rueckkehr, savedStack]
                                  simp only [base, Option.bind_eq_bind, Option.bind_some,
                                    top, Option.pure_def]
                                exact ⟨savedSaved + topValue, restoredBudget, by omega⟩
  · have stopped : rahmenRestbudget u out = some 0 := rahmenRestbudget_nichtAktiv inactive
    exact ⟨0, stopped, by have funded := rahmenRestbudget_positiv active budget; omega⟩

/-- The return tick pays for itself: the restored continuation keeps exactly
    its saved budget and the removed function's row funds the tick. -/
theorem kostenRestRueckkehr : KostenRestRueckkehrAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered installed art
  intro rest budget
  obtain ⟨spurv, seen⟩ := tick.spur
  obtain ⟨_, executed, _, _, _, head, active, _, _⟩ := kostenKopf_imTakt tick.erster seen
  have same : executed = b := Option.some.inj (head.symm.trans tick.kopf)
  subst executed
  let r := s.lokal c
  have budgetR : rahmenRestbudget u.baum r = some rest := by
    simpa only [zustandRestbudget, r] using budget
  have isReturn : (∃ src target, b = .zurueck src target) ∨ b = .rueckVoid := by
    cases b <;> simp only [kostenTaktart, reduceCtorEq] at art ⊢
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inr trivial
  have funding : ∀ value : Option Dynamisch,
      (∀ read : Int,
        b.uebertrag r s.regionLive read = r.rueckkehr value) →
      ∃ next, zustandRestbudget u.baum c after = some next ∧ next + 1 ≤ rest := by
    intro value transfer
    have out := kostenUebertrag_imTakt tick.erster tick.letzter seen
      (by simpa only [r] using tick.kopf) (by
        intro read
        simpa only [r] using transfer read)
    have outcome : after.lokal c = r.rueckkehr value ∨ ¬ (after.lokal c).Aktiv :=
      out.elim Or.inr Or.inl
    obtain ⟨next, nextBudget, le⟩ := kostenRestAbnahme_rueckkehr outcome active budgetR
    exact ⟨next, by simpa only [zustandRestbudget] using nextBudget, le⟩
  rcases isReturn with ⟨src, target, rfl⟩ | rfl
  · exact funding ((r.temp src).bind (wertIn target)) (fun _ => rfl)
  · exact funding none (fun _ => rfl)

end Gabbro.Core.Beobachtung
