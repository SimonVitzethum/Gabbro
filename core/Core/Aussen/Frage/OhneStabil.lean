/-
  File:      core/Core/Aussen/Frage/OhneStabil.lean
  Subject:   W2 outside-apply — validity at commit without any row-stability branch.

  `GueltigBeiCommit` has only the same-event check (`frisch`): no row states stability
  for any object. The duty `GueltigOhneStabil` is the same check by name, kept so the
  migration diff stays readable; `CommitOhneStabilAussage` shows it is established by
  every successful atomic answer and refused on a changed outside, for EVERY touched
  access, with no stability premise at all.

  The removed stability branch stays refuted: `commitOhneStabil_entfernt` shows a
  question whose same-event check fails is not valid at commit. A program that relied
  on foreign-process stability is rejected by the checker; a program that revalidates
  at commit is unaffected.
-/
module

public import Core.Aussen.Bindung
public import Core.Katalog.Aussen

@[expose] public section

namespace Gabbro.Core.Aussenfrage

open Gabbro.Core.Aussen
open Gabbro.Core.Katalog

/-- **Validity at commit, without row stability**: every identity, right, generation
    and precondition holds at the commit snapshot through the program's own handle.
    No row assures anything. -/
def GueltigOhneStabil (p : Plattform) (s : AussenSicht) (q : Frage) : Prop :=
  q.zugriffe.all (s.gueltig q.endpoint) = true

/-- Without stability the duty is stronger: it implies the old same-event branch. -/
theorem ohneStabil_frisch {p : Plattform} {s : AussenSicht} {q : Frage}
    (h : GueltigOhneStabil p s q) : GueltigBeiCommit p s q :=
  .frisch h

/-- **The commit duty without outside contracts.** A successful atomic answer
    establishes the same-event check at its commit snapshot; on a changed outside
    every touched access fails it — with no stability premise anywhere. -/
def CommitOhneStabilAussage : Prop :=
  (∀ (p : Plattform) (s : AussenSicht) (q : Frage) (a : Antwort),
    atomar p s q = .antwort a → a.result.isOk = true → GueltigOhneStabil p s q) ∧
  (∀ (p : Plattform) (s₁ : AussenSicht) (q : Frage) (t : Zugriff),
    t ∈ q.zugriffe →
    ∃ s₂ : AussenSicht, (∀ o, (s₂.objects o).alive = false) ∧ ¬ GueltigOhneStabil p s₂ q)

/-- A successful atomic answer establishes the same-event check. -/
theorem commitOhneStabil_atomar {p : Plattform} {s : AussenSicht} {q : Frage} {a : Antwort}
    (antwort : atomar p s q = .antwort a) (erfolg : a.result.isOk = true) :
    GueltigOhneStabil p s q := by
  have h : ∀ access ∈ q.zugriffe, s.gueltig q.endpoint access = true := by
    cases hv : a.result with
    | ok v => exact (atomar_aktuell antwort hv).2.2
    | error e =>
      rw [hv] at erfolg
      simp only [Except.isOk, Except.toBool] at erfolg
      exact False.elim (Bool.false_ne_true erfolg)
  simp only [GueltigOhneStabil]
  exact List.all_eq_true.mpr h

/-- On a changed outside the same question fails the same-event check. -/
theorem commitOhneStabil_ungueltig (p : Plattform) (s₁ : AussenSicht) (q : Frage)
    (t : Zugriff) (mem : t ∈ q.zugriffe) :
    ∃ s₂ : AussenSicht, (∀ o, (s₂.objects o).alive = false) ∧ ¬ GueltigOhneStabil p s₂ q := by
  refine ⟨{ s₁ with objects := fun _ => ⟨0, false, false, [], fun _ => 0⟩ }, ?_, ?_⟩
  · intro o
    rfl
  · intro hval
    simp only [GueltigOhneStabil] at hval
    have htrue := (List.all_eq_true.mp hval) t mem
    have hfalse := tot_gueltig_falsch
      ({ s₁ with objects := fun _ => ⟨0, false, false, [], fun _ => 0⟩ } : AussenSicht)
      q.endpoint t (fun _ => rfl)
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue

theorem commitOhneStabil : CommitOhneStabilAussage :=
  ⟨fun _ _ _ _ antwort erfolg => commitOhneStabil_atomar antwort erfolg,
    fun p s₁ q t mem => commitOhneStabil_ungueltig p s₁ q t mem⟩

/-- Jointly satisfiable: a hosted read is valid at commit without stability. -/
theorem commitOhneStabil_erfuellbar :
    ∃ (p : Plattform) (s : AussenSicht) (q : Frage) (a : Antwort),
      GueltigOhneStabil p s q ∧ atomar p s q = .antwort a ∧ a.result.isOk = true := by
  obtain ⟨s, q, a, _, reply, ok⟩ := gueltig_erfuellbar .x86_64 []
  exact ⟨.x86_64, s, q, a, commitOhneStabil_atomar reply ok, reply, ok⟩

/-- **The removed stability branch stays refuted**: a question whose same-event check
    fails on a snapshot is not valid at commit on it. What only the old stability branch
    validated is now refused. -/
theorem commitOhneStabil_entfernt (p : Plattform) (s : AussenSicht) (q : Frage)
    (strikt : q.zugriffe.all (s.gueltig q.endpoint) = false) :
    ¬ GueltigBeiCommit p s q :=
  stabil_zweig_entfernt p s q strikt

end Gabbro.Core.Aussenfrage
