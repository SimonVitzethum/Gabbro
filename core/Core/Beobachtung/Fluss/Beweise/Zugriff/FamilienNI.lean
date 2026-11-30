/-
  The pinned family statement `ZugriffNIAussage` is `FamilienNI .zugriff`, which quantifies over
  every instruction whose family is `.zugriff`. That family holds three constructors: `.zugriff`,
  `.faden` and `.aussen` (`Befehl.familie`). The proved packet `zugriffFormNI` covers only the
  first. This file discharges that case outright and reduces the whole family statement to the
  two remaining duties: run-level noninterference of a lifecycle step and of an outside-question
  step under `RegelFluss` alone. Neither duty follows from the four building blocks used for
  access steps (run-level coupling, graph coupling, step existence, form packet): the first three
  are specific to a memory access. In the tree the two duties are pinned as
  `QuellVergleichFadenAussage` and `QuellVergleichAussenAussage`, both with the extra premise
  `Annahme.Quelle.Akzeptiert`, and both open. `zugriffNI_aus_faden_aussen` is a reduction, not a
  proof of `ZugriffNIAussage`.
-/
module

public import Core.Beobachtung.Fluss.Beweise.Zugriff.NI

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Befehl Fadenform)

/-- The access-constructor case of the pinned family statement, from the proved form packet. -/
theorem zugriffNI_zugriff (p : Fragment) (plattform : Plattform) (z : Ast.Semantik.Zugriffsform) :
    RegelFluss (p.einheit plattform) (Befehl.zugriff z) →
      RegelNIPflichtCore (E := p.einheit plattform) (Befehl.zugriff z) :=
  zugriffFormNI p plattform z

/-- The `.zugriff` family has exactly three constructors: access, lifecycle and outside question. -/
theorem bef_familie_zugriff_faelle (f : Befehl) (h : f.familie = .zugriff) :
    (∃ z, f = .zugriff z) ∨ (∃ z, f = .faden z) ∨ (∃ z, f = .aussen z) := by
  cases f with
  | zugriff z => exact Or.inl ⟨z, rfl⟩
  | faden z => exact Or.inr (Or.inl ⟨z, rfl⟩)
  | aussen z => exact Or.inr (Or.inr ⟨z, rfl⟩)
  | _ =>
    simp only [Befehl.familie] at h
    cases h

/-- The pinned family statement reduced to the two lifecycle/outside duties. This is not a proof
    of `ZugriffNIAussage`: the two premises are precisely the uncovered part of the family. -/
theorem zugriffNI_aus_faden_aussen
    (faden : ∀ (p : Fragment) (plattform : Plattform) (z : Fadenform),
      RegelFluss (p.einheit plattform) (Befehl.faden z) →
        RegelNIPflichtCore (E := p.einheit plattform) (Befehl.faden z))
    (aussen : ∀ (p : Fragment) (plattform : Plattform) (z : Gabbro.Core.Aussenfrage.Aussenfrageform),
      RegelFluss (p.einheit plattform) (Befehl.aussen z) →
        RegelNIPflichtCore (E := p.einheit plattform) (Befehl.aussen z)) :
    ZugriffNIAussage := by
  intro p plattform f familie fluss
  rcases bef_familie_zugriff_faelle f familie with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact zugriffNI_zugriff p plattform z fluss
  · exact faden p plattform z fluss
  · exact aussen p plattform z fluss

end Gabbro.Core.Beobachtung
