module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenEinrichtung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The mass cost class selects exactly the measure-check instruction. -/
theorem kostenTaktart_mass_iff (b : Befehl) :
    kostenTaktart b = .mass ↔ ∃ slot, b = .pruefeMass slot := by
  constructor
  · intro art
    cases b <;> simp only [kostenTaktart] at art ⊢
    all_goals first | exact ⟨_, rfl⟩ | cases art
  · rintro ⟨slot, rfl⟩
    rfl

/-- Static data of a reached measure check. The lookup owner is recovered from
    the unique source declaration that emitted the instruction; the lookup into
    the source table is conditional on distinct declaration names. -/
theorem kostenMass_statisch {P : Plattform} {u : UnitMitSchranken} {t : Nat}
    {c : Kontext} {s : Zustand} {slot : Nat}
    (head : (programm u.baum).code[(s.lokal c).pc]? = some (.pruefeMass slot)) :
    ∃ (name : Identifier) (kern : FunktionsKern) (m : Measure kern.koerper.1)
      (pre post : List Befehl),
      name ∈ alleFunktionen u.baum.2 ∧
      (((alleFunktionen u.baum.2).map Subtype.val).Nodup → findeKern u.baum.2 name = some kern) ∧
      kern.mass = some m ∧
      (programm u.baum).code = pre ++ (measurePrologue (some m)).code ++ post ∧
      (s.lokal c).pc = pre.length + (expr 0 m.expression).code.length ∧ slot = 0 := by
  obtain ⟨name, kern, m, pre, post, mem, found, declared, _, _, code, position, zero⟩ :=
    programm_pruefeMass_herkunft (u := u.baum) head
  exact ⟨name, kern, m, pre, post, mem, found, declared, code, position, zero⟩

/-- The static part of the measure-installation obligation. Two pieces remain
    dynamic: uniqueness of the declaration names, so the conditional table
    lookup becomes a lookup, and the typed source prefix of the reached check
    in the same crash-free window. -/
theorem kostenMassEinrichtung_ausTeilen
    (names : ∀ u : UnitMitSchranken, ((alleFunktionen u.baum.2).map Subtype.val).Nodup)
    (origin : ∀ (P : Plattform) (u : UnitMitSchranken), Akzeptiert (einheitMitSchranken P u) →
      ∀ {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)},
      Laeufe (einheitMitSchranken P u) h ρ →
      ∀ t s c, ρ.zeit.zustand t = some s →
      ∀ {name : Identifier} {kern : FunktionsKern} {m : Measure kern.koerper.1}
        {pre post : List Befehl},
      findeKern u.baum.2 name = some kern → kern.mass = some m →
      (programm u.baum).code = pre ++ (measurePrologue (some m)).code ++ post →
      (s.lokal c).pc = pre.length + (expr 0 m.expression).code.length →
      KostenQuellpraefix ρ t c (s.lokal c) kern.koerper.1 pre (expr 0 m.expression).code
        (fun entry => entry.funktion = some name)) :
    KostenMassEinrichtungAussage := by
  intro P u accepted h ρ run t s c b first good head tick art
  obtain ⟨slot, rfl⟩ := (kostenTaktart_mass_iff b).mp art
  obtain ⟨name, kern, m, pre, post, mem, found, declared, code, position, zero⟩ :=
    kostenMass_statisch (P := P) (u := u) (t := t) (c := c) (s := s) head
  subst slot
  exact .mass name kern m (found (names u)) declared pre post code
    (origin P u accepted run t s c first (found (names u)) declared code position)

end Gabbro.Core.Beobachtung
