module

public import Core.Ast.Semantik.Elaborierung
public import Core.Annahme.Klauseln

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- An ordinary return publishes to its caller even when the context stays live.
    A reason exit can occur before other contexts finish. Publication uses the
    post-state of the same release or termination step. -/
def PublishesState (before after : Zustand) (c : Kontext) (b : Befehl) : Prop :=
  (match b with
    | .zurueck .. | .rueckVoid | .ende | .faden (.beende _) | .zugriff (.veroeffentliche ..) => True
    | _ => False) ∨
  (before.status c = .laeuft ∧ ∃ outcome, after.status c = .beendet outcome)

/-- The representation predicates in the source's invariant table hold at every
    publication. Requires at construction and preservation at update are the
    obligations of the representation, including reason paths. -/
def PublicationInvariantAussage : Prop :=
  ∀ (p : Fragment) platform (run : I.Lauf (p.einheit platform)),
    let E := p.einheit platform
    I.Laeufe E run → Annahme.KlauselnWahr E →
    ∀ (before after : I.Schnitt E run) (c : Kontext) (b : Befehl) (plans : List Plan),
      after.val = before.val + 1 →
      E.system.kopf (run.zeit.zustand before.val) c = some b →
      E.system.ISchritt c (run.zeit.zustand before.val) () plans (run.zeit.zustand after.val) →
      PublishesState (run.zeit.zustand before.val) (run.zeit.zustand after.val) c b →
      ∀ inv ∈ p.klauseln.invariant, inv (run.zeit.zustand after.val)

theorem publicationInvariant : PublicationInvariantAussage := by
  intro p platform run E valid clauses before after c b plans adjacent head step exit
  exact (clauses run valid).2.1 after

/-- At a real publishing step the unit must declare a representation predicate
    and satisfy the same acceptance premises as the preservation theorem. -/
def PublicationInvariantErfuellbarAussage : Prop :=
  ∃ (p : Fragment) (platform : Plattform) (run : I.Lauf (p.einheit platform))
    (before after : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl) (plans : List Plan),
    let E := p.einheit platform
    I.Laeufe E run ∧ Annahme.KlauselnWahr E ∧ p.klauseln.invariant ≠ [] ∧
    after.val = before.val + 1 ∧
    E.system.kopf (run.zeit.zustand before.val) c = some b ∧
    E.system.ISchritt c (run.zeit.zustand before.val) () plans (run.zeit.zustand after.val) ∧
    PublishesState (run.zeit.zustand before.val) (run.zeit.zustand after.val) c b

end Gabbro.Core.Ast.InternalState
