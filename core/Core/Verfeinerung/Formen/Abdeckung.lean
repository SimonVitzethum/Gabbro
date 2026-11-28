module

public import Core.Verfeinerung.Formen.Familie

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Annahme Katalog

/-- Every instruction obtains its simulation obligation from the theorem of its class. -/
theorem sim_formen (p : Fragment) (platform : Plattform)
    (grenzen : Beobachtung.Schrankendaten Nat Rahmen := .leer) :
    ∀ b, I.RegelSimulation (p.einheit platform grenzen) b :=
  fun b => b.simulation p platform grenzen

theorem Fragment.simBasis (p : Fragment) (platform : Plattform)
    (grenzen : Beobachtung.Schrankendaten Nat Rahmen := .leer) :
    I.SimBasisPflichten (p.einheit platform grenzen) := by
  apply I.SimBasisPflichten.aus_gleichen_regeln rfl
  · exact fun _ _ hardware zul => p.laden_ideal platform grenzen hardware zul
  · exact fun _ _ _ _ _ _ rule => rule
  · intro b c s w stepPlan u rule
    exact (klassenSim b.klasse Befehl (p.einheit platform grenzen) b
      (b.form.mitStapelgrenze grenzen.stapel) rfl ⟨rfl, rfl, rfl⟩ rfl rfl).2 c s u w stepPlan rule

/-- Connect the form packets to the ordinary elaboration and run interfaces. -/
theorem sim_elaborierter_lauf
    {platform : Plattform} {category : Category} {tree : category.Tree} {E : Einheit}
    (elaboriert : Elaboriert platform tree E) (akzeptiert : Akzeptiert E)
    {h : Katalog.Umgebung} {ρ : Maschine.Lauf E} (lauf : Maschine.Laeufe E h ρ) :
    ∃ η : I.Lauf E, I.Laeufe E η ∧ I.Sim E ρ η := by
  have same := elab_vollstaendig elaboriert
  subst E
  exact I.sim_akzeptierter_lauf akzeptiert (fun _ => (fragment category tree).simBasis platform)
    (fun _ => sim_formen _ platform) lauf rfl

end Gabbro.Core.Ast.Semantik
