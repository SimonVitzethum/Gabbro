/-
  File:      core/Core/Beobachtung/Fluss/Beschriftung/Offen/Teile/FadenSichtTransport.lean
  Subject:   THE SOURCE-VIEW TRANSPORT OF LIFECYCLE STATEMENTS. A fragment's source labelling leaves
             temporaries public, so equal source views give equal temporaries; two form steps of one
             lifecycle instruction from public-equal source states stay public-equal with equal plan
             and output views. These are the step-level facts a run-level comparison would lift.
-/
module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.Teile.FadenZaehlerInvariante
public import Core.Beobachtung.Fluss.Beweise.ZugriffSchritt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Befehl Zustand Plan Rahmen)

/-- A fragment's source labelling declares no temporary secret, so the source view keeps every
    temporary: equal source views give equal temporaries. -/
theorem quellSicht_temp_gleich {p : Fragment} {r₁ r₂ : Rahmen}
    (h : p.rahmenSicht p.quellBeschriftung r₁ = p.rahmenSicht p.quellBeschriftung r₂) :
    r₁.temp = r₂.temp := by
  have ht := congrArg Rahmen.temp h
  simpa only [Fragment.rahmenSicht, Rahmen.sicht, Fragment.quellBeschriftung,
    Ast.Semantik.oeffentlich_leer, if_true] using ht

/-- Two form steps of one lifecycle instruction from public-equal source states end in public-equal
    states with equal plan and output views. The unit labels its control public, so this is the
    deterministic clause of `RegelFluss`. -/
theorem fadenSchrittNI (p : Fragment) (platform : Plattform) (z : Ast.Semantik.Fadenform)
    (fluss : RegelFluss (p.einheit platform) (Befehl.faden z)) :
    ∀ {c : Kontext} {v₁ w₁ p₁ u₁ v₂ w₂ p₂ u₂},
      QuellzustandGleich (p.einheit platform) v₁ v₂ →
      FormSchritt (p.einheit platform) (Befehl.faden z) c v₁ w₁ p₁ u₁ →
      FormSchritt (p.einheit platform) (Befehl.faden z) c v₂ w₂ p₂ u₂ →
      QuellzustandGleich (p.einheit platform) u₁ u₂ ∧
        PlanSicht (p.einheit platform) p₁ = PlanSicht (p.einheit platform) p₂ ∧
          AusgabeSicht (p.einheit platform) c v₁ u₁ = AusgabeSicht (p.einheit platform) c v₂ u₂ := by
  intro c v₁ w₁ p₁ u₁ v₂ w₂ p₂ u₂ gleich s₁ s₂
  unfold RegelFluss at fluss
  have pub : oeffentlich ((p.einheit platform).fluss.kontrolle (Befehl.faden z)) = true := by
    simp only [Fragment.einheit, Fragment.flussdaten, Flussdaten.kontrolle,
      Ast.Semantik.oeffentlich_leer]
  exact fluss.2 pub c v₁ w₁ p₁ u₁ v₂ w₂ p₂ u₂ gleich s₁ s₂

end Gabbro.Core.Beobachtung
