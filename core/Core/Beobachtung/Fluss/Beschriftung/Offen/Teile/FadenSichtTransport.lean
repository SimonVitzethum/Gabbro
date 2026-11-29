/-
  File:      core/Core/Beobachtung/Fluss/Beschriftung/Offen/Teile/FadenSichtTransport.lean
  Subject:   THE SOURCE-VIEW TRANSPORT OF LIFECYCLE OPERANDS. A fragment's source labelling leaves
             temporaries public, so equal source views give equal lifecycle operands; two form steps
             of one lifecycle instruction from public-equal source states stay public-equal with equal
             plan and output views. These are the step-level facts the run-level comparison lifts.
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

/-- A lifecycle operand reads only the frame's program counter and the fields its source view keeps,
    so equal source views give equal operands. -/
theorem fadenOperand_gleich {p : Fragment} {z : Ast.Semantik.Fadenform} {r₁ r₂ : Rahmen}
    (h : p.rahmenSicht p.quellBeschriftung r₁ = p.rahmenSicht p.quellBeschriftung r₂) :
    z.operand r₁ = z.operand r₂ := by
  have ht := quellSicht_temp_gleich (p := p) h
  have hg := congrArg Rahmen.globale h
  have hf := congrArg Rahmen.funktionen h
  have hpl := congrArg Rahmen.platform h
  have he := congrArg Rahmen.environment h
  have ha := congrArg Rahmen.arrivalRegions h
  have haus := congrArg Rahmen.ausgaben h
  have hganz : r₁.ganz = r₂.ganz := by
    funext slot
    simp only [Rahmen.ganz, Rahmen.zahl, ht]
  have hfadennr : r₁.fadennr = r₂.fadennr := by
    funext slot
    simp only [Rahmen.fadennr, hganz]
  have hrg : r₁.regionsgriff = r₂.regionsgriff := by
    funext slot
    simp only [Rahmen.regionsgriff, ht]
  have hanf (e : Nat) : r₁.kindRahmen e = r₂.kindRahmen e := by
    cases r₁ with
    | mk pc₁ temp₁ lok₁ ret₁ stop₁ zaeh₁ ober₁ glob₁ funkt₁ fort₁ funk₁ mass₁ arr₁ plat₁ env₁ ausg₁ =>
      cases r₂ with
      | mk pc₂ temp₂ lok₂ ret₂ stop₂ zaeh₂ ober₂ glob₂ funkt₂ fort₂ funk₂ mass₂ arr₂ plat₂ env₂ ausg₂ =>
        simp only [Fragment.rahmenSicht, Rahmen.kindRahmen] at ht hg hf hpl he ha haus ⊢
        subst_vars
        rfl
  cases z with
  | starte ziel eintritt typ uebergabe =>
      simp only [Ast.Semantik.Fadenform.operand, hrg, hanf]
  | beende quelle =>
      simp only [Ast.Semantik.Fadenform.operand, hganz]
  | verbinde ziel kind typ =>
      simp only [Ast.Semantik.Fadenform.operand, hfadennr]
  | wechsle kern kind =>
      simp only [Ast.Semantik.Fadenform.operand, hfadennr]
  | kernStart kern kind =>
      simp only [Ast.Semantik.Fadenform.operand, hfadennr]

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
