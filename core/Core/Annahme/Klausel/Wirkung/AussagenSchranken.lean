module

public import Core.Annahme.Klausel.Wirkung.AussagenAufruf

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- The checker decides the static call bound from the elaborated body: the
    one-level call cost within the declared steps. -/
theorem pruefeCost_schranke (p : Programm9) (f : Identifier) (v : vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefeCost p f = true) :
    kostenEinfach p.code f + 1 ≤ v.cost := by
  simp only [pruefeCost, hvertrag, Bool.and_eq_true] at hok
  obtain ⟨⟨-, -⟩, hkosten⟩ := hok
  exact decide_eq_true_eq.mp hkosten

/-- The checker decides the entry budget from the entry depth and regions:
    the two additional frames of the one call level fit the limit. -/
theorem pruefeLimit_schranke (p : Programm9) (f : Identifier) (tiefe regionen : Nat)
    (v : vertrag9) (hvertrag : vertragVon p f = some v)
    (hok : pruefeLimit p f tiefe regionen = true) :
    tiefe + regionen + 2 ≤ v.limit := by
  simp only [pruefeLimit, hvertrag, Bool.and_eq_true] at hok
  obtain ⟨-, hlim⟩ := hok
  exact decide_eq_true_eq.mp hlim

/-- The `cost` leg reading: every call of `f` entered between `t₀` and
    `t₀ + 1` and left between `t₁` and `t₁ + 1` takes at most `c` steps.
    Pinned for the future `boundsMet` leg: the report is the steps taken by
    the call, and it meets the bound. The run induction that carries whole
    calls from the preservation invariant is open work, so this stays a
    pinned statement with a proved checker reading (`pruefeCost_schranke`)
    and joint satisfiability below. -/
def CostCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : vertrag9),
    vertragVon p f = some v →
    pruefeCost p f = true →
    q.code = p.code →
    ∀ (t₀ t₁ : Nat) (c : Kontext) (s₀ s₀' s₁ s₁' : Zustand),
      ρ.zeit.zustand t₀ = some s₀ →
      ρ.zeit.zustand (t₀ + 1) = some s₀' →
      ρ.zeit.zustand t₁ = some s₁ →
      ρ.zeit.zustand (t₁ + 1) = some s₁' →
      RufEintritt s₀ s₀' c f →
      RufAustritt s₁ s₁' c f →
      t₀ < t₁ →
      t₁ - t₀ ≤ v.cost

def costVertrag : Vertrag9 :=
  ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩

def costZeug : Programm9 :=
  ⟨zeugCode, [(zeugF, costVertrag)]⟩

def CostErfuellbarAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier) (v : vertrag9),
    vertragVon p f = some v ∧ pruefeCost p f = true

theorem cost_erfuellbar : CostErfuellbarAussage :=
  ⟨costZeug, zeugF, costVertrag, rfl, rfl⟩

def CostAbgelehntAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier), pruefeCost p f = false

theorem cost_abgelehnt : CostAbgelehntAussage :=
  ⟨⟨zeugCode, [(zeugF, ⟨[0, 1], [], none, 1, 2, ["return", "abort"], [], "code", [.x86_64])]⟩⟩,
    zeugF, rfl⟩

/-- The `limit` leg reading: in every state of a call of `f`, the memory
    held for the call (stack with the arrived regions) stays within `m`.
    Pinned for the future `budgetsMet` leg: the report is the held memory,
    and it meets the bound. The run induction is open work, as for `cost`. -/
def LimitCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : vertrag9),
    vertragVon p f = some v →
    q.code = p.code →
    ∀ (tiefe regionen : Nat),
      pruefeLimit p f tiefe regionen = true →
      ∀ (t₀ : Nat) (c : Kontext) (s₀ s₀' : Zustand),
        ρ.zeit.zustand t₀ = some s₀ →
        ρ.zeit.zustand (t₀ + 1) = some s₀' →
        RufEintritt s₀ s₀' c f →
        ∀ (t : Nat) (s : Zustand),
          t₀ ≤ t →
          ρ.zeit.zustand t = some s →
          (s.lokal c).funktion = some f →
          SpeicherMass s c ≤ v.limit

def limitVertrag : Vertrag9 :=
  ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩

def limitZeug : Programm9 :=
  ⟨zeugCode, [(zeugF, limitVertrag)]⟩

def LimitErfuellbarAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier) (v : vertrag9) (tiefe regionen : Nat),
    vertragVon p f = some v ∧ pruefeLimit p f tiefe regionen = true

theorem limit_erfuellbar : LimitErfuellbarAussage :=
  ⟨limitZeug, zeugF, limitVertrag, 0, 0, rfl, rfl⟩

def LimitAbgelehntAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier), pruefeLimit p f 0 0 = false

theorem limit_abgelehnt : LimitAbgelehntAussage :=
  ⟨⟨zeugCode, [(zeugF, ⟨[0, 1], [], none, 2, 1, ["return", "abort"], [], "code", [.x86_64])]⟩⟩,
    zeugF, rfl⟩

end Gabbro.Core.Annahme.Klausel.Wirkung
