module

public import Core.Beobachtung.SchrankenBeweise.KostenEndlichBeweise
public import Core.Beobachtung.SchrankenBeweise.BindungKosten
import Core.Ziel.Korrektheit.Waechter.WaechterVorwaerts

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Every counted tick reaches an instruction of the source program at the
    active frame's position. Its successor frame is the one chosen by that
    instruction, with stack enforcement and the actual memory choice. -/
theorem kostenKopf_imTakt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t : Nat} {s : Zustand} {c : Kontext}
    {spurv : SchrittSpur Zelle Int}
    (cut : ρ.zeit.zustand t = some s) (tick : ρ.zeit.spur t = some (.kontext c (), spurv)) :
    ∃ (after : Zustand) (b : Befehl) (plans : List Plan) (u' : Zustand),
      ρ.zeit.zustand (t + 1) = some after ∧
      (programm u.baum).code[(s.lokal c).pc]? = some b ∧
      (s.lokal c).Aktiv ∧
      (b.form.mitStapelgrenze (schrankenAusDeklaration u.deklaration).stapel).ideal
        c s () plans u' ∧ after.lokal = u'.lokal := by
  have step := ρ.zeit.takt t
  rw [cut, tick] at step
  generalize next : ρ.zeit.zustand (t + 1) = after at step ⊢
  cases step with
  | wartet label _ _ => cases label
  | schritt label step =>
    cases step with
    | schritt step =>
      cases step with
      | kontext _ _ rule effect =>
        cases label
        obtain ⟨b, head, instruction⟩ := rule
        obtain ⟨_, _, _, v, protocol, _, committed⟩ := effect
        refine ⟨_, b, _, _, rfl, kopf_position head,
          Ziel.Korrektheit.WaechterAnalyse.kopf_aktiv head, instruction, ?_⟩
        rw [committed]
        change v.lokal = _
        exact protokoll_lokal protocol
      | antwort _ _ | interrupt _ _ | absturz _ => cases label

/-- The tick cost of a crash-free interval follows from a potential consumed
    by counted ticks and preserved or reduced by all other ticks. The initial
    potential pays for every prefix, with the residual potential left over. -/
theorem FensterOhneAbsturzAussage.kontextkosten_potenzial {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat} {c : Kontext}
    (window : FensterOhneAbsturzAussage P u ρ a b) (budget : Nat → Nat)
    (own : ∀ t, a ≤ t → t < b →
      (∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) → budget (t + 1) + 1 ≤ budget t)
    (other : ∀ t, a ≤ t → t < b →
      (∀ spurv, ρ.zeit.spur t ≠ some (.absturz, spurv)) →
      (¬ ∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) → budget (t + 1) ≤ budget t) :
    ∀ n, a + n ≤ b → Kontextkosten ρ c a n + budget (a + n) ≤ budget a := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Kontextkosten, I.zaehle, Nat.add_zero, Nat.zero_add, Nat.le_refl]
  | succ n ih =>
    intro upper
    have before : a + n < b := by omega
    have inside : a ≤ a + n := Nat.le_add_right _ _
    have spent := ih (Nat.le_of_lt before)
    change Kontextkosten ρ c a (n + 1) + budget (a + (n + 1)) ≤ budget a
    rw [← Nat.add_assoc a n 1]
    by_cases counted : ∃ spurv, ρ.zeit.spur (a + n) = some (.kontext c (), spurv)
    · obtain ⟨spurv, tick⟩ := counted
      rw [kontextkosten_schritt_gleich rfl tick]
      have drop := own (a + n) inside before ⟨spurv, tick⟩
      omega
    · have same : Kontextkosten ρ c a (n + 1) = Kontextkosten ρ c a n := by
        unfold Kontextkosten
        rw [I.zaehle]
        cases event : ρ.zeit.spur (a + n) with
        | none => simp only [event, Bool.false_eq_true, if_false, Nat.add_zero]
        | some label =>
          rcases label with ⟨choice, spurv⟩
          cases choice with
          | kontext d w =>
            cases w
            have different : c ≠ d := fun same => counted ⟨spurv, same ▸ event⟩
            simp only [event, decide_eq_false different, Bool.false_eq_true, if_false, Nat.add_zero]
          | antwort _ | interrupt _ | absturz =>
            simp only [event, Bool.false_eq_true, if_false, Nat.add_zero]
      rw [same]
      exact (Nat.add_le_add_left (other (a + n) inside before (window _ inside before) counted) _).trans spent

end Gabbro.Core.Beobachtung
