module

public import Core.Beobachtung.Unentscheidbar.Modell
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

@[expose] public section

namespace Gabbro.Core.Beobachtung.Unentscheidbar

open Ast.Semantik
open Nat.Partrec.Code

/-- Gleiches Laufverhalten zweier Programme: ab dem kanonischen Startrahmen
    halten beide bei jeder Eingabe mit denselben Ausgaben. Dies ist die
    Extensionlität, die der Rice-Satz für Gabbro-Programme verlangt — über
    Maschinenläufe formuliert, nicht über Codes. -/
def GleichVerhalten (s : SimulationsSubstrat) (p₁ p₂ : List Befehl) : Prop :=
  ∀ n a, (HaeltMit p₁ (s.startVon n) a ↔ HaeltMit p₂ (s.startVon n) a)

/-- Rice-Transfer auf Gabbro-Programme: eine Eigenschaft `Q` der
    Befehlsprogramme, die nur vom Laufverhalten abhängt (gleiches Verhalten
    → gleiche Antwort), ist — sobald sie auf dem Bild der Simulation weder
    leer noch voll ist — unentscheidbar. Das Prädikat steht über `ℕ`
    (Programmnummern, per `dekodiere` gelesen). Der Beweis zieht die
    Eigenschaft auf Codes zurück und wendet `rice₂` an; die Zurückführung
    auf Nummern gelingt per Linksinverse wie in der Reduktion. -/
theorem substrat_rice (s : SimulationsSubstrat) (Q : List Befehl → Prop)
    (hext : ∀ p₁ p₂, GleichVerhalten s p₁ p₂ → (Q p₁ ↔ Q p₂))
    (hn : (∃ c, Q (s.programm c)) ∧ (∃ c, ¬ Q (s.programm c))) :
    ¬ ComputablePred (fun i => ∃ p, s.dekodiere i = some p ∧ Q p) := by
  have hbeh : ∀ c₁ c₂, eval c₁ = eval c₂ →
      GleichVerhalten s (s.programm c₁) (s.programm c₂) := by
    intro c₁ c₂ h n a
    rw [← s.treue c₁ n a, ← s.treue c₂ n a, h]
  let C : Set Nat.Partrec.Code := {c | Q (s.programm c)}
  have hCext : ∀ cf cg, eval cf = eval cg → (cf ∈ C ↔ cg ∈ C) :=
    fun c₁ c₂ h => hext _ _ (hbeh c₁ c₂ h)
  have hCode : ¬ ComputablePred (fun c => Q (s.programm c)) := by
    intro hC
    have htri := (ComputablePred.rice₂ C hCext).mp hC
    rcases htri with hE | hU
    · obtain ⟨c, hc⟩ := hn.1
      have hmem : c ∈ C := hc
      rw [hE] at hmem
      exact absurd hmem (Set.notMem_empty c)
    · obtain ⟨c, hc⟩ := hn.2
      apply hc
      have hmem : c ∈ C := by
        rw [hU]
        exact Set.mem_univ c
      exact hmem
  have r2 : (fun c => Q (s.programm c)) ≤₀
      (fun i => ∃ p, s.dekodiere i = some p ∧ Q p) :=
    ⟨_, s.komposition_berechenbar, fun c => by
      show Q (s.programm c) ↔ _
      constructor
      · intro hQ
        exact ⟨s.programm c, s.dekodiere_links _, hQ⟩
      · rintro ⟨p, hp, hQ⟩
        have h2 : some (s.programm c) = some p := by
          rw [← s.dekodiere_links (s.programm c)]
          exact hp
        have hpeq : p = s.programm c := (Option.some_inj.mp h2).symm
        subst hpeq
        exact hQ⟩
  intro hQ
  exact hCode (ComputablePred.computable_of_manyOneReducible r2 hQ)

/-- Die pinnierte Aussage: extensionale, auf dem Simulationsbild nichttriviale
    Programmeigenschaften sind — als Prädikate über Programmnummern —
    unentscheidbar. Insbesondere ist keine nichttriviale semantische
    Eigenschaft eines simulierten Programms vom Checker entscheidbar — sie
    gehört zur Nutzerpflicht (GabbroProve). -/
def RiceAussage : Prop :=
  ∀ s (Q : List Befehl → Prop),
    (∀ p₁ p₂, GleichVerhalten s p₁ p₂ → (Q p₁ ↔ Q p₂)) →
    ((∃ c, Q (s.programm c)) ∧ (∃ c, ¬ Q (s.programm c))) →
    ¬ ComputablePred (fun i => ∃ p, s.dekodiere i = some p ∧ Q p)

/-- The premises of `RiceAussage` hold jointly at a non-degenerate property: halting on
    input zero with output zero depends only on the substrate's halting behaviour, the
    constant-zero code realises it, and minimisation of the constant-one code never does. -/
theorem RiceAussage_erfuellbar (s : SimulationsSubstrat) :
    ∃ Q : List Befehl → Prop,
      (∀ p₁ p₂, GleichVerhalten s p₁ p₂ → (Q p₁ ↔ Q p₂)) ∧
      ((∃ c, Q (s.programm c)) ∧ (∃ c, ¬ Q (s.programm c))) := by
  refine ⟨fun p => HaeltMit p (s.startVon 0) 0, ?_, ?_, ?_⟩
  · intro p₁ p₂ h
    exact h 0 0
  · refine ⟨Nat.Partrec.Code.const 0, ?_⟩
    exact (s.treue (Nat.Partrec.Code.const 0) 0 0).1 (by simp only [Nat.Partrec.Code.eval_const])
  · refine ⟨Nat.Partrec.Code.rfind' (Nat.Partrec.Code.const 1), ?_⟩
    intro h
    have heval : Nat.Partrec.Code.eval (Nat.Partrec.Code.rfind' (Nat.Partrec.Code.const 1)) 0 =
        Part.none := by
      rw [Nat.Partrec.Code.eval]
      unfold Nat.unpaired
      simp only [Nat.unpair_zero, Nat.add_zero, Nat.Partrec.Code.eval_const]
      have hr : Nat.rfind (fun n => (fun m : Nat => decide (m = 0)) <$>
          (Part.some 1 : Part Nat)) = Part.none := by
        apply Part.eq_none_iff.2
        intro k hk
        have hdom : (Nat.rfind (fun n => (fun m : Nat => decide (m = 0)) <$>
            (Part.some 1 : Part Nat))).Dom := hk.fst
        rcases (Nat.rfind_dom).1 hdom with ⟨n, htrue, _⟩
        simp at htrue
      rw [hr]
      simp only [Part.map_none]
    have hsome : Nat.Partrec.Code.eval (Nat.Partrec.Code.rfind' (Nat.Partrec.Code.const 1)) 0 =
        Part.some 0 := (s.treue (Nat.Partrec.Code.rfind' (Nat.Partrec.Code.const 1)) 0 0).2 h
    rw [heval] at hsome
    have hmem : (0 : Nat) ∈ (Part.some 0 : Part Nat) := ⟨trivial, rfl⟩
    exact (Part.eq_none_iff.mp hsome.symm) 0 hmem

end Gabbro.Core.Beobachtung.Unentscheidbar
