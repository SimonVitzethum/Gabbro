module

public import Core.Linken.Chirurgie.Ruhig

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- Run surgery for a finite private segment of a whole run. The hypotheses collect what entry
    surgery supplies: at each of the `n` whole ticks `i₀ + j` the acting context `c` executes a
    private instruction that is the head of module `m` at the relocated state, the whole's successor
    state is that instruction's frame-only machine transfer, and the hardware offers the core step.
    The constructed run starts at the relocated entry state, takes the projected private steps and
    then pauses on quiet hardware; its cut `n` is the relocated state the guard use was read at. -/
theorem Zeitlauf.aus_privatemSegment
    (plan : Bauplan) (m : Modul) (off : Nat) (frag : Fragment)
    (c : Kontext) (i₀ n : Nat)
    (ρ : I.Lauf (frag.einheit plan.plattform))
    (hcmd : ∀ j < n, ∃ b : Befehl,
      b.Privat ∧
      kopf m.fragment.code (zustandImModul off c (ρ.zeit.zustand (i₀ + j))) c = some b ∧
      off ≤ ((ρ.zeit.zustand (i₀ + j)).lokal c).pc ∧
      ρ.zeit.zustand (i₀ + j + 1) =
        b.maschinennach j c (ρ.zeit.zustand (i₀ + j)) (b.nach c (ρ.zeit.zustand (i₀ + j))) ∧
      (ρ.hw.angebot (i₀ + j)).crash = false ∧
      KannSchreiten ρ.hw (i₀ + j) c (ρ.zeit.zustand (i₀ + j)))
    (hn : 0 < n) :
    ∃ (hw : HwLauf) (ρm : Zeitlauf (I.Schritt (m.fragment.einheit plan.plattform).einrichtung
      (m.fragment.einheit plan.plattform).system (m.fragment.einheit plan.plattform).katalog hw)),
      ρm.zustand 0 = zustandImModul off c (ρ.zeit.zustand i₀) ∧
      ∃ tm : ρm.Schnitt, tm.val = n ∧
        ρm.zustand tm.val = zustandImModul off c (ρ.zeit.zustand (i₀ + n)) := by
  let E := m.fragment.einheit plan.plattform
  let hwM : HwLauf :=
    { angebot := fun j => if j < n then ρ.hw.angebot (i₀ + j) else ruhigeGelegenheit,
      politik := ρ.hw.politik,
      iommuGelegenheit := fun j => if j < n then ρ.hw.iommuGelegenheit (i₀ + j) else false }
  let sM (j : Nat) : Zustand :=
    zustandImModul off c (ρ.zeit.zustand (min (i₀ + j) (i₀ + n)))
  let spM (j : Nat) : Option (SchrittWahl PUnit × SchrittSpur Zelle Int) :=
    if j < n then some (.kontext c (), ⟨[], []⟩) else none
  let ρm : Zeitlauf (I.Schritt E.einrichtung E.system E.katalog hwM) :=
    { zustand := sM
      spur := spM
      takt := fun j => by
        by_cases hj : j < n
        · obtain ⟨b, hbpriv, hhead, hpc, hpost, hcrash, hbereit⟩ := hcmd j hj
          have hmin : min (i₀ + j) (i₀ + n) = i₀ + j :=
            Nat.min_eq_left (Nat.add_le_add_left (Nat.le_of_lt hj) i₀)
          have hmin1 : min (i₀ + (j + 1)) (i₀ + n) = i₀ + (j + 1) :=
            Nat.min_eq_left (Nat.add_le_add_left (Nat.succ_le_of_lt hj) i₀)
          have hpost' : ρ.zeit.zustand (i₀ + (j + 1)) =
              b.maschinennach j c (ρ.zeit.zustand (i₀ + j)) (b.nach c (ρ.zeit.zustand (i₀ + j))) := by
            rw [← Nat.add_assoc]
            exact hpost
          have hwj : hwM.angebot j = ρ.hw.angebot (i₀ + j) := by
            simp only [hwM, hj, ↓reduceIte]
          have hspur : spM j = some (.kontext c (), (⟨[], []⟩ : SchrittSpur Zelle Int)) := by
            simp only [spM, hj, ↓reduceIte]
          rw [hspur]
          refine Takt.schritt rfl ?_
          change I.Schritt E.einrichtung E.system E.katalog hwM j
            (zustandImModul off c (ρ.zeit.zustand (min (i₀ + j) (i₀ + n))))
            (.kontext c (), (⟨[], []⟩ : SchrittSpur Zelle Int))
            (zustandImModul off c (ρ.zeit.zustand (min (i₀ + (j + 1)) (i₀ + n))))
          rw [hmin, hmin1, hpost']
          refine I.Schritt.kontext_projiziert plan m off hwM j c
            (ρ.zeit.zustand (i₀ + j)) b hbpriv hpc hhead ?_ ?_
          · rw [hwj]
            exact hcrash
          · unfold KannSchreiten at hbereit ⊢
            simp only [HwLauf.gelegenheit] at hbereit ⊢
            rw [hwj]
            exact hbereit
        · have hnle : n ≤ j := Nat.le_of_not_gt hj
          have hmin : min (i₀ + j) (i₀ + n) = i₀ + n :=
            Nat.min_eq_right (Nat.add_le_add_left hnle i₀)
          have hmin1 : min (i₀ + (j + 1)) (i₀ + n) = i₀ + n :=
            Nat.min_eq_right (Nat.add_le_add_left (Nat.le_trans hnle (Nat.le_succ j)) i₀)
          have hwj : hwM.angebot j = ruhigeGelegenheit := by
            simp only [hwM, hj, ↓reduceIte]
          have hiommuj : hwM.iommuGelegenheit j = false := by
            simp only [hwM, hj, ↓reduceIte]
          have hspur : spM j = none := by
            simp only [spM, hj, ↓reduceIte]
          rw [hspur]
          refine Takt.wartet rfl ?_ ?_
          · change zustandImModul off c (ρ.zeit.zustand (min (i₀ + (j + 1)) (i₀ + n))) =
              zustandImModul off c (ρ.zeit.zustand (min (i₀ + j) (i₀ + n)))
            rw [hmin, hmin1]
          · change KeinSchritt (I.Schritt E.einrichtung E.system E.katalog hwM) j
              (zustandImModul off c (ρ.zeit.zustand (min (i₀ + j) (i₀ + n))))
            rw [hmin]
            exact keinSchritt_ruhig E.einrichtung E.system E.katalog hwM j _ hwj hiommuj }
  refine ⟨hwM, ρm, ?_, ?_⟩
  · change sM 0 = zustandImModul off c (ρ.zeit.zustand i₀)
    dsimp only [sM]
    rw [Nat.add_zero, Nat.min_eq_left (Nat.le_add_right i₀ n)]
  · have hpred : n - 1 < n := by omega
    have hspurn : spM (n - 1) = some (.kontext c (), (⟨[], []⟩ : SchrittSpur Zelle Int)) := by
      simp only [spM, hpred, ↓reduceIte]
    refine ⟨⟨n, Or.inr ⟨n - 1, (.kontext c (), (⟨[], []⟩ : SchrittSpur Zelle Int)),
      by omega, hspurn⟩⟩, rfl, ?_⟩
    change sM n = zustandImModul off c (ρ.zeit.zustand (i₀ + n))
    dsimp only [sM]
    rw [Nat.min_self]

end Gabbro.Core.Linken
