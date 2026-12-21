module

public import Core.Trusted.Proofs.AB.Agree.Simple.SimpleB
public import Core.Trusted.Proofs.AB.OnceCounts

/-
  A and B agree on asking a question and spawning a context: in a run of A a started context stays started
  until a crash, and A spawns only a context not started, so between two spawns of one context of the
  reading lies a crash; A asks a question only when no question of the same context to the same question
  is still unanswered, so between two asks of one context to one question of the reading lies an answer
  to it or a crash. Context `0` is started at every point, so it is never spawned.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A context of the reading of a run with answer provenance asks each question only when no question
    of the same context to the same question is still unanswered. -/
theorem agree_askOnce {dom : Ctx → Domain} {run : Run} (h : AskProvenance (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    AskOnce (readX dom dR run) := by
  intro j c q hj
  obtain ⟨hki, hsi⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hrj : run[j] = .ask c q := by
    revert hsi
    generalize run[j] = r
    intro hsi
    cases r <;> cases hsi
    rfl
  have hcnt := counts_agree (dR := dR) (c := c) (q := q) (dom := dom) (run := run) hres j hki
  rw [hcnt.1, hcnt.2]
  have hap := allSteps_at h hki
  rw [hrj] at hap
  exact hap

theorem started_zero (dom : Ctx → Domain) (run : Run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ((State.empty dom dR).after (run.take n)).started 0 = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [after_succ _ run (by omega)]
    by_cases hc : run[n] = .crash ∨ run[n] = .crashWarm
    · rcases hc with hc | hc <;> rw [hc] <;> rfl
    · exact apply_started _ (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h))
        (fun snap heq => hres snap (heq ▸ List.getElem_mem (show n < run.length by omega))) (ih (by omega))

theorem spawn_crash {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {i j : Nat}
    {c₁ c₂ c' : Ctx} {d₁ d₂ : Nat} (hi : (readX dom dR run).event i = some (.spawn c₁ c' d₁))
    (hj : (readX dom dR run).event j = some (.spawn c₂ c' d₂)) (hij : i < j) : (readX dom dR run).CrashBetween i j := by
  obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  obtain ⟨hkj, hsj⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hri : run[i] = .spawn c₁ c' d₁ := by
    revert hsi
    generalize run[i] = r
    intro hsi
    cases r <;> cases hsi
    rfl
  have hrj : run[j] = .spawn c₂ c' d₂ := by
    revert hsj
    generalize run[j] = r
    intro hsj
    cases r <;> cases hsj
    rfl
  have hiS : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true := by
    rw [show (readRun (State.empty dom dR) [] run)[i]? = _ from hi]
    rfl
  have hjS : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true := by
    rw [show (readRun (State.empty dom dR) [] run)[j]? = _ from hj]
    rfl
  by_cases hc : ∃ k, i < k ∧ k < j ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm)
  · exact crash_between_of hij hiS hjS hc
  · exfalso
    have hin : ((State.empty dom dR).after (run.take (i + 1))).started c' = true := by
      rw [after_succ _ run hki, hri]
      show (upd _ c' true) c' = true
      unfold upd
      rw [if_pos rfl]
    have hst : ((State.empty dom dR).after (run.take j)).started c' = true := by
      have hgen : ∀ k, i + 1 + k ≤ run.length →
          (∀ m, i + 1 ≤ m → m < i + 1 + k → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm) →
          ((State.empty dom dR).after (run.take (i + 1 + k))).started c' = true := by
        intro k
        induction k with
        | zero => intro _ _; simpa only [Nat.add_zero] using hin
        | succ k ih =>
          intro hk hnc
          rw [← Nat.add_assoc, after_succ _ run (by omega)]
          refine apply_started _ (fun hcr => (hnc (i + 1 + k) (by omega) (by omega)).1 (by
              rw [List.getElem?_eq_getElem (by omega : i + 1 + k < run.length)]; exact congrArg some hcr))
            (fun hcr => (hnc (i + 1 + k) (by omega) (by omega)).2 (by
              rw [List.getElem?_eq_getElem (by omega : i + 1 + k < run.length)]; exact congrArg some hcr))
            (fun snap heq => hres snap (heq ▸ List.getElem_mem (show i + 1 + k < run.length by omega)))
            (ih (by omega) (fun m h1 h2 => hnc m h1 (by omega)))
      have := hgen (j - (i + 1)) (by omega) (fun m h1 h2 => ⟨fun h3 => hc ⟨m, by omega, by omega, Or.inl h3⟩, fun h3 => hc ⟨m, by omega, by omega, Or.inr h3⟩⟩)
      rwa [show i + 1 + (j - (i + 1)) = j by omega] at this
    have hcf := allSteps_at h hkj
    rw [hrj] at hcf
    change ((State.empty dom dR).after (run.take j)).started c' = false at hcf
    rw [hst] at hcf
    cases hcf

/-- No context of the reading of a confined run is spawned twice in one start, and context `0` never. -/
theorem agree_spawnOnce {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    SpawnsConfined (readX dom dR run) (fun _ => false) := by
  refine ⟨fun i c d he => ?_, fun i j c₁ c₂ c' d₁ d₂ hi hj hne => ?_, fun j c c' hs shp he => ?_⟩
  · obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hr : run[i] = .spawn c 0 d := by
      revert hs
      generalize run[i] = r
      intro hs
      cases r <;> cases hs
      rfl
    have hcf := allSteps_at h hk
    rw [hr] at hcf
    change ((State.empty dom dR).after (run.take i)).started 0 = false at hcf
    rw [started_zero dom run hres i (Nat.le_of_lt hk)] at hcf
    cases hcf
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl (spawn_crash h hres hi hj hlt)
    · exact Or.inr (spawn_crash h hres hj hi hlt)
  · obtain ⟨hk, hst⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[j]? = _)
    have hr : run[j] = .preempt c c' shp := by
      revert hst
      generalize run[j] = r
      intro hst
      cases r <;> cases hst
      rfl
    have hcf := allSteps_at h hk
    rw [hr] at hcf
    change ((State.empty dom dR).after (run.take j)).spawner c' = some c at hcf
    obtain ⟨k, d, hkj, hrk, hnk⟩ := spawner_origin dom run c c' hres j (Nat.le_of_lt hk) hcf
    refine ⟨rfl, k, d, reading_at_step hrk, hkj, fun m h1 h2 => ⟨fun hm => ?_, fun hm => ?_⟩⟩
    · obtain ⟨hml, hme⟩ := reading_at hm
      exact (hnk m h1 h2).1 (by rw [List.getElem?_eq_getElem hml, readStep_crash_inv hme.symm])
    · obtain ⟨hml, hme⟩ := reading_at hm
      exact (hnk m h1 h2).2 (by rw [List.getElem?_eq_getElem hml, readStep_crashWarm_inv hme.symm])

/-- The reading of a confined run that keeps outside clearance forces out no context of a declared device. -/
theorem agree_spawnsConfined {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run)
    (hoc : Gabbro.Core.Ref.OutsideCleared decl hw (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    SpawnsConfined (readX dom dR run) decl.device := by
  obtain ⟨h1, h2, h3⟩ := agree_spawnOnce h hres
  refine ⟨h1, h2, fun j c c' hs shp he => ⟨?_, (h3 j c c' hs shp he).2⟩⟩
  obtain ⟨hk, hst⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hr : run[j] = .preempt c c' shp := by
    revert hst
    generalize run[j] = r
    intro hst
    cases r <;> cases hst
    rfl
  have ho := allSteps_at hoc hk
  rw [hr] at ho
  exact ho

end Gabbro.Core.AB
