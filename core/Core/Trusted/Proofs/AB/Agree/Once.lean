module

public import Core.Trusted.Proofs.AB.Agree.Simple.SimpleB
public import Core.Trusted.Proofs.AB.OnceCounts
public import Core.Trusted.Proofs.AB.Run.DomainDet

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

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A context of the reading of a run with answer provenance asks each question only when no question
    of the same context to the same question is still unanswered. -/
theorem agree_askOnce {dom : Ctx → Domain} {run : Run} (h : AskProvenance (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    AskOnce (readX dom dR ua run) := by
  intro j c q hj
  obtain ⟨hki, hsi⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hrj : run[j] = .ask c q := by
    revert hsi
    generalize run[j] = r
    intro hsi
    cases r <;> cases hsi
    rfl
  have hcnt := counts_agree (ua := ua) (dR := dR) (c := c) (q := q) (dom := dom) (run := run) hres j (Nat.le_of_lt hki)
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

/-- No context of the reading of a confined run is spawned twice in one start, and context `0` never. -/
theorem agree_spawnOnce {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    (∀ i c d, (readX dom dR ua run).event i ≠ some (.spawn c 0 d)) ∧
    ∀ i j c₁ c₂ c' d₁ d₂, (readX dom dR ua run).event i = some (.spawn c₁ c' d₁) →
      (readX dom dR ua run).event j = some (.spawn c₂ c' d₂) → i ≠ j →
      (readX dom dR ua run).CrashBetween i j ∨ (readX dom dR ua run).CrashBetween j i := by
  refine ⟨fun i c d he => ?_, fun i j c₁ c₂ c' d₁ d₂ hi hj hne => ?_⟩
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

/-- The reading of a confined run that keeps outside clearance forces out a context of a declared device only by
    its bus side, and any other context only by the context that spawned it. -/
theorem agree_spawnsConfined {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run)
    (hoc : Gabbro.Core.Ref.OutsideCleared decl hw (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    SpawnsConfined (readX dom dR ua run) decl.device := by
  obtain ⟨h1, h2⟩ := agree_spawnOnce h hres
  refine ⟨h1, h2, fun j c c' hs shp he => ?_⟩
  obtain ⟨hk, hst⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hr : run[j] = .preempt c c' shp := by
    revert hst
    generalize run[j] = r
    intro hst
    cases r <;> cases hst
    rfl
  have ho := allSteps_at hoc hk
  have hcf := allSteps_at h hk
  rw [hr] at ho hcf
  obtain ⟨-, hbus, -⟩ := ho
  cases hd : decl.device c' with
  | true => exact Or.inl ⟨rfl, hbus.mp hd⟩
  | false =>
    rcases hcf with hcf | hcf
    · obtain ⟨k, d, hkj, hrk, hnk⟩ := spawner_origin dom run c c' hres j (Nat.le_of_lt hk) hcf
      refine Or.inr ⟨rfl, k, d, reading_at_step hrk, hkj, fun m h1 h2 => ⟨fun hm => ?_, fun hm => ?_⟩⟩
      · obtain ⟨hml, hme⟩ := reading_at hm
        exact (hnk m h1 h2).1 (by rw [List.getElem?_eq_getElem hml, readStep_crash_inv hme.symm])
      · obtain ⟨hml, hme⟩ := reading_at hm
        exact (hnk m h1 h2).2 (by rw [List.getElem?_eq_getElem hml, readStep_crashWarm_inv hme.symm])
    · rw [hbus.mpr hcf] at hd
      cases hd

/-- A context B finds started by the program is started on A. -/
theorem startedAt_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} {i : Nat} (h : (readX dom dR ua run).StartedAt c i) (hi : i ≤ run.length) :
    ((State.empty dom dR).after (run.take i)).started c = true := by
  have hres := not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic
  rcases h with h0 | ⟨s, c₀, d, hs, hsi, hnc⟩
  · rw [h0]
    exact started_zero dom run hres i hi
  · obtain ⟨hsl, hsr⟩ := reading_at (hs : (readRun (State.empty dom dR) [] run)[s]? = _)
    have hrs : run[s] = .spawn c₀ c d := by
      revert hsr
      generalize run[s] = st
      intro hsr
      cases st <;> cases hsr
      rfl
    have hst : ((State.empty dom dR).after (run.take (s + 1))).started c = true := by
      rw [after_succ _ run hsl, hrs]
      exact apply_spawn_started _ _ _ _
    rcases started_until hres hst i (by omega) hi with h' | ⟨k, h1, h2, h3⟩
    · exact h'
    · rcases h3 with h3 | h3
      · exact absurd ((crash_reading (dR := dR) (dom := dom)).mp h3) ((hnc k (by omega) h2).1)
      · exact absurd ((crashWarm_reading (dR := dR) (dom := dom)).mp h3) ((hnc k (by omega) h2).2)

end Gabbro.Core.AB
