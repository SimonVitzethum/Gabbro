module

public import Core.Trusted.Proofs.AB.Agree.Simple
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
theorem agree_askOnce {dom : Ctx → Domain} {run : Run} (h : AskProvenance (State.empty dom dR) run) :
    AskOnce (readX dom dR run) := by
  intro j c q hj
  obtain ⟨hki, hsi⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hrj : run[j] = .ask c q := by
    revert hsi
    generalize run[j] = r
    intro hsi
    cases r <;> cases hsi
    rfl
  have hcnt := counts_agree (dR := dR) (c := c) (q := q) (dom := dom) (run := run) j hki
  rw [hcnt.1, hcnt.2]
  have hap := allSteps_at h hki
  rw [hrj] at hap
  exact hap

theorem started_zero (dom : Ctx → Domain) (run : Run) :
    ∀ n, n ≤ run.length → ((State.empty dom dR).after (run.take n)).started 0 = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [after_succ _ run (by omega)]
    by_cases hc : run[n] = .crash
    · rw [hc]
      rfl
    · exact apply_started _ hc (ih (by omega))

theorem spawn_crash {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run) {i j : Nat}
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
  by_cases hc : ∃ k, i < k ∧ k < j ∧ run[k]? = some .crash
  · exact crash_between_of hij hiS hjS hc
  · exfalso
    have hin : ((State.empty dom dR).after (run.take (i + 1))).started c' = true := by
      rw [after_succ _ run hki, hri]
      show (upd _ c' true) c' = true
      unfold upd
      rw [if_pos rfl]
    have hst := keeps_until_crash _ run (fun s => s.started c' = true) (fun s r hr h => apply_started r hr h) hin
      (j - (i + 1)) (by omega) (fun m h1 h2 h3 => hc ⟨m, by omega, by omega, h3⟩)
    rw [show i + 1 + (j - (i + 1)) = j by omega] at hst
    have hcf := allSteps_at h hkj
    rw [hrj] at hcf
    change ((State.empty dom dR).after (run.take j)).started c' = false at hcf
    rw [hst] at hcf
    cases hcf

/-- No context of the reading of a confined run is spawned twice in one start, and context `0` never. -/
theorem agree_spawnOnce {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run) :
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
    rw [started_zero dom run i (Nat.le_of_lt hk)] at hcf
    cases hcf
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl (spawn_crash h hi hj hlt)
    · exact Or.inr (spawn_crash h hj hi hlt)
  · obtain ⟨hk, hst⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[j]? = _)
    have hr : run[j] = .preempt c c' hs shp := by
      revert hst
      generalize run[j] = r
      intro hst
      cases r <;> cases hst
      rfl
    have hcf := allSteps_at h hk
    rw [hr] at hcf
    change ((State.empty dom dR).after (run.take j)).spawner c' = some c at hcf
    obtain ⟨k, d, hkj, hrk, hnk⟩ := spawner_origin dom run c c' j (Nat.le_of_lt hk) hcf
    refine ⟨rfl, k, d, reading_at_step hrk, hkj, fun m h1 h2 hm => ?_⟩
    obtain ⟨hml, hme⟩ := reading_at hm
    exact hnk m h1 h2 (by rw [List.getElem?_eq_getElem hml, readStep_crash_inv hme.symm])

/-- The reading of a confined run that keeps outside clearance forces out no context of a declared device. -/
theorem agree_spawnsConfined {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run)
    (hoc : Gabbro.Core.Ref.OutsideCleared decl hw (State.empty dom dR) run) :
    SpawnsConfined (readX dom dR run) decl.device := by
  obtain ⟨h1, h2, h3⟩ := agree_spawnOnce h
  refine ⟨h1, h2, fun j c c' hs shp he => ⟨?_, (h3 j c c' hs shp he).2⟩⟩
  obtain ⟨hk, hst⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hr : run[j] = .preempt c c' hs shp := by
    revert hst
    generalize run[j] = r
    intro hst
    cases r <;> cases hst
    rfl
  have ho := allSteps_at hoc hk
  rw [hr] at ho
  exact ho

end Gabbro.Core.AB
