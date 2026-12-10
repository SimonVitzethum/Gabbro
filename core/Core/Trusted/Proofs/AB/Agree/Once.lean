module

public import Core.Trusted.Proofs.AB.Agree.Simple

/-
  A and B agree that a question is asked and a context spawned once per start: in a run of A an asked question
  and a started context stay so until a crash, and A asks only a question not asked and spawns only a context
  not started, so between two asks of one question and between two spawns of one context of the reading lies
  a crash. Context `0` is started at every point, so it is never spawned.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

theorem apply_asked_mono (s : State) (r : Step) (hr : r ≠ .crash) {q : Nat} (h : q ∈ s.asked) :
    q ∈ (Step.apply s r).asked := by
  cases r <;> first | exact h | exact List.mem_append_left _ h | exact absurd rfl hr

/-- A property that every step but a crash keeps holds from `a` on while no crash comes. -/
theorem keeps_until_crash (s₀ : State) (run : Run) (P : State → Prop)
    (hP : ∀ s r, r ≠ .crash → P s → P (Step.apply s r)) {a : Nat} (h : P (s₀.after (run.take a))) :
    ∀ k, a + k ≤ run.length → (∀ m, a ≤ m → m < a + k → run[m]? ≠ some .crash) →
      P (s₀.after (run.take (a + k))) := by
  intro k
  induction k with
  | zero => exact fun _ _ => h
  | succ k ih =>
    intro hk hnc
    rw [← Nat.add_assoc, after_succ _ run (by omega)]
    refine hP _ _ (fun hc => hnc (a + k) (by omega) (by omega) ?_) (ih (by omega) fun m h1 h2 => hnc m h1 (by omega))
    rw [List.getElem?_eq_getElem (by omega), hc]

/-- Two events of the reading that some steps of A between them cannot reach without a crash have a crash
    between them. -/
theorem crash_between_of {dom : Ctx → Domain} {run : Run} {i j : Nat} (hij : i < j)
    (hi : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true)
    (hj : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true)
    (hc : ∃ k, i < k ∧ k < j ∧ run[k]? = some .crash) : (readX dom dR run).CrashBetween i j := by
  obtain ⟨k, h1, h2, h3⟩ := hc
  obtain ⟨hk, hrk⟩ := List.getElem?_eq_some_iff.mp h3
  have hk3 : (readRun (State.empty dom dR) [] run)[k]? = some .crash := by
    rw [readRun_get _ run k hk, hrk]
    rfl
  exact ⟨k, hk3, hb_to_crash h1 hi hk3, hb_from_crash h2 hk3 hj⟩

theorem ask_crash {dom : Ctx → Domain} {run : Run} (h : AskProvenance (State.empty dom dR) run) {i j : Nat}
    {c c' : Ctx} {q : Nat} (hi : (readX dom dR run).event i = some (.ask c q))
    (hj : (readX dom dR run).event j = some (.ask c' q)) (hij : i < j) : (readX dom dR run).CrashBetween i j := by
  obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  obtain ⟨hkj, hsj⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hri : run[i] = .ask c q := by
    revert hsi
    generalize run[i] = r
    intro hsi
    cases r <;> cases hsi
    rfl
  have hrj : run[j] = .ask c' q := by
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
    have hin : q ∈ ((State.empty dom dR).after (run.take (i + 1))).asked := by
      rw [after_succ _ run hki, hri]
      exact List.mem_append_right _ (List.mem_singleton_self q)
    have hst := keeps_until_crash _ run (fun s => q ∈ s.asked) (fun s r hr h => apply_asked_mono s r hr h) hin
      (j - (i + 1)) (by omega) (fun m h1 h2 h3 => hc ⟨m, by omega, by omega, h3⟩)
    rw [show i + 1 + (j - (i + 1)) = j by omega] at hst
    have hap := allSteps_at h hkj
    rw [hrj] at hap
    exact hap hst

/-- Every question of the reading of a run that asks each question once per start is asked once per
    start. -/
theorem agree_askOnce {dom : Ctx → Domain} {run : Run} (h : AskProvenance (State.empty dom dR) run) :
    AskOnce (readX dom dR run) := by
  intro i j c c' q hi hj hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact Or.inl (ask_crash h hi hj hlt)
  · exact Or.inr (ask_crash h hj hi hlt)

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
  refine ⟨fun i c d he => ?_, fun i j c₁ c₂ c' d₁ d₂ hi hj hne => ?_, fun j c c' hs he => ?_⟩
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
    have hr : run[j] = .preempt c c' := by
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
  refine ⟨h1, h2, fun j c c' hs he => ⟨?_, (h3 j c c' hs he).2⟩⟩
  obtain ⟨hk, hst⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hr : run[j] = .preempt c c' := by
    revert hst
    generalize run[j] = r
    intro hst
    cases r <;> cases hst
    rfl
  have ho := allSteps_at hoc hk
  rw [hr] at ho
  exact ho

end Gabbro.Core.AB
