module

public import Core.Trusted.Proofs.Runs.SecrecyIsolated
public import Core.Trusted.Proofs.Axiomatic.SecrecySatisfiableB
import Mathlib.Tactic.IntervalCases

/-
  The isolated counterpart of `SecrecySatisfiableB` and `SecrecySatisfiableC`: over the ten prefixes of
  `SecrecyIsolated` (secret context in domain `1`, observer at level `0` in domain `0`, every domain
  time-partitioned), the enabled-change lists carry the wall times (`96` at the end in both runs),
  timed inputs and observations are empty, and extensions match prefix by prefix.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- No context can act after the empty prefix, over the ten prefixes. -/
def isoEnF : Ctx → Prop := fun c => EnabledB isoE (isoSecExec 0) c

/-- Context `0` can act, and no other. -/
def isoEnT : Ctx → Prop := fun c => c = 0

/-- The enabled set changes: context `0` can act after an interior prefix, and after none it cannot. -/
theorem isoEnT_ne_isoEnF : isoEnT ≠ isoEnF := by
  intro h
  have ht : isoEnT 0 := rfl
  have hf : isoEnF 0 := (Iff.of_eq (congrFun h 0)).mp ht
  exact Nat.lt_irrefl 0 (enabledB_isoSecExec.mp hf).1.1

/-- The entry function at prefix `0` of a secret prefix is `isoEnF`. -/
theorem isoEnEntry_sec_zero (k : Nat) :
    (fun c => (fun _ => false) c = false ∧ EnabledB isoE ((isoSecExec k).truncate 0) c) = isoEnF :=
  funext fun c => propext ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- The entry function at an interior prefix of a secret prefix is `isoEnT`. -/
theorem isoEnEntry_sec_mid {t k : Nat} (h0 : 0 < t) (h5 : t < 5) :
    (fun c => (fun _ => false) c = false ∧ EnabledB isoE ((isoSecExec k).truncate t) c) = isoEnT :=
  funext fun c => propext ⟨fun h => (enabledB_isoSecExec.mp h.2).2,
    fun h => ⟨rfl, enabledB_isoSecExec.mpr ⟨⟨h0, h5⟩, h⟩⟩⟩

/-- The entry function at prefix `5` of a secret prefix is `isoEnF`: no sixth prefix is offered. -/
theorem isoEnEntry_sec_top (k : Nat) :
    (fun c => (fun _ => false) c = false ∧ EnabledB isoE ((isoSecExec k).truncate 5) c) = isoEnF :=
  funext fun c => propext ⟨fun h => (Nat.lt_irrefl 5 (enabledB_isoSecExec.mp h.2).1.2).elim,
    fun h => (Nat.lt_irrefl 0 (enabledB_isoSecExec.mp h).1.1).elim⟩

/-- The entry function at prefix `0` of a zeroed prefix is `isoEnF`. -/
theorem isoEnEntry_zero_zero (k : Nat) :
    (fun c => (fun _ => false) c = false ∧ EnabledB isoE ((isoZeroExec k).truncate 0) c) = isoEnF :=
  funext fun c => propext ⟨fun h => (Nat.lt_irrefl 0 (enabledB_isoZeroExec.mp h.2).1.1).elim,
    fun h => (Nat.lt_irrefl 0 (enabledB_isoSecExec.mp h).1.1).elim⟩

/-- The entry function at an interior prefix of a zeroed prefix is `isoEnT`. -/
theorem isoEnEntry_zero_mid {t k : Nat} (h0 : 0 < t) (h3 : t < 3) :
    (fun c => (fun _ => false) c = false ∧ EnabledB isoE ((isoZeroExec k).truncate t) c) = isoEnT :=
  funext fun c => propext ⟨fun h => (enabledB_isoZeroExec.mp h.2).2,
    fun h => ⟨rfl, enabledB_isoZeroExec.mpr ⟨⟨h0, h3⟩, h⟩⟩⟩

/-- The entry function at prefix `3` of a zeroed prefix is `isoEnF`: no fourth prefix is offered. -/
theorem isoEnEntry_zero_top (k : Nat) :
    (fun c => (fun _ => false) c = false ∧ EnabledB isoE ((isoZeroExec k).truncate 3) c) = isoEnF :=
  funext fun c => propext ⟨fun h => (Nat.lt_irrefl 3 (enabledB_isoZeroExec.mp h.2).1.2).elim,
    fun h => (Nat.lt_irrefl 0 (enabledB_isoSecExec.mp h).1.1).elim⟩

/-- The observer time of every isolated prefix is its wall time. -/
theorem obsTime_isoE {x : Execution} (hx : isoE x) (j : Nat) (hj : j ≤ 5) :
    x.obsTime secWall (fun _ => true) (fun d => d) 0 j = secWall (x.timelineBefore j) :=
  rfl

/-- The change list of the empty secret prefix. -/
theorem enabledChangesB_isoSecExec_zero :
    (isoSecExec 0).enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 = [(isoEnF, 0)] := by
  show changesB ((List.range (0 + 1)).map _) = [(isoEnF, 0)]
  rw [changesB_map_range_const_le _ (fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    exact isoEnEntry_sec_zero 0)]
  rw [obsTime_isoE (isoSecExec_mem 0 (by omega)) 0 (by omega)]
  show [(isoEnF, 0)] = [(isoEnF, 0)]
  rfl

/-- The change list of an interior secret prefix: the enabled set is constant throughout. -/
theorem enabledChangesB_isoSecExec_mid {j : Nat} (h0 : 1 ≤ j) (h4 : j ≤ 4) :
    (isoSecExec j).enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 = [(isoEnF, 0), (isoEnT, 0)] := by
  show changesB ((List.range (j + 1)).map _) = [(isoEnF, 0), (isoEnT, 0)]
  rw [changesB_range_mid h0 (isoEnEntry_sec_zero j)
    (fun t ht1 ht2 => isoEnEntry_sec_mid ht1 (by have ht2' : t ≤ j := ht2; omega)) isoEnT_ne_isoEnF]
  rw [obsTime_isoE (isoSecExec_mem j (by omega)) 0 (by omega), obsTime_isoE (isoSecExec_mem j (by omega)) 1 (by omega)]
  show [(isoEnF, 0), (isoEnT, 0)] = [(isoEnF, 0), (isoEnT, 0)]
  rfl

/-- The change list of the longest secret prefix: at its end no further prefix is offered, at
    wall time `96`. -/
theorem enabledChangesB_isoSecExec_top :
    (isoSecExec 5).enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 = [(isoEnF, 0), (isoEnT, 0), (isoEnF, 96)] := by
  show changesB ((List.range (5 + 1)).map _) = [(isoEnF, 0), (isoEnT, 0), (isoEnF, 96)]
  rw [changesB_range_top (by omega : (2 : Nat) ≤ 5) (isoEnEntry_sec_zero 5)
    (fun t ht1 ht2 => isoEnEntry_sec_mid ht1 (by omega)) (isoEnEntry_sec_top 5) isoEnT_ne_isoEnF]
  rw [obsTime_isoE (isoSecExec_mem 5 (by omega)) 0 (by omega), obsTime_isoE (isoSecExec_mem 5 (by omega)) 1 (by omega),
    obsTime_isoE (isoSecExec_mem 5 (by omega)) 5 (by omega)]
  show [(isoEnF, 0), (isoEnT, 0), (isoEnF, 96)] = [(isoEnF, 0), (isoEnT, 0), (isoEnF, 96)]
  rfl

/-- The change list of the empty zeroed prefix. -/
theorem enabledChangesB_isoZeroExec_zero :
    (isoZeroExec 0).enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 = [(isoEnF, 0)] := by
  show changesB ((List.range (0 + 1)).map _) = [(isoEnF, 0)]
  rw [changesB_map_range_const_le _ (fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    exact isoEnEntry_zero_zero 0)]
  rw [obsTime_isoE (isoZeroExec_mem 0 (by omega)) 0 (by omega)]
  show [(isoEnF, 0)] = [(isoEnF, 0)]
  rfl

/-- The change list of an interior zeroed prefix. -/
theorem enabledChangesB_isoZeroExec_mid {j : Nat} (h0 : 1 ≤ j) (h2 : j ≤ 2) :
    (isoZeroExec j).enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 = [(isoEnF, 0), (isoEnT, 0)] := by
  show changesB ((List.range (j + 1)).map _) = [(isoEnF, 0), (isoEnT, 0)]
  rw [changesB_range_mid h0 (isoEnEntry_zero_zero j)
    (fun t ht1 ht2 => isoEnEntry_zero_mid ht1 (by have ht2' : t ≤ j := ht2; omega)) isoEnT_ne_isoEnF]
  rw [obsTime_isoE (isoZeroExec_mem j (by omega)) 0 (by omega), obsTime_isoE (isoZeroExec_mem j (by omega)) 1 (by omega)]
  show [(isoEnF, 0), (isoEnT, 0)] = [(isoEnF, 0), (isoEnT, 0)]
  rfl

/-- The change list of the longest zeroed prefix, at wall time `96` as the secret one. -/
theorem enabledChangesB_isoZeroExec_top :
    (isoZeroExec 3).enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 = [(isoEnF, 0), (isoEnT, 0), (isoEnF, 96)] := by
  show changesB ((List.range (3 + 1)).map _) = [(isoEnF, 0), (isoEnT, 0), (isoEnF, 96)]
  rw [changesB_range_top (by omega : (2 : Nat) ≤ 3) (isoEnEntry_zero_zero 3)
    (fun t ht1 ht2 => isoEnEntry_zero_mid ht1 (by omega)) (isoEnEntry_zero_top 3) isoEnT_ne_isoEnF]
  rw [obsTime_isoE (isoZeroExec_mem 3 (by omega)) 0 (by omega), obsTime_isoE (isoZeroExec_mem 3 (by omega)) 1 (by omega),
    obsTime_isoE (isoZeroExec_mem 3 (by omega)) 3 (by omega)]
  show [(isoEnF, 0), (isoEnT, 0), (isoEnF, 96)] = [(isoEnF, 0), (isoEnT, 0), (isoEnF, 96)]
  rfl

/-- Every zeroed prefix has all its secrets zero: its only answer carries payload `0`, and it has no write
    of an outside party. -/
theorem isoZeroExec_secretsZero (j : Nat) : (isoZeroExec j).SecretsZero (fun _ => false) (fun _ => 0) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hi _
    change isoZeroEvs[i]? = some (Ev.recv c m) at hi
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hlt3 : i < 4 := hlt
    interval_cases i
    · change some (Ev.recv 0 ⟨0, 1, 0⟩) = some (Ev.recv c m) at hi
      have hm := Option.some.inj hi
      injection hm with _ hm
      cases hm
      rfl
    · change some (Ev.tick 0 40 false) = some (Ev.recv c m) at hi
      cases Option.some.inj hi
    · change some (Ev.tick 0 56 false) = some (Ev.recv c m) at hi
      cases Option.some.inj hi
    · change some (Ev.tick 0 0 false) = some (Ev.recv c m) at hi
      cases Option.some.inj hi
  · intro i h e a d _ hout
    exact (Bool.false_ne_true hout).elim
  · intro i c b sz g o l k pu du ly shp hev hout _
    exact (Bool.false_ne_true hout).elim
  · intro i c b sz g o l k pu du ly shp cv hev hout _
    exact (Bool.false_ne_true hout).elim
  · intro i c d hh a shp hev hout _ _
    exact (Bool.false_ne_true hout).elim
  · intro i c d hh shp hev hout _
    exact (Bool.false_ne_true hout).elim

/-- Timed inputs agree over the ten prefixes (both empty). -/
theorem isoE_lowInputs_eq {a b : Execution} (ha : isoE a) (hb : isoE b) :
    a.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => true) 0 =
      b.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => true) 0 := by
  rw [isoE_lowInputs ha, isoE_lowInputs hb]

/-- Transient starts agree over the ten prefixes (both empty). -/
theorem isoE_noiseList_eq {a b : Execution} (ha : isoE a) (hb : isoE b) :
    a.noiseList = b.noiseList := by
  rw [isoE_noiseList ha, isoE_noiseList hb]

/-- Timed observations agree over the ten prefixes (both empty). -/
theorem isoE_lowOutputs_eq {a b : Execution} (ha : isoE a) (hb : isoE b) :
    a.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun d => d)
        (fun _ => true) 0 =
      b.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun d => d)
        (fun _ => true) 0 := by
  rw [isoE_lowOutputs ha, isoE_lowOutputs hb]

/-- No prefix of the ten allocates, so its allocation requests are empty. -/
theorem isoE_allocRequests_eq {y : Execution} (hy : isoE y) : y.allocRequests = [] := by
  simp only [isoE] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- No prefix of the ten starts a context, so its starts are empty. -/
theorem isoE_spawnRequests_eq {y : Execution} (hy : isoE y) : y.spawnRequests = [] := by
  simp only [isoE] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- No prefix of the ten exchanges anything. -/
theorem isoE_weakExchanges_eq {y : Execution} (hy : isoE y) : y.weakExchanges = [] := by
  simp only [isoE] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Any two of the ten prefixes make the same allocator choices: both request nothing. -/
theorem isoE_sameAllocatorChoices {a b : Execution} (_ha : isoE a) (hb : isoE b) :
    a.SameAllocatorChoices b := by
  refine ⟨?_, ?_, ?_⟩ <;> intro l l' r r' a b h1 _ _
  · rw [isoE_allocRequests_eq _ha] at h1
    cases l <;> cases h1
  · rw [isoE_spawnRequests_eq _ha] at h1
    cases l <;> cases h1
  · rw [isoE_weakExchanges_eq _ha] at h1
    cases l <;> cases h1

/-- The zeroed match of a secret prefix: fewer private ticks, at the same observer time `0`. -/
def isoZeroCounter : Nat → Execution
  | 0 => isoZeroExec 0
  | 1 => isoZeroExec 1
  | 5 => isoZeroExec 3
  | _ => isoZeroExec 2
/-- An execution whose first event is the answer of payload `1` does not extend one whose first event is
    the zeroed answer, once the latter is nonempty. -/
theorem iso_not_extends_of_event0 {c s : Execution} (hc : c.event 0 = some (Ev.recv 0 ⟨0, 1, 0⟩))
    (hs : s.event 0 = some (Ev.recv 0 ⟨0, 1, 1⟩)) (hpos : 0 < c.size) : ¬ c.Extends s := by
  intro hcon
  have h0 := hcon.2.2.1 0 hpos
  rw [hs, hc] at h0
  have hm := Option.some.inj h0
  have hp := congrArg (fun e : Ev => match e with | .recv _ m => m.payload | _ => 0) hm
  cases hp

/-- Every extension of a secret prefix, over the ten prefixes, is matched by an extension of its zeroed
    counter-prefix. -/
theorem isoMatch1 {j : Nat} (hj : j ≤ 5) : ∀ z, isoE z → (isoSecExec j).Extends z →
    ∃ z', isoE z' ∧ (isoZeroCounter j).Extends z' ∧ z'.SecretsZero (fun _ => false) (fun _ => 0) 0 ∧
      z'.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => true) 0 =
        z.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => true) 0 ∧
      z'.noiseList = z.noiseList ∧
      z'.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun d => d)
          (fun _ => true) 0 =
        z.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun d => d)
          (fun _ => true) 0 ∧
      z'.sharedSeen (fun _ => false) secWall = z.sharedSeen (fun _ => false) secWall ∧
      z'.enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 =
        z.enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 := by
  intro z hz hzext
  interval_cases j <;> simp only [isoE] at hz <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try (exfalso; have hle := hzext.1; simp only [isoSecExec, isoZeroExec, Execution.truncate, isoZeroCounter] at hle; omega) <;>
    try (exfalso; have h0 := hzext.2.2.1 0 (by dsimp only [isoSecExec, isoZeroExec, Execution.truncate, isoZeroCounter]; omega);
         first
           | change some (Ev.recv 0 ⟨0, 1, 1⟩) = some (Ev.recv 0 ⟨0, 1, 0⟩) at h0
           | change some (Ev.recv 0 ⟨0, 1, 0⟩) = some (Ev.recv 0 ⟨0, 1, 1⟩) at h0
         have hm := Option.some.inj h0
         injection hm with _ hm
         injection hm with _ _ hp
         cases hp)
  all_goals first
    | exact ⟨isoZeroExec 0, (isoZeroExec_mem 0 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 0), isoE_lowInputs_eq (isoZeroExec_mem 0 (by omega)) (isoSecExec_mem 0 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 0 (by omega)) (isoSecExec_mem 0 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 0 (by omega)) (isoSecExec_mem 0 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 0 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 0 (by omega))).symm, (enabledChangesB_isoZeroExec_zero).trans (enabledChangesB_isoSecExec_zero).symm⟩
    | exact ⟨isoZeroExec 1, (isoZeroExec_mem 1 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 1), isoE_lowInputs_eq (isoZeroExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 1 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 1 (by omega))).symm, ((enabledChangesB_isoZeroExec_mid (j := 1) (by omega) (by omega))).trans ((enabledChangesB_isoSecExec_mid (j := 1) (by omega) (by omega))).symm⟩
    | exact ⟨isoZeroExec 2, (isoZeroExec_mem 2 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 2), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 2 (by omega))).symm, ((enabledChangesB_isoZeroExec_mid (j := 2) (by omega) (by omega))).trans ((enabledChangesB_isoSecExec_mid (j := 2) (by omega) (by omega))).symm⟩
    | exact ⟨isoZeroExec 2, (isoZeroExec_mem 2 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 2), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 3 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 3 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 3 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 3 (by omega))).symm, ((enabledChangesB_isoZeroExec_mid (j := 2) (by omega) (by omega))).trans ((enabledChangesB_isoSecExec_mid (j := 3) (by omega) (by omega))).symm⟩
    | exact ⟨isoZeroExec 2, (isoZeroExec_mem 2 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 2), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 4 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 4 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 4 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 4 (by omega))).symm, ((enabledChangesB_isoZeroExec_mid (j := 2) (by omega) (by omega))).trans ((enabledChangesB_isoSecExec_mid (j := 4) (by omega) (by omega))).symm⟩
    | exact ⟨isoZeroExec 3, (isoZeroExec_mem 3 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 3), isoE_lowInputs_eq (isoZeroExec_mem 3 (by omega)) (isoSecExec_mem 5 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 3 (by omega)) (isoSecExec_mem 5 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 3 (by omega)) (isoSecExec_mem 5 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 3 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 5 (by omega))).symm, (enabledChangesB_isoZeroExec_top).trans (enabledChangesB_isoSecExec_top).symm⟩
    | exact ⟨isoZeroExec 0, (isoZeroExec_mem 0 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 0), isoE_lowInputs_eq (isoZeroExec_mem 0 (by omega)) (isoZeroExec_mem 0 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 0 (by omega)) (isoZeroExec_mem 0 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 0 (by omega)) (isoZeroExec_mem 0 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 0 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 0 (by omega))).symm, rfl⟩
    | exact ⟨isoZeroExec 1, (isoZeroExec_mem 1 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 1), isoE_lowInputs_eq (isoZeroExec_mem 1 (by omega)) (isoZeroExec_mem 1 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 1 (by omega)) (isoZeroExec_mem 1 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 1 (by omega)) (isoZeroExec_mem 1 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 1 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 1 (by omega))).symm, rfl⟩
    | exact ⟨isoZeroExec 2, (isoZeroExec_mem 2 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 2), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoZeroExec_mem 2 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoZeroExec_mem 2 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoZeroExec_mem 2 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).symm, rfl⟩
    | exact ⟨isoZeroExec 3, (isoZeroExec_mem 3 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 3), isoE_lowInputs_eq (isoZeroExec_mem 3 (by omega)) (isoZeroExec_mem 3 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 3 (by omega)) (isoZeroExec_mem 3 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 3 (by omega)) (isoZeroExec_mem 3 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 3 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 3 (by omega))).symm, rfl⟩







/-- Every extension of a zeroed counter-prefix is matched by an extension of the secret prefix. -/
theorem isoMatch2 {j : Nat} (hj : j ≤ 5) : ∀ z', isoE z' → (isoZeroCounter j).Extends z' →
    ∃ z, isoE z ∧ (isoSecExec j).Extends z ∧
      z'.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => true) 0 =
        z.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => true) 0 ∧
      z'.noiseList = z.noiseList ∧
      z'.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun d => d)
          (fun _ => true) 0 =
        z.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun d => d)
          (fun _ => true) 0 ∧
      z'.sharedSeen (fun _ => false) secWall = z.sharedSeen (fun _ => false) secWall ∧
      z'.enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 =
        z.enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 := by
  intro z' hz hzext
  interval_cases j <;> simp only [isoE] at hz <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (exfalso; have hle := hzext.1; simp only [isoSecExec, isoZeroExec, Execution.truncate, isoZeroCounter] at hle; omega)
  all_goals try (exact absurd hzext (iso_not_extends_of_event0 rfl rfl (by simp only [isoZeroCounter, isoZeroExec, isoSecExec, Execution.truncate]; omega)))
  all_goals first
    | exact ⟨isoSecExec 0, (isoSecExec_mem 0 (by omega)), isoSecExec_extends (by omega), isoE_lowInputs_eq (isoSecExec_mem 0 (by omega)) (isoSecExec_mem 0 (by omega)), isoE_noiseList_eq (isoSecExec_mem 0 (by omega)) (isoSecExec_mem 0 (by omega)), isoE_lowOutputs_eq (isoSecExec_mem 0 (by omega)) (isoSecExec_mem 0 (by omega)), (isoE_sharedSeen (isoSecExec_mem 0 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 0 (by omega))).symm, rfl⟩
    | exact ⟨isoSecExec 1, (isoSecExec_mem 1 (by omega)), isoSecExec_extends (by omega), isoE_lowInputs_eq (isoSecExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), isoE_noiseList_eq (isoSecExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), isoE_lowOutputs_eq (isoSecExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), (isoE_sharedSeen (isoSecExec_mem 1 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 1 (by omega))).symm, rfl⟩
    | exact ⟨isoSecExec 2, (isoSecExec_mem 2 (by omega)), isoSecExec_extends (by omega), isoE_lowInputs_eq (isoSecExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), isoE_noiseList_eq (isoSecExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), isoE_lowOutputs_eq (isoSecExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), (isoE_sharedSeen (isoSecExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 2 (by omega))).symm, rfl⟩
    | exact ⟨isoSecExec 3, (isoSecExec_mem 3 (by omega)), isoSecExec_extends (by omega), isoE_lowInputs_eq (isoSecExec_mem 3 (by omega)) (isoSecExec_mem 3 (by omega)), isoE_noiseList_eq (isoSecExec_mem 3 (by omega)) (isoSecExec_mem 3 (by omega)), isoE_lowOutputs_eq (isoSecExec_mem 3 (by omega)) (isoSecExec_mem 3 (by omega)), (isoE_sharedSeen (isoSecExec_mem 3 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 3 (by omega))).symm, rfl⟩
    | exact ⟨isoSecExec 4, (isoSecExec_mem 4 (by omega)), isoSecExec_extends (by omega), isoE_lowInputs_eq (isoSecExec_mem 4 (by omega)) (isoSecExec_mem 4 (by omega)), isoE_noiseList_eq (isoSecExec_mem 4 (by omega)) (isoSecExec_mem 4 (by omega)), isoE_lowOutputs_eq (isoSecExec_mem 4 (by omega)) (isoSecExec_mem 4 (by omega)), (isoE_sharedSeen (isoSecExec_mem 4 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 4 (by omega))).symm, rfl⟩
    | exact ⟨isoSecExec 5, (isoSecExec_mem 5 (by omega)), isoSecExec_extends (by omega), isoE_lowInputs_eq (isoSecExec_mem 5 (by omega)) (isoSecExec_mem 5 (by omega)), isoE_noiseList_eq (isoSecExec_mem 5 (by omega)) (isoSecExec_mem 5 (by omega)), isoE_lowOutputs_eq (isoSecExec_mem 5 (by omega)) (isoSecExec_mem 5 (by omega)), (isoE_sharedSeen (isoSecExec_mem 5 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 5 (by omega))).symm, rfl⟩
    | exact ⟨isoZeroExec 0, (isoZeroExec_mem 0 (by omega)), isoSecExec_zero_extends rfl, isoE_lowInputs_eq (isoZeroExec_mem 0 (by omega)) (isoZeroExec_mem 0 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 0 (by omega)) (isoZeroExec_mem 0 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 0 (by omega)) (isoZeroExec_mem 0 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 0 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 0 (by omega))).symm, rfl⟩
    | exact ⟨isoZeroExec 1, (isoZeroExec_mem 1 (by omega)), isoSecExec_zero_extends rfl, isoE_lowInputs_eq (isoZeroExec_mem 1 (by omega)) (isoZeroExec_mem 1 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 1 (by omega)) (isoZeroExec_mem 1 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 1 (by omega)) (isoZeroExec_mem 1 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 1 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 1 (by omega))).symm, rfl⟩
    | exact ⟨isoZeroExec 2, (isoZeroExec_mem 2 (by omega)), isoSecExec_zero_extends rfl, isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoZeroExec_mem 2 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoZeroExec_mem 2 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoZeroExec_mem 2 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).symm, rfl⟩
    | exact ⟨isoZeroExec 3, (isoZeroExec_mem 3 (by omega)), isoSecExec_zero_extends rfl, isoE_lowInputs_eq (isoZeroExec_mem 3 (by omega)) (isoZeroExec_mem 3 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 3 (by omega)) (isoZeroExec_mem 3 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 3 (by omega)) (isoZeroExec_mem 3 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 3 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 3 (by omega))).symm, rfl⟩
    | exact ⟨isoSecExec 1, (isoSecExec_mem 1 (by omega)), isoSecExec_extends (by omega), isoE_lowInputs_eq (isoZeroExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 1 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 1 (by omega))).symm, ((enabledChangesB_isoZeroExec_mid (j := 1) (by omega) (by omega))).trans ((enabledChangesB_isoSecExec_mid (j := 1) (by omega) (by omega))).symm⟩
    | exact ⟨isoSecExec 2, (isoSecExec_mem 2 (by omega)), isoSecExec_extends (by omega), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 2 (by omega))).symm, ((enabledChangesB_isoZeroExec_mid (j := 2) (by omega) (by omega))).trans ((enabledChangesB_isoSecExec_mid (j := 2) (by omega) (by omega))).symm⟩
    | exact ⟨isoSecExec 5, (isoSecExec_mem 5 (by omega)), isoSecExec_extends (by omega), isoE_lowInputs_eq (isoZeroExec_mem 3 (by omega)) (isoSecExec_mem 5 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 3 (by omega)) (isoSecExec_mem 5 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 3 (by omega)) (isoSecExec_mem 5 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 3 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 5 (by omega))).symm, (enabledChangesB_isoZeroExec_top).trans (enabledChangesB_isoSecExec_top).symm⟩
    | exact ⟨isoSecExec 3, (isoSecExec_mem 3 (by omega)), isoSecExec_extends (by omega), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 3 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 3 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 3 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 3 (by omega))).symm, ((enabledChangesB_isoZeroExec_mid (j := 2) (by omega) (by omega))).trans ((enabledChangesB_isoSecExec_mid (j := 3) (by omega) (by omega))).symm⟩
    | exact ⟨isoSecExec 4, (isoSecExec_mem 4 (by omega)), isoSecExec_extends (by omega), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 4 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 4 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 4 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 4 (by omega))).symm, ((enabledChangesB_isoZeroExec_mid (j := 2) (by omega) (by omega))).trans ((enabledChangesB_isoSecExec_mid (j := 4) (by omega) (by omega))).symm⟩

/-- Every extension of a zeroed prefix matches itself. -/
theorem isoZeroMatch {j : Nat} (hj : j ≤ 3) : ∀ w, isoE w → (isoZeroExec j).Extends w →
    ∃ w', isoE w' ∧ (isoZeroExec j).Extends w' ∧ w'.SecretsZero (fun _ => false) (fun _ => 0) 0 ∧
      w'.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => true) 0 =
        w.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => true) 0 ∧
      w'.noiseList = w.noiseList ∧
      w'.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun d => d)
          (fun _ => true) 0 =
        w.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun d => d)
          (fun _ => true) 0 ∧
      w'.sharedSeen (fun _ => false) secWall = w.sharedSeen (fun _ => false) secWall ∧
      w'.enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 =
        w.enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 := by
  intro w hw hwext
  interval_cases j <;> simp only [isoE] at hw <;>
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (exfalso; have hle := hwext.1; simp only [isoSecExec, isoZeroExec, Execution.truncate, isoZeroCounter] at hle; omega)
  all_goals try (exact absurd hwext (iso_not_extends_of_event0 rfl rfl (by simp only [isoZeroExec, Execution.truncate]; omega)))
  all_goals first
    | exact ⟨isoZeroExec 0, (isoZeroExec_mem 0 (by omega)), isoZeroExec_zero_extends rfl, (isoZeroExec_secretsZero 0), isoE_lowInputs_eq (isoZeroExec_mem 0 (by omega)) (isoSecExec_mem 0 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 0 (by omega)) (isoSecExec_mem 0 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 0 (by omega)) (isoSecExec_mem 0 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 0 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 0 (by omega))).symm, (enabledChangesB_isoZeroExec_zero).trans (enabledChangesB_isoSecExec_zero).symm⟩
    | exact ⟨isoZeroExec 1, (isoZeroExec_mem 1 (by omega)), isoZeroExec_zero_extends rfl, (isoZeroExec_secretsZero 1), isoE_lowInputs_eq (isoZeroExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 1 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 1 (by omega))).symm, (enabledChangesB_isoZeroExec_mid (j := 1) (by omega) (by omega)).trans (enabledChangesB_isoSecExec_mid (j := 1) (by omega) (by omega)).symm⟩
    | exact ⟨isoZeroExec 2, (isoZeroExec_mem 2 (by omega)), isoZeroExec_zero_extends rfl, (isoZeroExec_secretsZero 2), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 2 (by omega))).symm, (enabledChangesB_isoZeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_isoSecExec_mid (j := 2) (by omega) (by omega)).symm⟩
    | exact ⟨isoZeroExec 2, (isoZeroExec_mem 2 (by omega)), isoZeroExec_zero_extends rfl, (isoZeroExec_secretsZero 2), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 3 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 3 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 3 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 3 (by omega))).symm, (enabledChangesB_isoZeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_isoSecExec_mid (j := 3) (by omega) (by omega)).symm⟩
    | exact ⟨isoZeroExec 2, (isoZeroExec_mem 2 (by omega)), isoZeroExec_zero_extends rfl, (isoZeroExec_secretsZero 2), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 4 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 4 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 4 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 4 (by omega))).symm, (enabledChangesB_isoZeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_isoSecExec_mid (j := 4) (by omega) (by omega)).symm⟩
    | exact ⟨isoZeroExec 3, (isoZeroExec_mem 3 (by omega)), isoZeroExec_zero_extends rfl, (isoZeroExec_secretsZero 3), isoE_lowInputs_eq (isoZeroExec_mem 3 (by omega)) (isoSecExec_mem 5 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 3 (by omega)) (isoSecExec_mem 5 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 3 (by omega)) (isoSecExec_mem 5 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 3 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 5 (by omega))).symm, (enabledChangesB_isoZeroExec_top).trans (enabledChangesB_isoSecExec_top).symm⟩
    | exact ⟨isoZeroExec 0, (isoZeroExec_mem 0 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 0), isoE_lowInputs_eq (isoZeroExec_mem 0 (by omega)) (isoZeroExec_mem 0 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 0 (by omega)) (isoZeroExec_mem 0 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 0 (by omega)) (isoZeroExec_mem 0 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 0 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 0 (by omega))).symm, rfl⟩
    | exact ⟨isoZeroExec 1, (isoZeroExec_mem 1 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 1), isoE_lowInputs_eq (isoZeroExec_mem 1 (by omega)) (isoZeroExec_mem 1 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 1 (by omega)) (isoZeroExec_mem 1 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 1 (by omega)) (isoZeroExec_mem 1 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 1 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 1 (by omega))).symm, rfl⟩
    | exact ⟨isoZeroExec 2, (isoZeroExec_mem 2 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 2), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoZeroExec_mem 2 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoZeroExec_mem 2 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoZeroExec_mem 2 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).symm, rfl⟩
    | exact ⟨isoZeroExec 3, (isoZeroExec_mem 3 (by omega)), isoZeroExec_extends (by omega), (isoZeroExec_secretsZero 3), isoE_lowInputs_eq (isoZeroExec_mem 3 (by omega)) (isoZeroExec_mem 3 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 3 (by omega)) (isoZeroExec_mem 3 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 3 (by omega)) (isoZeroExec_mem 3 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 3 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 3 (by omega))).symm, rfl⟩

/-- Noninterference over the ten isolated prefixes: the secret changes only the durations of private ticks
    in domain `1`, the observer at level `0` stands in domain `0`, and every domain is time-partitioned.
    The secret prefix of length `4` and its zeroed match of length `2` have the same timed inputs, transient
    starts, timed observations, shared timing cells and enabled-change list, and their wall totals at the
    longest prefixes agree (`96` in both) while their lengths differ and the secret prefix is not itself
    secret-free. So the leg holds of this set. -/
theorem noninterferentAt_isolatedSteps_erfuellbar :
    NoninterferentAt isoE isoE hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch)
        (fun d => d) (fun _ => true) (fun _ => false) secWall 0 ∧
      (isoSecExec 4).size ≠ (isoZeroExec 2).size ∧ ¬ (isoSecExec 4).SecretsZero (fun _ => false) (fun _ => 0) 0 ∧
      (isoSecExec 4).enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 =
        (isoZeroExec 2).enabledChangesB isoE (fun _ => false) secWall (fun _ => true) (fun d => d) 0 ∧
      secWall ((isoSecExec 5).timelineBefore 5) = secWall ((isoZeroExec 3).timelineBefore 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [isoE] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨isoZeroCounter 0, (isoZeroExec_mem 0 (by omega)), isoZeroExec_secretsZero 0, isoE_sameAllocatorChoices (isoZeroExec_mem 0 (by omega)) (isoSecExec_mem 0 (by omega)), isoE_lowInputs_eq (isoZeroExec_mem 0 (by omega)) (isoSecExec_mem 0 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 0 (by omega)) (isoSecExec_mem 0 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 0 (by omega)) (isoSecExec_mem 0 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 0 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 0 (by omega))).symm, (enabledChangesB_isoZeroExec_zero).trans (enabledChangesB_isoSecExec_zero).symm, (fun z hz hzExt => by obtain ⟨z', hz', hext', hsec, h1, h2, h3, h4, h5⟩ := isoMatch1 (j := 0) (by omega) z hz hzExt; exact ⟨z', hz', hext', hsec, isoE_sameAllocatorChoices hz' hz, h1, h2, h3, h4, h5⟩), (fun z' hz' hzExt _ => by obtain ⟨z, hz, hext, h1, h2, h3, h4, h5⟩ := isoMatch2 (j := 0) (by omega) z' hz' hzExt; exact ⟨z, hz, hext, isoE_sameAllocatorChoices hz' hz, h1, h2, h3, h4, h5⟩)⟩
    · exact ⟨isoZeroCounter 1, (isoZeroExec_mem 1 (by omega)), isoZeroExec_secretsZero 1, isoE_sameAllocatorChoices (isoZeroExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), isoE_lowInputs_eq (isoZeroExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 1 (by omega)) (isoSecExec_mem 1 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 1 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 1 (by omega))).symm, ((enabledChangesB_isoZeroExec_mid (j := 1) (by omega) (by omega)).trans (enabledChangesB_isoSecExec_mid (j := 1) (by omega) (by omega)).symm), (fun z hz hzExt => by obtain ⟨z', hz', hext', hsec, h1, h2, h3, h4, h5⟩ := isoMatch1 (j := 1) (by omega) z hz hzExt; exact ⟨z', hz', hext', hsec, isoE_sameAllocatorChoices hz' hz, h1, h2, h3, h4, h5⟩), (fun z' hz' hzExt _ => by obtain ⟨z, hz, hext, h1, h2, h3, h4, h5⟩ := isoMatch2 (j := 1) (by omega) z' hz' hzExt; exact ⟨z, hz, hext, isoE_sameAllocatorChoices hz' hz, h1, h2, h3, h4, h5⟩)⟩
    · exact ⟨isoZeroCounter 2, (isoZeroExec_mem 2 (by omega)), isoZeroExec_secretsZero 2, isoE_sameAllocatorChoices (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 2 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 2 (by omega))).symm, ((enabledChangesB_isoZeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_isoSecExec_mid (j := 2) (by omega) (by omega)).symm), (fun z hz hzExt => by obtain ⟨z', hz', hext', hsec, h1, h2, h3, h4, h5⟩ := isoMatch1 (j := 2) (by omega) z hz hzExt; exact ⟨z', hz', hext', hsec, isoE_sameAllocatorChoices hz' hz, h1, h2, h3, h4, h5⟩), (fun z' hz' hzExt _ => by obtain ⟨z, hz, hext, h1, h2, h3, h4, h5⟩ := isoMatch2 (j := 2) (by omega) z' hz' hzExt; exact ⟨z, hz, hext, isoE_sameAllocatorChoices hz' hz, h1, h2, h3, h4, h5⟩)⟩
    · exact ⟨isoZeroCounter 3, (isoZeroExec_mem 2 (by omega)), isoZeroExec_secretsZero 2, isoE_sameAllocatorChoices (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 3 (by omega)), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 3 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 3 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 3 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 3 (by omega))).symm, ((enabledChangesB_isoZeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_isoSecExec_mid (j := 3) (by omega) (by omega)).symm), (fun z hz hzExt => by obtain ⟨z', hz', hext', hsec, h1, h2, h3, h4, h5⟩ := isoMatch1 (j := 3) (by omega) z hz hzExt; exact ⟨z', hz', hext', hsec, isoE_sameAllocatorChoices hz' hz, h1, h2, h3, h4, h5⟩), (fun z' hz' hzExt _ => by obtain ⟨z, hz, hext, h1, h2, h3, h4, h5⟩ := isoMatch2 (j := 3) (by omega) z' hz' hzExt; exact ⟨z, hz, hext, isoE_sameAllocatorChoices hz' hz, h1, h2, h3, h4, h5⟩)⟩
    · exact ⟨isoZeroCounter 4, (isoZeroExec_mem 2 (by omega)), isoZeroExec_secretsZero 2, isoE_sameAllocatorChoices (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 4 (by omega)), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 4 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 4 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoSecExec_mem 4 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 4 (by omega))).symm, ((enabledChangesB_isoZeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_isoSecExec_mid (j := 4) (by omega) (by omega)).symm), (fun z hz hzExt => by obtain ⟨z', hz', hext', hsec, h1, h2, h3, h4, h5⟩ := isoMatch1 (j := 4) (by omega) z hz hzExt; exact ⟨z', hz', hext', hsec, isoE_sameAllocatorChoices hz' hz, h1, h2, h3, h4, h5⟩), (fun z' hz' hzExt _ => by obtain ⟨z, hz, hext, h1, h2, h3, h4, h5⟩ := isoMatch2 (j := 4) (by omega) z' hz' hzExt; exact ⟨z, hz, hext, isoE_sameAllocatorChoices hz' hz, h1, h2, h3, h4, h5⟩)⟩
    · exact ⟨isoZeroCounter 5, (isoZeroExec_mem 3 (by omega)), isoZeroExec_secretsZero 3, isoE_sameAllocatorChoices (isoZeroExec_mem 3 (by omega)) (isoSecExec_mem 5 (by omega)), isoE_lowInputs_eq (isoZeroExec_mem 3 (by omega)) (isoSecExec_mem 5 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 3 (by omega)) (isoSecExec_mem 5 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 3 (by omega)) (isoSecExec_mem 5 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 3 (by omega))).trans (isoE_sharedSeen (isoSecExec_mem 5 (by omega))).symm, (enabledChangesB_isoZeroExec_top).trans (enabledChangesB_isoSecExec_top).symm, (fun z hz hzExt => by obtain ⟨z', hz', hext', hsec, h1, h2, h3, h4, h5⟩ := isoMatch1 (j := 5) (by omega) z hz hzExt; exact ⟨z', hz', hext', hsec, isoE_sameAllocatorChoices hz' hz, h1, h2, h3, h4, h5⟩), (fun z' hz' hzExt _ => by obtain ⟨z, hz, hext, h1, h2, h3, h4, h5⟩ := isoMatch2 (j := 5) (by omega) z' hz' hzExt; exact ⟨z, hz, hext, isoE_sameAllocatorChoices hz' hz, h1, h2, h3, h4, h5⟩)⟩
    · exact ⟨isoZeroExec 0, (isoZeroExec_mem 0 (by omega)), isoZeroExec_secretsZero 0, isoE_sameAllocatorChoices (isoZeroExec_mem 0 (by omega)) (isoZeroExec_mem 0 (by omega)), isoE_lowInputs_eq (isoZeroExec_mem 0 (by omega)) (isoZeroExec_mem 0 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 0 (by omega)) (isoZeroExec_mem 0 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 0 (by omega)) (isoZeroExec_mem 0 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 0 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 0 (by omega))).symm, rfl, (fun w hw hwExt => by obtain ⟨w', hw', hext', hsec, h1, h2, h3, h4, h5⟩ := isoZeroMatch (j := 0) (by omega) w hw hwExt; exact ⟨w', hw', hext', hsec, isoE_sameAllocatorChoices hw' hw, h1, h2, h3, h4, h5⟩), (fun z' hz' hzext _ => by
      obtain ⟨z, hz, hext, -, h1, h2, h3, h4, h5⟩ := isoZeroMatch (j := 0) (by omega) z' hz' hzext
      exact ⟨z, hz, hext, isoE_sameAllocatorChoices hz' hz, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩)⟩
    · exact ⟨isoZeroExec 1, (isoZeroExec_mem 1 (by omega)), isoZeroExec_secretsZero 1, isoE_sameAllocatorChoices (isoZeroExec_mem 1 (by omega)) (isoZeroExec_mem 1 (by omega)), isoE_lowInputs_eq (isoZeroExec_mem 1 (by omega)) (isoZeroExec_mem 1 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 1 (by omega)) (isoZeroExec_mem 1 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 1 (by omega)) (isoZeroExec_mem 1 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 1 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 1 (by omega))).symm, rfl, (fun w hw hwExt => by obtain ⟨w', hw', hext', hsec, h1, h2, h3, h4, h5⟩ := isoZeroMatch (j := 1) (by omega) w hw hwExt; exact ⟨w', hw', hext', hsec, isoE_sameAllocatorChoices hw' hw, h1, h2, h3, h4, h5⟩), (fun z' hz' hzext _ => by
      obtain ⟨z, hz, hext, -, h1, h2, h3, h4, h5⟩ := isoZeroMatch (j := 1) (by omega) z' hz' hzext
      exact ⟨z, hz, hext, isoE_sameAllocatorChoices hz' hz, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩)⟩
    · exact ⟨isoZeroExec 2, (isoZeroExec_mem 2 (by omega)), isoZeroExec_secretsZero 2, isoE_sameAllocatorChoices (isoZeroExec_mem 2 (by omega)) (isoZeroExec_mem 2 (by omega)), isoE_lowInputs_eq (isoZeroExec_mem 2 (by omega)) (isoZeroExec_mem 2 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 2 (by omega)) (isoZeroExec_mem 2 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 2 (by omega)) (isoZeroExec_mem 2 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 2 (by omega))).symm, rfl, (fun w hw hwExt => by obtain ⟨w', hw', hext', hsec, h1, h2, h3, h4, h5⟩ := isoZeroMatch (j := 2) (by omega) w hw hwExt; exact ⟨w', hw', hext', hsec, isoE_sameAllocatorChoices hw' hw, h1, h2, h3, h4, h5⟩), (fun z' hz' hzext _ => by
      obtain ⟨z, hz, hext, -, h1, h2, h3, h4, h5⟩ := isoZeroMatch (j := 2) (by omega) z' hz' hzext
      exact ⟨z, hz, hext, isoE_sameAllocatorChoices hz' hz, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩)⟩
    · exact ⟨isoZeroExec 3, (isoZeroExec_mem 3 (by omega)), isoZeroExec_secretsZero 3, isoE_sameAllocatorChoices (isoZeroExec_mem 3 (by omega)) (isoZeroExec_mem 3 (by omega)), isoE_lowInputs_eq (isoZeroExec_mem 3 (by omega)) (isoZeroExec_mem 3 (by omega)), isoE_noiseList_eq (isoZeroExec_mem 3 (by omega)) (isoZeroExec_mem 3 (by omega)), isoE_lowOutputs_eq (isoZeroExec_mem 3 (by omega)) (isoZeroExec_mem 3 (by omega)), (isoE_sharedSeen (isoZeroExec_mem 3 (by omega))).trans (isoE_sharedSeen (isoZeroExec_mem 3 (by omega))).symm, rfl, (fun w hw hwExt => by obtain ⟨w', hw', hext', hsec, h1, h2, h3, h4, h5⟩ := isoZeroMatch (j := 3) (by omega) w hw hwExt; exact ⟨w', hw', hext', hsec, isoE_sameAllocatorChoices hw' hw, h1, h2, h3, h4, h5⟩), (fun z' hz' hzext _ => by
      obtain ⟨z, hz, hext, -, h1, h2, h3, h4, h5⟩ := isoZeroMatch (j := 3) (by omega) z' hz' hzext
      exact ⟨z, hz, hext, isoE_sameAllocatorChoices hz' hz, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩)⟩
  · show ¬ (4 : Nat) = 2
    omega
  · intro hz
    have hp := hz.1 0 0 ⟨0, 1, 1⟩ rfl (by intro hf; cases hf)
    change (1 : Nat) = 0 at hp
    cases hp
  · exact (enabledChangesB_isoSecExec_mid (j := 4) (by omega) (by omega)).trans
      (enabledChangesB_isoZeroExec_mid (j := 2) (by omega) (by omega)).symm
  · rfl

end Gabbro.Core.Axiomatic
