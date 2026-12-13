module

public import Core.Trusted.Proofs.Axiomatic.SecrecySatisfiable
import Mathlib.Tactic.IntervalCases

/-
  The change lists of the two runs of `SecrecySatisfiable`: the enabled contexts are the same function at
  every prefix of either run (context `0` can act exactly after the first event and before the last tick
  this finite set offers), so both change lists are the initial set at time `0`, the enabled set at time
  `0`, and, at the end, the empty set at time `96` in the longest prefixes. The secret run takes more
  ticks to reach wall time `96` than the zeroed one; the change lists agree.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- No context can act after the empty prefix, over the ten prefixes. -/
def enF : Ctx → Prop := fun c => EnabledB secZeroE (secExec 0) c

/-- Context `0` can act, and no other. -/
def enT : Ctx → Prop := fun c => c = 0

/-- The enabled set changes: context `0` can act after an interior prefix, and after none it cannot. -/
theorem enT_ne_enF : enT ≠ enF := by
  intro h
  have ht : enT 0 := rfl
  have hf : enF 0 := (Iff.of_eq (congrFun h 0)).mp ht
  exact Nat.lt_irrefl 0 (enabledB_secExec.mp hf).1.1

/-- The entry function at prefix `0` of a secret prefix is `enF`. -/
theorem enEntry_sec_zero (k : Nat) :
    (fun c => True ∧ EnabledB secZeroE ((secExec k).truncate 0) c) = enF :=
  funext fun c => propext ⟨fun h => h.2, fun h => ⟨True.intro, h⟩⟩

/-- The entry function at an interior prefix of a secret prefix is `enT`. -/
theorem enEntry_sec_mid {t k : Nat} (h0 : 0 < t) (h5 : t < 5) :
    (fun c => True ∧ EnabledB secZeroE ((secExec k).truncate t) c) = enT :=
  funext fun c => propext ⟨fun h => (enabledB_secExec.mp h.2).2,
    fun h => ⟨True.intro, enabledB_secExec.mpr ⟨⟨h0, h5⟩, h⟩⟩⟩

/-- The entry function at prefix `5` of a secret prefix is `enF`: no sixth prefix is offered. -/
theorem enEntry_sec_top (k : Nat) :
    (fun c => True ∧ EnabledB secZeroE ((secExec k).truncate 5) c) = enF :=
  funext fun c => propext ⟨fun h => (Nat.lt_irrefl 5 (enabledB_secExec.mp h.2).1.2).elim,
    fun h => (Nat.lt_irrefl 0 (enabledB_secExec.mp h).1.1).elim⟩

/-- The entry function at prefix `0` of a zeroed prefix is `enF`. -/
theorem enEntry_zero_zero (k : Nat) :
    (fun c => True ∧ EnabledB secZeroE ((zeroExec k).truncate 0) c) = enF :=
  funext fun c => propext ⟨fun h => (Nat.lt_irrefl 0 (enabledB_zeroExec.mp h.2).1.1).elim,
    fun h => (Nat.lt_irrefl 0 (enabledB_secExec.mp h).1.1).elim⟩

/-- The entry function at an interior prefix of a zeroed prefix is `enT`. -/
theorem enEntry_zero_mid {t k : Nat} (h0 : 0 < t) (h3 : t < 3) :
    (fun c => True ∧ EnabledB secZeroE ((zeroExec k).truncate t) c) = enT :=
  funext fun c => propext ⟨fun h => (enabledB_zeroExec.mp h.2).2,
    fun h => ⟨True.intro, enabledB_zeroExec.mpr ⟨⟨h0, h3⟩, h⟩⟩⟩

/-- The entry function at prefix `3` of a zeroed prefix is `enF`: no fourth prefix is offered. -/
theorem enEntry_zero_top (k : Nat) :
    (fun c => True ∧ EnabledB secZeroE ((zeroExec k).truncate 3) c) = enF :=
  funext fun c => propext ⟨fun h => (Nat.lt_irrefl 3 (enabledB_zeroExec.mp h.2).1.2).elim,
    fun h => (Nat.lt_irrefl 0 (enabledB_secExec.mp h).1.1).elim⟩

/-- The changes of a bounded constant range. -/
theorem changesB_map_range_const_le {α : Type} {f : α} {n : Nat} (g : Nat → α × Nat)
    (h : ∀ j, j ≤ n → (g j).1 = f) : changesB ((List.range (n + 1)).map g) = [(f, (g 0).2)] := by
  induction n generalizing g with
  | zero =>
    rw [show (List.range (0 + 1)).map g = [g 0] from rfl,
      show changesB [g 0] = [g 0] from rfl,
      show g 0 = (f, (g 0).2) from Prod.ext (h 0 (Nat.zero_le 0)) rfl]
  | succ n ih =>
    rw [map_range_succ_cons]
    refine changesB_const_head (g 0) _ (fun x hx => ?_)
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h 0 (Nat.zero_le _)
    · rw [List.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact h (j + 1) (by have hj' : j < n + 1 := List.mem_range.mp hj; omega)

/-- The changes of a range with an initial block `F` and then a constant block `T`. -/
theorem changesB_range_mid {g : Nat → (Ctx → Prop) × Nat} {F T : Ctx → Prop} {n : Nat}
    (hn : 1 ≤ n) (h0 : (g 0).1 = F) (hT : ∀ t, 0 < t → t ≤ n → (g t).1 = T) (hne : T ≠ F) :
    changesB ((List.range (n + 1)).map g) = [(F, (g 0).2), (T, (g 1).2)] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hbound : changesB ((List.range (m + 1)).map (fun t => g (t + 1))) = [(T, (g 1).2)] :=
    changesB_map_range_const_le (fun t => g (t + 1))
      (fun j hj => hT (j + 1) (by omega) (by omega))
  rw [map_range_succ_cons]
  show changesB (((g 0) :: []) ++ (List.range (m + 1)).map (fun t => g (t + 1))) =
    [(F, (g 0).2), (T, (g 1).2)]
  rw [changesB_const_append (g 0) [] _ (fun x hx => by
        rw [List.mem_singleton] at hx
        subst hx
        exact h0) ⟨(T, (g 1).2), [], hbound, hne⟩, hbound]

open Classical in
/-- The changes of a range with blocks `F`, `T`, `F` (the `T` block nonempty). -/
theorem changesB_range_top {g : Nat → (Ctx → Prop) × Nat} {F T : Ctx → Prop} {n : Nat}
    (hn : 2 ≤ n) (h0 : (g 0).1 = F) (hT : ∀ t, 0 < t → t < n → (g t).1 = T) (hF : (g n).1 = F)
    (hne : T ≠ F) :
    changesB ((List.range (n + 1)).map g) = [(F, (g 0).2), (T, (g 1).2), (F, (g n).2)] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hdecomp : (List.range (m + 1)).map (fun t => g (t + 2)) =
      ((List.range m).map (fun t => g (t + 2))) ++ [g (m + 2)] := by
    rw [List.range_succ, List.map_append]
    rfl
  have hmid : changesB ((List.range (m + 2)).map (fun t => g (t + 1))) =
      [(T, (g 1).2), (F, (g (m + 2)).2)] := by
    have hstep : (List.range (m + 2)).map (fun t => g (t + 1)) =
        g 1 :: (List.range (m + 1)).map (fun t => g (t + 2)) :=
      map_range_succ_cons (fun t => g (t + 1)) (m + 1)
    rw [hstep, hdecomp]
    show changesB (((g 1) :: (List.range m).map (fun t => g (t + 2))) ++ [g (m + 2)]) = _
    rw [changesB_const_append (g 1) _ _ (fun x hx => by
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hT 1 (by omega) (by omega)
          · rw [List.mem_map] at hx
            obtain ⟨t, ht, rfl⟩ := hx
            exact hT (t + 2) (by omega) (by have ht' : t < m := List.mem_range.mp ht; omega))
      ⟨g (m + 2), [], show changesB [g (m + 2)] = [g (m + 2)] from rfl,
        fun h => hne (hF.symm.trans h).symm⟩,
      show changesB [g (m + 2)] = [g (m + 2)] from rfl,
      show g (m + 2) = (F, (g (m + 2)).2) from Prod.ext hF rfl]
  rw [map_range_succ_cons]
  show changesB (((g 0) :: []) ++ (List.range (m + 2)).map (fun t => g (t + 1))) = _
  rw [changesB_const_append (g 0) [] _ (fun x hx => by
        rw [List.mem_singleton] at hx
        subst hx
        exact h0) ⟨(T, (g 1).2), [(F, (g (m + 2)).2)], hmid, hne⟩, hmid]

/-- The observer time at level `0` with nothing isolated is the wall time, as in `obsTimeA_aHw`: an
    occurring event defeats the domain-relative branch, and with no event both sides are `0`. -/
theorem obsTime_secWall (x : Execution) (j : Nat) :
    x.obsTime secWall (fun _ => false) (fun _ => 0) 0 j = secWall (x.timelineBefore j) := by
  unfold Execution.obsTime
  by_cases hev : ∃ k, k < j ∧ ∃ e, x.event k = some e
  · obtain ⟨k, hk, e, he⟩ := hev
    rw [if_neg (fun h => Bool.false_ne_true (h k hk e he (show Flows (0 : Nat) 0 from by decide)))]
  · have hnone : ∀ k, k < j → x.event k = none := by
      intro k hk
      cases hke : x.event k with
      | none => rfl
      | some e => exact absurd ⟨k, hk, e, hke⟩ hev
    have hnil : x.timelineBefore j = [] := by
      unfold Execution.timelineBefore
      rw [List.eq_nil_iff_forall_not_mem]
      intro p hp
      simp only [List.mem_filterMap] at hp
      obtain ⟨k, hk, hpk⟩ := hp
      rw [List.mem_range] at hk
      rw [hnone k hk] at hpk
      cases hpk
    rw [if_pos (fun k hk e he _ => absurd ⟨k, hk, e, he⟩ hev), hnil]
    show (((List.range j).filter fun k => decide (∃ e, x.event k = some e ∧ Flows ((fun _ => 0) (x.domainAtDet e.ctx k)) 0)).map x.durAt).sum = 0
    have hsum : ∀ l : List Nat, (∀ y ∈ l, y = 0) → l.sum = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.sum_cons, hl a List.mem_cons_self,
          ih (fun y hy => hl y (List.mem_cons_of_mem a hy)), Nat.add_zero]
    apply hsum
    intro y hy
    simp only [List.mem_map, List.mem_filter] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    unfold Execution.durAt
    rw [hnone k (List.mem_range.mp hk.1)]
    rfl

open Classical in
/-- The change list of the empty secret prefix. -/
theorem enabledChangesB_secExec_zero :
    (secExec 0).enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 = [(enF, 0)] := by
  simp only [Execution.enabledChangesB, obsTime_secWall]
  show changesB ((List.range (0 + 1)).map _) = [(enF, 0)]
  rw [changesB_map_range_const_le _ (fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    exact enEntry_sec_zero 0)]
  rfl

/-- The change list of an interior secret prefix: the enabled set is constant throughout. -/
theorem enabledChangesB_secExec_mid {j : Nat} (h0 : 1 ≤ j) (h4 : j ≤ 4) :
    (secExec j).enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 = [(enF, 0), (enT, 0)] := by
  simp only [Execution.enabledChangesB, obsTime_secWall]
  show changesB ((List.range (j + 1)).map _) = [(enF, 0), (enT, 0)]
  rw [changesB_range_mid h0 (enEntry_sec_zero j)
    (fun t ht1 ht2 => enEntry_sec_mid ht1 (by have ht2' : t ≤ j := ht2; omega)) enT_ne_enF]
  rfl

/-- The change list of the longest secret prefix: at its end no further prefix is offered, at time `96`. -/
theorem enabledChangesB_secExec_top :
    (secExec 5).enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 = [(enF, 0), (enT, 0), (enF, 96)] := by
  simp only [Execution.enabledChangesB, obsTime_secWall]
  show changesB ((List.range (5 + 1)).map _) = [(enF, 0), (enT, 0), (enF, 96)]
  rw [changesB_range_top (by omega : (2 : Nat) ≤ 5) (enEntry_sec_zero 5)
    (fun t ht1 ht2 => enEntry_sec_mid ht1 (by omega)) (enEntry_sec_top 5) enT_ne_enF]
  rfl

/-- The change list of the empty zeroed prefix. -/
theorem enabledChangesB_zeroExec_zero :
    (zeroExec 0).enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 = [(enF, 0)] := by
  simp only [Execution.enabledChangesB, obsTime_secWall]
  show changesB ((List.range (0 + 1)).map _) = [(enF, 0)]
  rw [changesB_map_range_const_le _ (fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    exact enEntry_zero_zero 0)]
  rfl

/-- The change list of an interior zeroed prefix. -/
theorem enabledChangesB_zeroExec_mid {j : Nat} (h0 : 1 ≤ j) (h2 : j ≤ 2) :
    (zeroExec j).enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 = [(enF, 0), (enT, 0)] := by
  simp only [Execution.enabledChangesB, obsTime_secWall]
  show changesB ((List.range (j + 1)).map _) = [(enF, 0), (enT, 0)]
  rw [changesB_range_mid h0 (enEntry_zero_zero j)
    (fun t ht1 ht2 => enEntry_zero_mid ht1 (by have ht2' : t ≤ j := ht2; omega)) enT_ne_enF]
  rfl

/-- The change list of the longest zeroed prefix, at time `96` as the secret one. -/
theorem enabledChangesB_zeroExec_top :
    (zeroExec 3).enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 = [(enF, 0), (enT, 0), (enF, 96)] := by
  simp only [Execution.enabledChangesB, obsTime_secWall]
  show changesB ((List.range (3 + 1)).map _) = [(enF, 0), (enT, 0), (enF, 96)]
  rw [changesB_range_top (by omega : (2 : Nat) ≤ 3) (enEntry_zero_zero 3)
    (fun t ht1 ht2 => enEntry_zero_mid ht1 (by omega)) (enEntry_zero_top 3) enT_ne_enF]
  rfl

/-- Every zeroed prefix has all its secrets zero: its only answer carries payload `0`, and it has no write
    of an outside party. -/
theorem zeroExec_secretsZero (j : Nat) : (zeroExec j).SecretsZero (fun _ => false) 0 := by
  refine ⟨?_, ?_⟩
  · intro i c m hi _
    change zeroEvs[i]? = some (Ev.recv c m) at hi
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hlt3 : i < 3 := hlt
    interval_cases i
    · change some (Ev.recv 0 ⟨0, 1, 0⟩) = some (Ev.recv c m) at hi
      have hm := Option.some.inj hi
      injection hm with _ hm
      cases hm
      rfl
    · change some (Ev.tick 0 96) = some (Ev.recv c m) at hi
      cases Option.some.inj hi
    · change some (Ev.tick 0 0) = some (Ev.recv c m) at hi
      cases Option.some.inj hi
  · intro i h e a d _ hout
    exact (Bool.false_ne_true hout).elim

/-- Timed inputs agree over the ten prefixes (both empty). -/
theorem secZeroE_lowInputs_eq {a b : Execution} (ha : secZeroE a) (hb : secZeroE b) :
    a.lowInputs (fun _ => false) secWall (fun _ => false) 0 =
      b.lowInputs (fun _ => false) secWall (fun _ => false) 0 := by
  rw [secZeroE_lowInputs ha, secZeroE_lowInputs hb]

/-- Transient starts agree over the ten prefixes (both empty). -/
theorem secZeroE_noiseList_eq {a b : Execution} (ha : secZeroE a) (hb : secZeroE b) :
    a.noiseList = b.noiseList := by
  rw [secZeroE_noiseList ha, secZeroE_noiseList hb]

/-- Timed observations agree over the ten prefixes (both empty). -/
theorem secZeroE_lowOutputs_eq {a b : Execution} (ha : secZeroE a) (hb : secZeroE b) :
    a.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun _ => 0)
        (fun _ => false) 0 =
      b.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun _ => 0)
        (fun _ => false) 0 := by
  rw [secZeroE_lowOutputs ha, secZeroE_lowOutputs hb]

/-- The zeroed match of a secret prefix: the same wall times with fewer or more private ticks. -/
def zeroCounter : Nat → Execution
  | 0 => zeroExec 0
  | 1 => zeroExec 1
  | 5 => zeroExec 3
  | _ => zeroExec 2


end Gabbro.Core.Axiomatic
