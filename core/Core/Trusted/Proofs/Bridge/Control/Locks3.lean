module

public import Core.Trusted.Proofs.Bridge.Control.Locks2

/-
  `LockInv` across an acquisition of a free, never acquired lock and across a release by the holder.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

theorem acq_locks {s : State} {c0 l0 k0 : Nat} (hfree : s.locks l0 = none) (l : Nat) :
    (Step.apply s (.lockAcquire c0 l0 k0)).locks l = if l = l0 then some (c0, k0) else s.locks l := by
  show upd s.locks l0 (if s.locks l0 = none then some (c0, k0) else s.locks l0) l = _
  rw [if_pos hfree]
  rfl

theorem rel_locks {s : State} {c0 l0 : Nat} (l : Nat) :
    (Step.apply s (.lockRelease c0 l0)).locks l = if l = l0 then none else s.locks l := rfl

theorem lockInv_acquire {P : List Ev} {rd : Reader} {k : Book} {c0 l0 k0 : Nat} (hl : LockInv P rd k)
    (hfree : rd.state.locks l0 = none) (hnew : l0 ∉ k.lockNames)
    (hrank : ∀ l' r', rd.state.locks l' = some (c0, r') → r' < k0) :
    LockInv (P ++ [rd.event (.lockAcquire c0 l0 k0)]) (rd.next P.length (.lockAcquire c0 l0 k0))
      (k.update (.lockAcquire c0 l0 k0)) := by
  have hlocks := acq_locks (c0 := c0) (k0 := k0) hfree
  have hlast : (P ++ [rd.event (.lockAcquire c0 l0 k0)])[P.length]? = some (Ev.lockAcquire c0 l0 k0) :=
    get_append_len
  have hnrel : ∀ c l, Ev.lockAcquire c0 l0 k0 ≠ Ev.lockRelease c l := fun c l h => by cases h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l c r' hs
    change (Step.apply rd.state (.lockAcquire c0 l0 k0)).locks l = _ at hs
    rw [hlocks] at hs
    split at hs
    · next hll =>
        subst hll
        cases hs
        refine ⟨P.length, by rw [len_append_one]; exact Nat.lt_succ_self _, hlast, ?_⟩
        intro t hat htl
        rw [len_append_one] at htl
        exact absurd htl (by omega)
    · obtain ⟨a, ha, hacq, hrel⟩ := hl.held l c r' hs
      exact ⟨a, by rw [len_append_one]; exact Nat.lt_succ_of_lt ha, by rw [get_append_lt ha]; exact hacq,
        noRel_ext hrel (hnrel c l)⟩
  · intro a c l r' ha
    rcases get_append_cases ha with ⟨_, ha'⟩ | ⟨_, heq⟩
    · exact lockNames_update (hl.named a c l r' ha')
    · cases heq
      exact List.Mem.head _
  · intro a b c c' l r1 r2 ha hb
    rcases get_append_cases ha with ⟨_, ha'⟩ | ⟨rfl, heq⟩ <;>
      rcases get_append_cases hb with ⟨_, hb'⟩ | ⟨rfl, heq'⟩
    · exact hl.once a b c c' l r1 r2 ha' hb'
    · cases heq'
      exact absurd (hl.named a c l0 r1 ha') hnew
    · cases heq
      exact absurd (hl.named b c' l0 r2 hb') hnew
    · rfl
  · intro a c l r' _ ha hno
    rcases get_append_cases ha with ⟨hal, ha'⟩ | ⟨_, heq⟩
    · have hs := hl.live a c l r' hal ha' (noRel_restrict hno)
      change (Step.apply rd.state (.lockAcquire c0 l0 k0)).locks l = _
      rw [hlocks]
      have hne : l ≠ l0 := by
        intro hll
        rw [hll, hfree] at hs
        cases hs
      rw [if_neg hne]
      exact hs
    · cases heq
      change (Step.apply rd.state (.lockAcquire c0 l0 k0)).locks l0 = _
      rw [hlocks, if_pos rfl]
  · intro i c l rank hi
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨rfl, heq⟩
    · obtain ⟨hnot, hrk⟩ := hl.acq i c l rank hi'
      refine ⟨fun hh => hnot ((hl_append (Nat.le_of_lt hil)).mp hh), ?_⟩
      intro s l' r' hs hsa hh
      rw [get_append_lt (Nat.lt_trans hs hil)] at hsa
      exact hrk s l' r' hs hsa ((hl_append (Nat.le_of_lt hil)).mp hh)
    · cases heq
      refine ⟨?_, ?_⟩
      · rintro ⟨a, rank', ha, hacq, _⟩
        rw [get_append_lt ha] at hacq
        exact hnew (hl.named a c0 l0 rank' hacq)
      · intro s l' r' hs hsa hh
        rw [get_append_lt hs] at hsa
        obtain ⟨a', rank'', ha', hacq', hrel'⟩ := (hl_append (Nat.le_refl _)).mp hh
        have hsame := hl.once s a' c0 c0 l' r' rank'' hsa hacq'
        subst hsame
        exact hrank l' r' (hl.live s c0 l' r' hs hsa hrel')
  · intro i c l hi
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨_, heq⟩
    · exact (hl_append (Nat.le_of_lt hil)).mpr (hl.rel i c l hi')
    · cases heq

theorem lockInv_release {P : List Ev} {rd : Reader} {k : Book} {c0 l0 r0 : Nat} (hl : LockInv P rd k)
    (hown : rd.state.locks l0 = some (c0, r0)) :
    LockInv (P ++ [rd.event (.lockRelease c0 l0)]) (rd.next P.length (.lockRelease c0 l0))
      (k.update (.lockRelease c0 l0)) := by
  have hlast : (P ++ [rd.event (.lockRelease c0 l0)])[P.length]? = some (Ev.lockRelease c0 l0) :=
    get_append_len
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l c r' hs
    change (Step.apply rd.state (.lockRelease c0 l0)).locks l = _ at hs
    rw [rel_locks] at hs
    split at hs
    · cases hs
    · next hne =>
        obtain ⟨a, ha, hacq, hrel⟩ := hl.held l c r' hs
        refine ⟨a, by rw [len_append_one]; exact Nat.lt_succ_of_lt ha, by rw [get_append_lt ha]; exact hacq,
          noRel_ext hrel ?_⟩
        intro h
        cases h
        exact hne rfl
  · intro a c l r' ha
    rcases get_append_cases ha with ⟨_, ha'⟩ | ⟨_, heq⟩
    · exact lockNames_update (hl.named a c l r' ha')
    · cases heq
  · intro a b c c' l r1 r2 ha hb
    rcases get_append_cases ha with ⟨_, ha'⟩ | ⟨_, heq⟩
    · rcases get_append_cases hb with ⟨_, hb'⟩ | ⟨_, heq'⟩
      · exact hl.once a b c c' l r1 r2 ha' hb'
      · cases heq'
    · cases heq
  · intro a c l r' _ ha hno
    rcases get_append_cases ha with ⟨hal, ha'⟩ | ⟨_, heq⟩
    · have hs := hl.live a c l r' hal ha' (noRel_restrict hno)
      change (Step.apply rd.state (.lockRelease c0 l0)).locks l = _
      rw [rel_locks]
      split
      · next hll =>
          subst hll
          rw [hown] at hs
          cases hs
          exact absurd hlast (hno P.length hal (by rw [len_append_one]; exact Nat.lt_succ_self _))
      · exact hs
    · cases heq
  · intro i c l rank hi
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨_, heq⟩
    · obtain ⟨hnot, hrk⟩ := hl.acq i c l rank hi'
      refine ⟨fun hh => hnot ((hl_append (Nat.le_of_lt hil)).mp hh), ?_⟩
      intro s l' r' hs hsa hh
      rw [get_append_lt (Nat.lt_trans hs hil)] at hsa
      exact hrk s l' r' hs hsa ((hl_append (Nat.le_of_lt hil)).mp hh)
    · cases heq
  · intro i c l hi
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨rfl, heq⟩
    · exact (hl_append (Nat.le_of_lt hil)).mpr (hl.rel i c l hi')
    · cases heq
      obtain ⟨a, ha, hacq, hrel⟩ := hl.held l0 c0 r0 hown
      exact (hl_append (Nat.le_refl _)).mpr ⟨a, r0, ha, hacq, hrel⟩

end Gabbro.Core.Bridge
