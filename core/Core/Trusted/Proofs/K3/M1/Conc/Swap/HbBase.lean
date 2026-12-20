/-
  File:      Core/Trusted/Proofs/K3/M1/Conc/Swap/HbBase.lean
  Subject:   Clean forms and index-swap lemmas behind the happens-before transport of `Hb.lean`.
-/
module

public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Proofs.K3.M1.Conc.Swap.Fold
public import Core.Trusted.Proofs.K3.M1.Conc.Swap.Indep

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun


/-- A clean event: none of the constructors whose synchronisation clauses
    read other indices. -/
def NoSyncForm (e : Ev) : Prop :=
  (∀ h ev a d, e ≠ .access h ev a d) ∧ (∀ c l r, e ≠ .lockAcquire c l r) ∧
  (∀ c l, e ≠ .lockRelease c l) ∧ (∀ c l, e ≠ .lockWait c l) ∧
  (∀ c p, e ≠ .mark c p) ∧ (∀ c p, e ≠ .require c p) ∧
  (∀ c d h a shp, e ≠ .grant c d h a shp) ∧ (∀ c d h shp, e ≠ .share c d h shp) ∧
  (∀ c h d shp, e ≠ .free c h d shp) ∧
  (∀ c b s g o l k p du ly shp, e ≠ .alloc c b s g o l k p du ly shp) ∧
  ∀ c q, e ≠ .ask c q

/-- Untiming preserves the hardware flag. -/
theorem ofHw_untimed_swap (e : Ev) : e.untimed.ofHw = e.ofHw := by
  cases e <;> rfl

/-- An event whose untimed image is a crash is that crash. -/
theorem untimed_crash_swap {e : Ev} (h : e.untimed = .crash) : e = .crash := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  rfl

/-- An event whose untimed image is a spawn is that spawn. -/
theorem untimed_spawn_swap {e : Ev} {c c' d : Nat}
    (h : e.untimed = .spawn c c' d) : e = .spawn c c' d := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  cases h
  rfl

/-- An event whose untimed image is an end of context is that end. -/
theorem untimed_endCtx_swap {e : Ev} {c : Nat}
    (h : e.untimed = .endCtx c) : e = .endCtx c := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  cases h
  rfl

/-- An event whose untimed image is a join is that join. -/
theorem untimed_join_swap {e : Ev} {c c' : Nat}
    (h : e.untimed = .join c c') : e = .join c c' := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  cases h
  rfl

/-- An event whose untimed image is a device write is that device write. -/
theorem untimed_devWrite_swap {e : Ev} {h : Handle} {ev : Event}
    (hu : e.untimed = .devWrite h ev) : e = .devWrite h ev := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at hu
  cases hu
  rfl

/-- An event whose untimed image is a revoke is that revoke. -/
theorem untimed_drainDev_swap {e : Ev} {l : Nat}
    (hu : e.untimed = .drainDev l) : e = .drainDev l := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at hu
  cases hu
  rfl

theorem untimed_revoke_swap {e : Ev} {c : Ctx} {h : Handle}
    (hu : e.untimed = .revoke c h) : e = .revoke c h := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at hu
  cases hu
  rfl

/-- An event whose untimed image is a preempt is that preempt. -/
theorem untimed_preempt_swap {e : Ev} {c c' : Nat} {hs : List Handle}
    (h : e.untimed = .preempt c c' hs) : e = .preempt c c' hs := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  cases h
  rfl

/-- The list lookup at the left of an adjacent pair. -/
theorem getElem?_swap_left {pre suf : List Ev} {a b : Ev} :
    (pre ++ [a, b] ++ suf)[pre.length]? = some a := by
  rw [List.append_assoc, List.getElem?_append_right (l₁ := pre) (i := pre.length) (le_refl _)]
  simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero]

/-- The list lookup at the right of an adjacent pair. -/
theorem getElem?_swap_right {pre suf : List Ev} {a b : Ev} :
    (pre ++ [a, b] ++ suf)[pre.length + 1]? = some b := by
  rw [List.append_assoc,
    List.getElem?_append_right (l₁ := pre) (i := pre.length + 1) (by omega)]
  have h1 : pre.length + 1 - pre.length = 1 := by omega
  rw [h1]
  simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero]

/-- The swap index is an involution. -/
theorem swapIdx_swapIdx (p i : Nat) : swapIdx p (swapIdx p i) = i := by
  have e1 : swapIdx p p = p + 1 := by simp only [swapIdx, ↓reduceIte]
  have e2 : swapIdx p (p + 1) = p := by
    have hne : ¬ (p + 1 = p) := by omega
    simp only [swapIdx, hne, ↓reduceIte]
  by_cases h1 : i = p
  · rw [h1, e1, e2]
  · by_cases h2 : i = p + 1
    · rw [h2, e2, e1]
    · have e3 : swapIdx p i = i := by
        simp only [swapIdx]
        rw [if_neg h1, if_neg h2]
      rw [e3, e3]

/-- The swap index preserves a strict inequality away from the swapped pair. -/
theorem swapIdx_lt {p a b : Nat} (h : a < b) (hpair : ¬ (a = p ∧ b = p + 1)) :
    swapIdx p a < swapIdx p b := by
  by_cases ha1 : a = p
  · by_cases hb1 : b = p
    · omega
    · by_cases hb2 : b = p + 1
      · exact absurd ⟨ha1, hb2⟩ hpair
      · simp only [swapIdx]
        rw [if_pos ha1, if_neg hb1, if_neg hb2]
        omega
  · by_cases ha2 : a = p + 1
    · by_cases hb1 : b = p
      · simp only [swapIdx]
        rw [if_neg ha1, if_pos ha2, if_pos hb1]
        omega
      · by_cases hb2 : b = p + 1
        · omega
        · simp only [swapIdx]
          rw [if_neg ha1, if_pos ha2, if_neg hb1, if_neg hb2]
          omega
    · by_cases hb1 : b = p
      · simp only [swapIdx]
        rw [if_neg ha1, if_neg ha2, if_pos hb1]
        omega
      · by_cases hb2 : b = p + 1
        · simp only [swapIdx]
          rw [if_neg ha1, if_neg ha2, if_neg hb1, if_pos hb2]
          omega
        · simp only [swapIdx]
          rw [if_neg ha1, if_neg ha2, if_neg hb1, if_neg hb2]
          exact h

/-- The swap index is monotone away from the swapped pair. -/
theorem swapIdx_mono {p a b : Nat} (h : a ≤ b) (hpair : ¬ (a = p ∧ b = p + 1)) :
    swapIdx p a ≤ swapIdx p b := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (swapIdx_lt hlt hpair)

/-- The untimed event at a swapped index in the swapped execution is the
    untimed event at the original index. -/
theorem event_swapIdx_map {x : Execution} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {pre suf : List Ev} {f : Ev} {c d d' : Nat} {rd : Bool}
    (hwf : x.WellFormed) (hL : evList x = pre ++ [f, .tick c d rd] ++ suf) :
    ∀ i, i < x.size →
      ((Execution.ofList (pre ++ [.tick c d' rd, f] ++ suf) dom dur).event
        (swapIdx pre.length i)).map Ev.untimed = (x.event i).map Ev.untimed := by
  have hsize : x.size = pre.length + 2 + suf.length := by
    rw [← evList_length hwf, hL]
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hevL : ∀ i, i < x.size → (pre ++ [f, Ev.tick c d rd] ++ suf)[i]? = x.event i := by
    intro i hi
    rw [← hL]
    exact evList_getElem? hwf hi
  intro i hi
  rw [ofList_event]
  by_cases hi1 : i = pre.length
  · subst hi1
    have hσ : swapIdx pre.length pre.length = pre.length + 1 := by
      simp only [swapIdx, ↓reduceIte]
    rw [hσ, getElem?_swap_right]
    have h2 := hevL pre.length hi
    rw [getElem?_swap_left] at h2
    rw [← h2]
  · by_cases hi2 : i = pre.length + 1
    · subst hi2
      have hσ : swapIdx pre.length (pre.length + 1) = pre.length := by
        have hne : ¬ (pre.length + 1 = pre.length) := by omega
        simp only [swapIdx, hne, ↓reduceIte]
      rw [hσ, getElem?_swap_left]
      have h2 := hevL (pre.length + 1) hi
      rw [getElem?_swap_right] at h2
      rw [← h2]
      simp only [Option.map_some, Ev.untimed]
    · have hσ : swapIdx pre.length i = i := by
        simp only [swapIdx]
        rw [if_neg hi1, if_neg hi2]
      rw [hσ]
      have hlt : i < pre.length ∨ pre.length + 1 < i := by omega
      rcases hlt with hlt | hgt
      · have e1 : (pre ++ [f, Ev.tick c d rd] ++ suf)[i]? = pre[i]? := by
          rw [List.append_assoc, List.getElem?_append_left (l₁ := pre) (by omega)]
        have e2 : (pre ++ [Ev.tick c d' rd, f] ++ suf)[i]? = pre[i]? := by
          rw [List.append_assoc, List.getElem?_append_left (l₁ := pre) (by omega)]
        rw [e2, ← e1]
        exact congrArg (fun o => o.map Ev.untimed) (hevL i hi)
      · have e1 : (pre ++ [f, Ev.tick c d rd] ++ suf)[i]? =
            suf[i - (pre.length + 2)]? := by
          rw [List.getElem?_append_right (l₁ := pre ++ [f, Ev.tick c d rd]) (i := i) (by
              simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil]
        have e2 : (pre ++ [Ev.tick c d' rd, f] ++ suf)[i]? =
            suf[i - (pre.length + 2)]? := by
          rw [List.getElem?_append_right (l₁ := pre ++ [Ev.tick c d' rd, f]) (i := i) (by
              simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil]
        rw [e2, ← e1]
        exact congrArg (fun o => o.map Ev.untimed) (hevL i hi)

/-- The event at a swapped index, read untimed, with its context and hardware
    flag, is the original event there. -/
theorem event_swapIdx_some {x : Execution} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {pre suf : List Ev} {f : Ev} {c d d' : Nat} {rd : Bool}
    (hwf : x.WellFormed) (hL : evList x = pre ++ [f, .tick c d rd] ++ suf)
    {i : Nat} {e : Ev} (hev : x.event i = some e) :
    ∃ e', (Execution.ofList (pre ++ [.tick c d' rd, f] ++ suf) dom dur).event
        (swapIdx pre.length i) = some e' ∧
      e'.untimed = e.untimed ∧ e'.ctx = e.ctx ∧ e'.ofHw = e.ofHw := by
  have hi : i < x.size := (hwf.domain i).mp (by rw [hev]; rfl)
  have hmap := event_swapIdx_map (d' := d') (dom := dom) (dur := dur) hwf hL i hi
  rw [hev] at hmap
  have hex : ∃ e', (Execution.ofList (pre ++ [.tick c d' rd, f] ++ suf) dom dur).event
      (swapIdx pre.length i) = some e' := by
    cases h2 : (Execution.ofList (pre ++ [.tick c d' rd, f] ++ suf) dom dur).event
        (swapIdx pre.length i) with
    | none =>
      rw [h2] at hmap
      simp only [Option.map_none, Option.map_some, Option.some.injEq] at hmap
      cases hmap
    | some e' => exact ⟨e', rfl⟩
  obtain ⟨e', hev'⟩ := hex
  have hu : e'.untimed = e.untimed := by
    rw [hev'] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    exact hmap
  refine ⟨e', hev', hu, ?_, ?_⟩
  · rw [← ctx_untimed e', ← ctx_untimed e, hu]
  · rw [← ofHw_untimed_swap e', ← ofHw_untimed_swap e, hu]

end Gabbro.Core.Goal.M1
