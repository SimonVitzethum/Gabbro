module

public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Proofs.K3.M1.Conc.Swap.Fold
public import Core.Trusted.Proofs.K3.M1.Conc.Swap.Indep

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Happens-before under a tick swap (assignment K3-W6b r4): over the clean
  forms of `p_spawnjoin` and `p_preempt` (no access, lock, mark, grant, share,
  free, allocation or ask), happens-before transports along the index swap,
  because every synchronisation clause either follows the indices or names
  the swapped pair, and the named pair is excluded by independence (a spawn
  of the tick's context, or a crash, would happen-before the tick). Program
  order is the index order within a context in both executions.
-/

/-- A clean event: none of the constructors whose synchronisation clauses
    read other indices. -/
def NoSyncForm (e : Ev) : Prop :=
  (∀ h ev a d, e ≠ .access h ev a d) ∧ (∀ c l r, e ≠ .lockAcquire c l r) ∧
  (∀ c l, e ≠ .lockRelease c l) ∧ (∀ c l, e ≠ .lockWait c l) ∧
  (∀ c p, e ≠ .mark c p) ∧ (∀ c p, e ≠ .require c p) ∧
  (∀ c d h a, e ≠ .grant c d h a) ∧ (∀ c d h, e ≠ .share c d h) ∧
  (∀ c h d, e ≠ .free c h d) ∧
  (∀ c b s g o l k p du ly, e ≠ .alloc c b s g o l k p du ly) ∧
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

/-- Happens-before transports along a tick swap over clean forms, away from
    the swapped pair itself. -/
theorem hb_swapIdx {x : Execution} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {pre suf : List Ev} {f e₀ : Ev} {c d d' : Nat} {rd : Bool}
    (hwf : x.WellFormed) (hL : evList x = pre ++ [f, .tick c d rd] ++ suf)
    (hhandoff : x.handoff = canonicalHandoff x.event)
    (hform : ∀ i e, x.event i = some e → NoSyncForm e)
    (hindep : TickSwapIndep f (.tick c d rd))
    {a b : Nat} (h : Hb x a b) (ha : a < x.size) (hb : b < x.size) :
    Hb (Execution.ofList (pre ++ [.tick c d' rd, f] ++ suf) dom dur)
      (swapIdx pre.length a) (swapIdx pre.length b) := by
  have hsize : x.size = pre.length + 2 + suf.length := by
    rw [← evList_length hwf, hL]
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hevL : ∀ i, i < x.size → (pre ++ [f, Ev.tick c d rd] ++ suf)[i]? = x.event i := by
    intro i hi
    rw [← hL]
    exact evList_getElem? hwf hi
  have hf_ev : x.event pre.length = some f := by
    have h1 := hevL pre.length (by omega)
    rw [getElem?_swap_left] at h1
    exact h1.symm
  have ht_ev : x.event (pre.length + 1) = some (.tick c d rd) := by
    have h1 := hevL (pre.length + 1) (by omega)
    rw [getElem?_swap_right] at h1
    exact h1.symm
  have hσev : ∀ i, i < x.size →
      ((Execution.ofList (pre ++ [Ev.tick c d' rd, f] ++ suf) dom dur).event
        (swapIdx pre.length i)).map Ev.untimed = (x.event i).map Ev.untimed := by
    intro i hi
    have hσi : swapIdx pre.length i =
        if i = pre.length then pre.length + 1
        else if i = pre.length + 1 then pre.length else i := rfl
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
  have hσev_some : ∀ {i : Nat} {e : Ev}, x.event i = some e →
      ∃ e', (Execution.ofList (pre ++ [Ev.tick c d' rd, f] ++ suf) dom dur).event
          (swapIdx pre.length i) = some e' ∧
        e'.untimed = e.untimed ∧ e'.ctx = e.ctx ∧ e'.ofHw = e.ofHw := by
    intro i e hev
    have hi : i < x.size := (hwf.domain i).mp (by rw [hev]; rfl)
    have hmap := hσev i hi
    rw [hev] at hmap
    have hex : ∃ e', (Execution.ofList (pre ++ [Ev.tick c d' rd, f] ++ suf) dom dur).event
        (swapIdx pre.length i) = some e' := by
      cases h2 : (Execution.ofList (pre ++ [Ev.tick c d' rd, f] ++ suf) dom dur).event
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
  have hσlt : ∀ {u v : Nat}, u < v → ¬ (u = pre.length ∧ v = pre.length + 1) →
      swapIdx pre.length u < swapIdx pre.length v := fun h1 h2 => swapIdx_lt h1 h2
  have hσcrash : ∀ {k : Nat}, x.event k = some .crash →
      swapIdx pre.length k = k ∧
      (Execution.ofList (pre ++ [Ev.tick c d' rd, f] ++ suf) dom dur).event k = some .crash := by
    intro k hk
    have hk1 : k ≠ pre.length := by
      intro hh
      rw [hh] at hk
      rw [hf_ev] at hk
      cases hk
      exact hindep.2.1 rfl
    have hk2 : k ≠ pre.length + 1 := by
      intro hh
      rw [hh] at hk
      rw [ht_ev] at hk
      cases hk
    have hσk : swapIdx pre.length k = k := by
      simp only [swapIdx]
      rw [if_neg hk1, if_neg hk2]
    refine ⟨hσk, ?_⟩
    have hklt : k < x.size := (hwf.domain k).mp (by rw [hk]; rfl)
    have hmap := hσev k hklt
    rw [hσk, hk] at hmap
    cases hev' : (Execution.ofList (pre ++ [Ev.tick c d' rd, f] ++ suf) dom dur).event k with
    | none =>
      rw [hev'] at hmap
      simp only [Option.map_none, Option.map_some, reduceCtorEq] at hmap
    | some e' =>
      rw [hev'] at hmap
      simp only [Option.map_some, Option.some.injEq] at hmap
      have heq : e' = .crash := untimed_crash_swap hmap
      subst heq
      rfl
  induction h with
  | @po i j hpo =>
    have hlt : i < j := hwf.hbForward i j (Hb.po hpo)
    have hei : ∃ e, x.event i = some e := by
      have h1 : (x.event i).isSome = true := (hwf.domain i).mpr ha
      cases hev : x.event i with
      | none =>
        rw [hev] at h1
        cases h1
      | some e => exact ⟨e, rfl⟩
    have hej : ∃ e, x.event j = some e := by
      have h1 : (x.event j).isSome = true := (hwf.domain j).mpr hb
      cases hev : x.event j with
      | none =>
        rw [hev] at h1
        cases h1
      | some e => exact ⟨e, rfl⟩
    obtain ⟨ea, hea⟩ := hei
    obtain ⟨eb, heb⟩ := hej
    have hctxeq : ea.ctx = eb.ctx := hwf.poSameCtx i j ea eb hpo hea heb
    obtain ⟨hofa, hofb⟩ := hwf.poProgram i j ea eb hpo hea heb
    have hpair : ¬ (i = pre.length ∧ j = pre.length + 1) := by
      rintro ⟨rfl, rfl⟩
      rw [hf_ev] at hea
      rw [ht_ev] at heb
      cases hea
      cases heb
      exact hindep.1 hctxeq
    obtain ⟨ea', hyeva, -, hctxa, hofa'⟩ := hσev_some hea
    obtain ⟨eb', hyevb, -, hctxb, hofb'⟩ := hσev_some heb
    refine Hb.po ⟨hσlt hlt hpair, ea', eb', hyeva, hyevb, ?_, ?_, ?_⟩
    · rw [hctxa, hctxb]; exact hctxeq
    · rw [hofa']; exact hofa
    · rw [hofb']; exact hofb
  | @sw i j hsw =>
    rcases hsw with hacc | hho | hspawn | hend | hpre
    · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hev1, -⟩ := hacc
      exact ((hform i _ hev1).1 h1 e1 a1 d1 rfl).elim
    · rw [hhandoff] at hho
      obtain ⟨hlt, hcl⟩ := hho
      rcases hcl with hlock | hmark | hgrant | hcrashin | hshare | hfree | hask |
        hcrashout | hlockwait
      · obtain ⟨c1, c2, l, rank, hev1, -⟩ := hlock
        exact ((hform i _ hev1).2.2.1 c1 l rfl).elim
      · obtain ⟨c1, c2, pp, hev1, -⟩ := hmark
        exact ((hform i _ hev1).2.2.2.2.1 c1 pp rfl).elim
      · obtain ⟨c1, dd, hh, aa, e, hev1, -⟩ := hgrant
        exact ((hform i _ hev1).2.2.2.2.2.2.1 c1 dd hh aa rfl).elim
      · obtain ⟨⟨e, hev1⟩, hev2⟩ := hcrashin
        have hpair : ¬ (i = pre.length ∧ j = pre.length + 1) := by
          rintro ⟨rfl, rfl⟩
          rw [ht_ev] at hev2
          cases hev2
        obtain ⟨hσj, hyevj⟩ := hσcrash hev2
        obtain ⟨ea', hyeva, -, -, -⟩ := hσev_some hev1
        refine Hb.sw (Or.inr (Or.inl ⟨hσlt hlt hpair,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨ea', hyeva⟩, ?_⟩)))⟩))
        rw [hσj]
        exact hyevj
      · obtain ⟨c1, dd, hh, e, hev1, -⟩ := hshare
        exact ((hform i _ hev1).2.2.2.2.2.2.2.1 c1 dd hh rfl).elim
      · obtain ⟨c1, hh, dd, _, _, _, _, _, _, _, _, _, _, _, _, hev1, -⟩ := hfree
        exact ((hform i _ hev1).2.2.2.2.2.2.2.2.1 c1 hh dd rfl).elim
      · obtain ⟨c1, qq, mm, hev1, -⟩ := hask
        exact ((hform i _ hev1).2.2.2.2.2.2.2.2.2.2 c1 qq rfl).elim
      · obtain ⟨hev1, ⟨e, hev2⟩⟩ := hcrashout
        have hpair : ¬ (i = pre.length ∧ j = pre.length + 1) := by
          rintro ⟨rfl, rfl⟩
          rw [hf_ev] at hev1
          cases hev1
          exact hindep.2.1 rfl
        obtain ⟨hσi, hyevi⟩ := hσcrash hev1
        obtain ⟨eb', hyevb, -, -, -⟩ := hσev_some hev2
        refine Hb.sw (Or.inr (Or.inl ⟨hσlt hlt hpair,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨?_, ⟨eb', hyevb⟩⟩)))))))⟩))
        rw [hσi]
        exact hyevi
      · obtain ⟨c1, c2, l, hev1, -⟩ := hlockwait
        exact ((hform i _ hev1).2.2.2.1 c1 l rfl).elim
    · obtain ⟨c0, c', d0, e, hlt, hev1, hev2, hctxe, hofe⟩ := hspawn
      have hpair : ¬ (i = pre.length ∧ j = pre.length + 1) := by
        rintro ⟨rfl, rfl⟩
        rw [hf_ev] at hev1
        rw [ht_ev] at hev2
        have hfeq : f = .spawn c0 c' d0 := Option.some.inj hev1
        have heq : e = .tick c d rd := (Option.some.inj hev2).symm
        subst heq
        exact absurd hctxe.symm (hindep.2.2.1 c0 c' d0 hfeq)
      obtain ⟨ea', hyeva, hu1, -, -⟩ := hσev_some hev1
      obtain ⟨eb', hyevb, hu2, hctxb, hofb⟩ := hσev_some hev2
      have hea' : ea' = .spawn c0 c' d0 := untimed_spawn_swap hu1
      refine Hb.sw (Or.inr (Or.inr (Or.inl ⟨c0, c', d0, eb', hσlt hlt hpair,
        ?_, hyevb, ?_, ?_⟩)))
      · rw [hea'] at hyeva
        exact hyeva
      · rw [hctxb]
        exact hctxe
      · rw [hofb]
        exact hofe
    · obtain ⟨c0, c', hev1, hev2, hlt⟩ := hend
      have hpair : ¬ (i = pre.length ∧ j = pre.length + 1) := by
        rintro ⟨rfl, rfl⟩
        rw [ht_ev] at hev2
        cases hev2
      obtain ⟨ea', hyeva, hu1, -, -⟩ := hσev_some hev1
      obtain ⟨eb', hyevb, hu2, -, -⟩ := hσev_some hev2
      have hea' : ea' = .endCtx c' := untimed_endCtx_swap hu1
      have heb' : eb' = .join c0 c' := untimed_join_swap hu2
      refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c', ?_, ?_, hσlt hlt hpair⟩))))
      · rw [hea'] at hyeva
        exact hyeva
      · rw [heb'] at hyevb
        exact hyevb
    · obtain ⟨hlt, hpre1 | hpre2⟩ := hpre
      · obtain ⟨c0, c', hs, e, hevpre, heve, hdisj⟩ := hpre1
        have hpair : ¬ (i = pre.length ∧ j = pre.length + 1) := by
          rintro ⟨rfl, rfl⟩
          rw [ht_ev] at hevpre
          cases hevpre
        rcases hdisj with ⟨hctxe, hofe⟩ | ⟨c1, hh, aa, rfl⟩ | ⟨c1, hh, rfl⟩
        · obtain ⟨ea', hyeva, hu1, hctxa, hofa⟩ := hσev_some heve
          obtain ⟨eb', hyevb, hu2, hctxb, hofb⟩ := hσev_some hevpre
          have heb' : eb' = .preempt c0 c' hs := untimed_preempt_swap hu2
          refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr ⟨hσlt hlt hpair,
            Or.inl ⟨c0, c', hs, ea', ?_, hyeva, Or.inl ⟨?_, ?_⟩⟩⟩))))
          · rw [heb'] at hyevb
            exact hyevb
          · rw [hctxa]
            exact hctxe
          · rw [hofa]
            exact hofe
        · exact ((hform i _ heve).2.2.2.2.2.2.1 c1 c' hh aa rfl).elim
        · exact ((hform i _ heve).2.2.2.2.2.2.2.1 c1 c' hh rfl).elim
      · obtain ⟨c0, c', hs, c'', hevpre, hevjoin⟩ := hpre2
        have hpair : ¬ (i = pre.length ∧ j = pre.length + 1) := by
          rintro ⟨rfl, rfl⟩
          rw [ht_ev] at hevjoin
          cases hevjoin
        obtain ⟨ea', hyeva, hu1, -, -⟩ := hσev_some hevpre
        obtain ⟨eb', hyevb, hu2, -, -⟩ := hσev_some hevjoin
        have hea' : ea' = .preempt c0 c' hs := untimed_preempt_swap hu1
        have heb' : eb' = .join c'' c' := untimed_join_swap hu2
        refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr ⟨hσlt hlt hpair,
          Or.inr ⟨c0, c', hs, c'', ?_, ?_⟩⟩))))
        · rw [hea'] at hyeva
          exact hyeva
        · rw [heb'] at hyevb
          exact hyevb
  | @trans i j k h1 h2 ih1 ih2 =>
    have hjlt : j < x.size := by
      have h1 := hwf.hbForward j k h2
      omega
    exact Hb.trans (ih1 ha hjlt) (ih2 hjlt hb)

end Gabbro.Core.Goal.M1
