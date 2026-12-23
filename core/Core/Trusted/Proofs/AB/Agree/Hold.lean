module

public import Core.Trusted.Proofs.AB.Agree.Budget

/-
  A and B agree on hold-time limits. B counts, while a context holds a lock it acquired at `i`, the ticks of
  every context in the holder's domain at `i`. Up to the last such tick the lock stays held in A and is not
  acquired again, so A's hold time measured in the domain of the acquisition bounds their durations.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem apply_acquired_other {l : Lock} (s : State) (r : Step) (h : ∀ c rank, r ≠ .lockAcquire c l rank)
    (hres : ∀ snap : Snap, r ≠ .restore snap) :
    (Step.apply s r).acquiredAt l = s.acquiredAt l ∧ (Step.apply s r).acquiredDom l = s.acquiredDom l := by
  cases r with
  | lockAcquire c l' rank =>
    have hne : l ≠ l' := fun he => by subst he; exact h c rank rfl
    constructor
    · show (if l = l' then _ else s.acquiredAt l) = _
      rw [if_neg hne]
    · show (if l = l' then _ else s.acquiredDom l) = _
      rw [if_neg hne]
  | restore snap => exact absurd rfl (hres snap)
  | _ => exact ⟨rfl, rfl⟩

/-- The time and domain of the last acquisition of a lock stay over steps that do not acquire it. -/
theorem acquired_stable (s₀ : State) (run : Run) (l : Lock) (m : Nat)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ d, m + d ≤ run.length → (∀ k, m ≤ k → k < m + d → ∀ c rank, run[k]? ≠ some (.lockAcquire c l rank)) →
      (s₀.after (run.take (m + d))).acquiredAt l = (s₀.after (run.take m)).acquiredAt l ∧
        (s₀.after (run.take (m + d))).acquiredDom l = (s₀.after (run.take m)).acquiredDom l := by
  intro d
  induction d with
  | zero => intro _ _; exact ⟨rfl, rfl⟩
  | succ d ih =>
    intro hd hnone
    have hn : m + d < run.length := by omega
    rw [show m + (d + 1) = m + d + 1 from rfl, after_succ s₀ run hn]
    have ho := apply_acquired_other (s₀.after (run.take (m + d))) run[m + d]
      (fun c rank he => hnone (m + d) (by omega) (by omega) c rank (by rw [List.getElem?_eq_getElem hn, he]))
      (fun snap heq => hres snap (List.mem_of_getElem? (by rw [List.getElem?_eq_getElem hn, heq])))
    rw [ho.1, ho.2]
    exact ih (by omega) fun k h1 h2 => hnone k h1 (by omega)

theorem map_eq_on {f g : Nat → Nat} : ∀ l : List Nat, (∀ i ∈ l, f i = g i) → l.map f = l.map g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
    intro h
    rw [List.map_cons, List.map_cons, h a (List.mem_cons.mpr (Or.inl rfl)),
      ih fun i hi => h i (List.mem_cons.mpr (Or.inr hi))]

/-- The reading of a run of A keeps every hold-time limit A keeps. -/
theorem agree_holdWithin {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    HoldWithin (readX dom dR ua run) decl.holdLimit := by
  intro i c l rank lim he hlim
  refine ⟨fun ks hnd hks => ?_, fun j d shp hij hej hncj hnrj => ?_⟩
  rotate_left
  · have hld := hR.guar.lockDiscipline
    have hri : run[i]? = some (.lockAcquire c l rank) := run_acquire_of he
    obtain ⟨hjl, hsj⟩ := reading_at (hej : (readRun (State.empty dom dR) [] run)[j]? = _)
    have hrj : run[j] = .switchDomain c d shp := by
      revert hsj
      generalize run[j] = st
      intro hsj
      cases st with
      | switchDomain c' d' => cases hsj; rfl
      | _ => cases hsj
    have hnc' : ∀ t, i < t → t < j → run[t]? ≠ some .crash ∧ run[t]? ≠ some .crashWarm := by
      intro t h1 h2
      have hiS : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true := by
        rw [show (readRun (State.empty dom dR) [] run)[i]? = _ from he]; rfl
      have hjS : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true := by
        rw [show (readRun (State.empty dom dR) [] run)[j]? = _ from hej]; rfl
      constructor
      · intro hc
        exact hncj (crash_between_of hij hiS hjS ⟨t, h1, h2, Or.inl hc⟩)
      · intro hc
        exact hncj (crash_between_of hij hiS hjS ⟨t, h1, h2, Or.inr hc⟩)
    have hnr' : ∀ t, i < t → t < j → run[t]? ≠ some (.lockRelease c l) :=
      fun t h1 h2 hr => hnrj t h1 h2 (reading_at_step (s₀ := State.empty dom dR) hr)
    have hheld := held_forward hld (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hri hij (Nat.le_of_lt hjl) hnc' hnr'
    exact (allSteps_at hR.guar.boundsMet hjl).2.2 c d shp hrj l lim rank hlim hheld
  · have hld := hR.guar.lockDiscipline
    have hso := agree_spawnsConfined (ua := ua) (dR := dR) (dom := dom) hR.guar.confinement hR.guar.outsideCleared (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
    have hri := run_acquire_of he
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hst : ((State.empty dom dR).after (run.take i)).started c = true := by
      have ho := allSteps_at hR.origin hil
      rw [List.getElem?_eq_getElem hil] at hri
      rw [Option.some.inj hri] at ho
      rcases ho with ⟨c0, hs, _, _, hc, _⟩ | ho | ⟨hT, _⟩
      · have : c = c0 := hc
        rw [this]
        exact hs
      · exact ho.elim
      · cases hT
    have hri : run[i]? = some (.lockAcquire c l rank) := run_acquire_of he
    have hdi := domainAt_of (ua := ua) hR.origin hR.guar.confinement hR.guar.outsideCleared (hR.guar.faithful hR.coh)
      (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
      (he : (readRun (State.empty dom dR) [] run)[i]? = _) rfl rfl hst
    let dm0 := ((State.empty dom dR).after (run.take i)).dom c
    let g := chargeOf (readX dom dR ua run) (tickDom dom dR run) dm0
    have hmap : ∀ k ∈ ks, ((readX dom dR ua run).event k).elim 0 Ev.archDuration = g k := by
      intro k hk
      obtain ⟨⟨e, dm, hek, hdc, hdk⟩, _, _, _⟩ := hks k hk
      have hdm : dm0 = dm := domainAt_unique hR.wf hso hdi hdc
      show ((readX dom dR ua run).event k).elim 0 Ev.archDuration = chargeOf (readX dom dR ua run) (tickDom dom dR run) dm0 k
      unfold chargeOf
      rw [hek]
      cases e with
      | tick c' dd rd =>
        have htd := domainAt_unique hR.wf hso (tickDom_domainAt hR k c' dd rd hek) hdk
        show dd = if tickDom dom dR run k = dm0 then dd else 0
        rw [if_pos (htd.trans hdm.symm)]
      | spec c' pc n cell w sc ds => rfl
      | _ => rfl
    rw [map_eq_on ks hmap]
    let p : Nat → Bool := fun i => (((readX dom dR ua run).event i).bind Ev.tickOf).isSome
    rw [sum_filter_zero (p := p) ks (fun k _ hp => by
      show chargeOf (readX dom dR ua run) (tickDom dom dR run) dm0 k = 0
      unfold chargeOf
      revert hp
      show (((readX dom dR ua run).event k).bind Ev.tickOf).isSome = false → _
      cases hev : (readX dom dR ua run).event k with
      | none => intro _; rfl
      | some e =>
        cases e with
        | tick c' dd => intro h; cases h
        | _ => intro _; rfl)]
    by_cases hT0 : ks.filter p = []
    · rw [hT0]
      exact Nat.zero_le _
    obtain ⟨_, K, _, hKT, _, hbound, _⟩ := stretch_of (fun _ => True) (ks.filter p) hT0 (fun _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial)
    have hKks := (List.mem_filter.mp hKT).1
    have hpK := (List.mem_filter.mp hKT).2
    obtain ⟨⟨eK, _, heK, _, _⟩, hiK, hncK, hnrK⟩ := hks K hKks
    have hKl : K < run.length := (reading_at (heK : (readRun (State.empty dom dR) [] run)[K]? = _)).1
    -- the event at `K` is a tick, so neither a crash nor a release
    have hKnot : ∀ e', (readX dom dR ua run).event K = some e' → e'.tickOf.isSome = true := by
      intro e' h'
      have : p K = (e'.tickOf).isSome := by
        show (((readX dom dR ua run).event K).bind Ev.tickOf).isSome = _
        rw [h']
        rfl
      rw [← this]
      exact hpK
    have hnc' : ∀ t, i < t → t < K + 1 → run[t]? ≠ some .crash ∧ run[t]? ≠ some .crashWarm := by
      intro t h1 h2
      have hiS : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true := by
        rw [show (readRun (State.empty dom dR) [] run)[i]? = _ from he]; rfl
      have hKS : ((readRun (State.empty dom dR) [] run)[K]?).isSome = true := by
        rw [show (readRun (State.empty dom dR) [] run)[K]? = _ from heK]; rfl
      constructor
      · intro hc
        rcases Nat.lt_or_ge t K with htK | htK
        · exact hncK (crash_between_of hiK hiS hKS ⟨t, h1, htK, Or.inl hc⟩)
        · have htK' : t = K := by omega
          subst htK'
          have := hKnot .crash (crash_reading.mp hc)
          cases this
      · intro hc
        rcases Nat.lt_or_ge t K with htK | htK
        · exact hncK (crash_between_of hiK hiS hKS ⟨t, h1, htK, Or.inr hc⟩)
        · have htK' : t = K := by omega
          subst htK'
          have := hKnot .crashWarm (crashWarm_reading.mp hc)
          cases this
    have hnr' : ∀ t, i < t → t < K + 1 → run[t]? ≠ some (.lockRelease c l) := by
      intro t h1 h2 hr
      have het := reading_at_step (s₀ := State.empty dom dR) hr
      rcases Nat.lt_or_ge t K with htK | htK
      · exact hnrK t h1 htK het
      · have htK' : t = K := by omega
        subst htK'
        have := hKnot _ het
        cases this
    have hheld := held_forward hld (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hri (by omega : i < K + 1) (by omega) hnc' hnr'
    -- no acquisition of the lock between `i` and `K`
    have hnoacq : ∀ a, i + 1 ≤ a → a < i + 1 + (K - i) → ∀ c' r', run[a]? ≠ some (.lockAcquire c' l r') := by
      intro a h1 h2 c' r' ha
      have hal : a < run.length := (List.getElem?_eq_some_iff.mp ha).1
      have hfa := held_forward hld (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hri (by omega : i < a) (Nat.le_of_lt hal)
        (fun t t1 t2 => hnc' t t1 (by omega)) (fun t t1 t2 => hnr' t t1 (by omega))
      have hd := allSteps_at hld hal
      rw [List.getElem?_eq_getElem hal] at ha
      rw [Option.some.inj ha] at hd
      rw [hd.2.1] at hfa
      cases hfa
    have hstab := acquired_stable (State.empty dom dR) run l (i + 1) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (K - i) (by omega) hnoacq
    rw [show i + 1 + (K - i) = K + 1 by omega] at hstab
    have hacq : ((State.empty dom dR).after (run.take (i + 1))).acquiredAt l =
          ((State.empty dom dR).after (run.take i)).archElapsed dm0 ∧
        ((State.empty dom dR).after (run.take (i + 1))).acquiredDom l = dm0 := by
      rw [after_succ _ run hil]
      rw [List.getElem?_eq_getElem hil] at hri
      rw [Option.some.inj hri]
      constructor
      · show (if l = l then _ else _) = _
        rw [if_pos rfl]
      · show (if l = l then _ else _) = _
        rw [if_pos rfl]
    have hB := (allSteps_at hR.guar.boundsMet hKl).2.1 l lim c rank hlim
    rw [← after_succ _ run hKl] at hB
    have hA := (hB hheld).2
    rw [hstab.1, hstab.2, hacq.1, hacq.2, arch_read dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (K + 1) (by omega) dm0,
      arch_read dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (by omega) dm0] at hA
    have hs := sum_le_range g i (K + 1) (by omega) (ks.filter p) (hnd.filter p)
      (fun x hx => ⟨by have := (hks x (List.mem_filter.mp hx).1).2.1; omega,
        by have := (hbound x hx).2; omega⟩)
    have e1 : ((List.range (K + 1)).map (chargeOf (readX dom dR ua run) (tickDom dom dR run) dm0)).sum =
        ((List.range (K + 1)).map g).sum := rfl
    have e2 : ((List.range i).map (chargeOf (readX dom dR ua run) (tickDom dom dR run) dm0)).sum =
        ((List.range i).map g).sum := rfl
    rw [e1, e2] at hA
    omega

end Gabbro.Core.AB
