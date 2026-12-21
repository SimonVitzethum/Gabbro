module

public import Core.Trusted.Proofs.AB.Agree.Lock
public import Core.Trusted.Proofs.AB.Run.Steps
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-
  A and B agree on budgets. The domain B finds for a context at an event is unique once every context is
  spawned once per start; so a tick B counts for a domain is a tick A charges to it. The ticks of any set of
  events without a crash between them lie in one stretch of the run without a crash, and A's architectural
  elapsed time of the domain grows over that stretch by at least their durations.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The domain a context starts in, as B sees it at an event, is unique when every context is spawned once
    per start. -/
theorem startDomainAt_unique {x : Execution} {dev : Ctx → Bool} (hso : SpawnsConfined x dev) {c : Ctx} {i d d' : Nat}
    (h1 : x.StartDomainAt c i d) (h2 : x.StartDomainAt c i d') : d = d' := by
  rcases h1 with ⟨s, c0, hs, hsi, hl⟩ | ⟨hn, h0⟩
  · rcases h2 with ⟨s', c0', hs', hs'i, hl'⟩ | ⟨hn', _⟩
    · by_cases hss : s = s'
      · subst hss
        rw [hs] at hs'
        cases hs'
        rfl
      · rcases hso.2.1 s s' c0 c0' c d d' hs hs' hss with ⟨k, _, h1, h2⟩ | ⟨k, _, h1, h2⟩
        · exact (hl s' c0' d' hs' (Hb.trans h1 h2) hs'i).elim
        · exact (hl' s c0 d hs (Hb.trans h1 h2) hsi).elim
    · exact (hn' s c0 d hs hsi).elim
  · rcases h2 with ⟨s', c0', hs', hs'i, _⟩ | ⟨_, h0'⟩
    · exact (hn s' c0' d' hs' hs'i).elim
    · rw [← h0, h0']

/-- The domain of a context at an event, as B reads it, is unique when every context is spawned once per
    start. -/
theorem domainAt_unique {x : Execution} (wf : x.WellFormed) {dev : Ctx → Bool} (hso : SpawnsConfined x dev) {c : Ctx} {i d d' : Nat}
    (h1 : x.DomainAt c i d) (h2 : x.DomainAt c i d') : d = d' := by
  rcases h1 with ⟨s, _shp, hsi, hs, hnc, hlast⟩ | ⟨hall, hst⟩
  · rcases h2 with ⟨s', _shp', hs'i, hs', hnc', hlast'⟩ | ⟨hall', _⟩
    · by_cases hss : s = s'
      · subst hss
        rw [hs] at hs'
        cases hs'
        rfl
      · rcases wf.poTotal s s' _ _ hss hs hs' rfl rfl rfl with h | h
        · exact (hlast s' d' _shp' h hs'i hs').elim
        · exact (hlast' s d _shp h hsi hs).elim
    · exact (hnc (hall' s d _shp hsi hs)).elim
  · rcases h2 with ⟨s', _shp', hs'i, hs', hnc', _⟩ | ⟨_, hst'⟩
    · exact (hnc' (hall s' d' _shp' hs'i hs')).elim
    · exact startDomainAt_unique hso hst hst'

/-- The architectural time a tick at `k` charges the domain `d`, with ticks charged by `f`. -/
def chargeOf (x : Execution) (f : Nat → Nat) (d k : Nat) : Nat :=
  match x.event k with
  | some (.tick _ dd _) => if f k = d then dd else 0
  | _ => 0

/-- The architectural time B charges a domain in the reading, each tick to the domain A charges it
    to, is A's architectural elapsed time of the domain. -/
theorem arch_read (dom : Ctx → Domain) (run : Run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ τ, τ ≤ run.length → ∀ d, ((State.empty dom dR).after (run.take τ)).archElapsed d =
      ((List.range τ).map (chargeOf (readX dom dR run) (tickDom dom dR run) d)).sum := by
  intro τ
  induction τ with
  | zero => intro _ _; rfl
  | succ τ ih =>
    intro hτ d
    have hl : τ < run.length := by omega
    rw [List.range_succ, List.map_append, List.sum_append, ← ih (by omega) d, after_succ _ run hl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hget : run[τ]? = some run[τ] := List.getElem?_eq_getElem hl
    cases hr : run[τ] with
    | tick c dur _rd =>
      rw [apply_archElapsed_tick]
      have htd : tickDom dom dR run τ = ((State.empty dom dR).after (run.take τ)).dom c := by
        unfold tickDom
        rw [hget, hr]
      have hch : chargeOf (readX dom dR run) (tickDom dom dR run) d τ =
          (if ((State.empty dom dR).after (run.take τ)).dom c = d then dur else 0) := by
        unfold chargeOf
        rw [readX_at hl hr]
        show (if tickDom dom dR run τ = d then dur else 0) = _
        rw [htd]
      rw [hch]
    | spec c pc n cell w sc ds =>
      rw [← hr, apply_archElapsed_notick _ _ (fun _ _ _ h => absurd (hr.symm.trans h) (by simp only [reduceCtorEq, not_false_eq_true]))
        (fun snap heq => absurd (hr.symm.trans heq) (by simp only [reduceCtorEq, not_false_eq_true]))]
      have hch : chargeOf (readX dom dR run) (tickDom dom dR run) d τ = 0 := by
        unfold chargeOf
        rw [readX_at hl hr]
        rfl
      rw [hch, Nat.add_zero]
    | _ =>
      rw [← hr, apply_archElapsed_notick _ _ (fun _ _ _ h => absurd (hr.symm.trans h) (by simp only [reduceCtorEq, not_false_eq_true]))
        (fun snap heq => hres snap (heq ▸ List.getElem_mem hl))]
      have hch : chargeOf (readX dom dR run) (tickDom dom dR run) d τ = 0 := by
        unfold chargeOf
        rw [readX_at hl hr]
        cases hst : readStep ((State.empty dom dR).after (run.take τ))
            (readRun (State.empty dom dR) [] (run.take τ)) run[τ] with
        | tick c' dd _rd =>
          have ht := readStep_tickOf (s := (State.empty dom dR).after (run.take τ))
            (evs := readRun (State.empty dom dR) [] (run.take τ)) (r := run[τ])
            (fun c dur _rd h => by rw [hr] at h; cases h)
            (fun c pc n cell w sc ds h => by rw [hr] at h; cases h)
            (fun snap heq => hres snap (heq ▸ List.getElem_mem hl))
          rw [hst] at ht
          cases ht
        | _ => rfl
      rw [hch, Nat.add_zero]

theorem filterMap_eq_map {f : Nat → Option Nat} {g : Nat → Nat} :
    ∀ l : List Nat, (∀ i ∈ l, f i = some (g i)) → l.filterMap f = l.map g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
    intro h
    rw [List.filterMap_cons, h a (List.mem_cons.mpr (Or.inl rfl)), List.map_cons,
      ih fun i hi => h i (List.mem_cons.mpr (Or.inr hi))]

theorem sum_filter_zero {p : Nat → Bool} {g : Nat → Nat} :
    ∀ l : List Nat, (∀ i ∈ l, p i = false → g i = 0) → (l.map g).sum = ((l.filter p).map g).sum := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
    intro h
    have ht := ih fun i hi => h i (List.mem_cons.mpr (Or.inr hi))
    cases hpa : p a with
    | true =>
      rw [List.filter_cons_of_pos hpa, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ht]
    | false =>
      rw [List.filter_cons_of_neg (by rw [hpa]; exact Bool.false_ne_true), List.map_cons, List.sum_cons, ← ht,
        h a (List.mem_cons.mpr (Or.inl rfl)) hpa, Nat.zero_add]

/-- The values of `g` over distinct indices in `[j, k)` add up to at most the growth of its running sum from
    `j` to `k`. -/
theorem sum_le_range (g : Nat → Nat) (j : Nat) :
    ∀ k, j ≤ k → ∀ l : List Nat, l.Nodup → (∀ x ∈ l, j ≤ x ∧ x < k) →
      (l.map g).sum + ((List.range j).map g).sum ≤ ((List.range k).map g).sum := by
  intro k
  induction k with
  | zero =>
    intro hj l _ hl
    cases l with
    | nil =>
      have : j = 0 := by omega
      subst this
      exact Nat.le_of_eq (Nat.zero_add _)
    | cons a t => exact absurd (hl a (List.mem_cons.mpr (Or.inl rfl))).2 (by omega)
  | succ k ih =>
    intro hj l hnd hl
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases hjk : j = k + 1
    · cases l with
      | nil =>
        subst hjk
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
      | cons a t => have := hl a (List.mem_cons.mpr (Or.inl rfl)); omega
    · by_cases hk : k ∈ l
      · have hp := List.perm_cons_erase hk
        have hsum : (l.map g).sum = g k + ((l.erase k).map g).sum := by
          rw [(hp.map g).sum_eq, List.map_cons, List.sum_cons]
        have hrest := ih (by omega) (l.erase k) (hnd.sublist (List.erase_sublist))
          (fun x hx => by
            have hm := (List.Nodup.mem_erase_iff hnd).mp hx
            have := hl x hm.2
            exact ⟨this.1, by have := hm.1; omega⟩)
        omega
      · have hrest := ih (by omega) l hnd (fun x hx => by
          have := hl x hx
          exact ⟨this.1, by
            rcases Nat.lt_or_ge x k with h | h
            · exact h
            · exact absurd ((show x = k by omega) ▸ hx) hk⟩)
        omega

/-- Indices of a list that a property holds at and between any two of which it holds lie in one stretch on
    which it holds. -/
theorem stretch_of (P : Nat → Prop) :
    ∀ l : List Nat, l ≠ [] → (∀ a ∈ l, P a) → (∀ a ∈ l, ∀ b ∈ l, ∀ m, a < m → m < b → P m) →
      ∃ j t, j ∈ l ∧ t ∈ l ∧ j ≤ t ∧ (∀ x ∈ l, j ≤ x ∧ x ≤ t) ∧ ∀ m, j ≤ m → m ≤ t → P m := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _ hP hbt
    have hmem : ∀ x, x ∈ a :: rest ↔ x = a ∨ x ∈ rest := fun x => List.mem_cons
    by_cases hr : rest = []
    · subst hr
      refine ⟨a, a, List.mem_cons.mpr (Or.inl rfl), List.mem_cons.mpr (Or.inl rfl), Nat.le_refl a,
        fun x hx => ?_, fun m h1 h2 => ?_⟩
      · rcases (hmem x).mp hx with h | h
        · omega
        · cases h
      · have : m = a := by omega
        subst this
        exact hP m (List.mem_cons.mpr (Or.inl rfl))
    · obtain ⟨j, t, hj, ht, hjt, hb, hPr⟩ := ih hr (fun x hx => hP x ((hmem x).mpr (Or.inr hx)))
        (fun x hx y hy m h1 h2 => hbt x ((hmem x).mpr (Or.inr hx)) y ((hmem y).mpr (Or.inr hy)) m h1 h2)
      have ha : a ∈ a :: rest := (hmem a).mpr (Or.inl rfl)
      have hj' : j ∈ a :: rest := (hmem j).mpr (Or.inr hj)
      have ht' : t ∈ a :: rest := (hmem t).mpr (Or.inr ht)
      rcases Nat.lt_or_ge a j with haj | haj
      · refine ⟨a, t, ha, ht', by omega, fun x hx => ?_, fun m h1 h2 => ?_⟩
        · rcases (hmem x).mp hx with h | h
          · omega
          · have := hb x h; omega
        · rcases Nat.lt_or_ge m j with hmj | hmj
          · rcases Nat.eq_or_lt_of_le h1 with he | he
            · rw [← he]; exact hP a ha
            · exact hbt a ha j hj' m he hmj
          · exact hPr m hmj h2
      · rcases Nat.lt_or_ge t a with hta | hta
        · refine ⟨j, a, hj', ha, by omega, fun x hx => ?_, fun m h1 h2 => ?_⟩
          · rcases (hmem x).mp hx with h | h
            · omega
            · have := hb x h; omega
          · rcases Nat.lt_or_ge t m with htm | htm
            · rcases Nat.eq_or_lt_of_le h2 with he | he
              · rw [he]; exact hP a ha
              · exact hbt t ht' a ha m htm he
            · exact hPr m h1 htm
        · refine ⟨j, t, hj', ht', hjt, fun x hx => ?_, hPr⟩
          rcases (hmem x).mp hx with h | h
          · omega
          · exact hb x h

/-- The reading of a run of A meets every budget A meets. -/
theorem agree_budgetsMet {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.BudgetsMet (readX dom dR run) decl.budget := by
  intro d b hb is hnd hnc hdom
  have hso := agree_spawnOnce (dR := dR) (dom := dom) hR.guar.confinement (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
  have hg : ∀ i ∈ is, ((readX dom dR run).event i).map Ev.archDuration =
      some (chargeOf (readX dom dR run) (tickDom dom dR run) d i) := by
    intro i hi
    obtain ⟨e, he, hde⟩ := hdom i hi
    unfold chargeOf
    rw [he]
    cases e with
    | tick c' dd rd =>
      have htd := domainAt_unique hR.wf hso (tickDom_domainAt hR i c' dd rd he) hde
      show some dd = some (if tickDom dom dR run i = d then dd else 0)
      rw [if_pos htd]
    | spec c' pc n cell w sc ds => rfl
    | _ => rfl
  rw [filterMap_eq_map is hg]
  let p : Nat → Bool := fun i => (((readX dom dR run).event i).bind Ev.tickOf).isSome
  rw [sum_filter_zero (p := p) is (fun i _ hp => by
    unfold chargeOf
    revert hp
    show (((readX dom dR run).event i).bind Ev.tickOf).isSome = false → _
    cases hev : (readX dom dR run).event i with
    | none => intro _; rfl
    | some e =>
      cases e with
      | tick c' dd => intro h; cases h
      | _ => intro _; rfl)]
  by_cases hT0 : is.filter p = []
  · rw [hT0]
    exact Nat.zero_le _
  have hPT : ∀ i ∈ is.filter p, run[i]? ≠ some .crash ∧ run[i]? ≠ some .crashWarm := by
    intro i hi
    have hp := (List.mem_filter.mp hi).2
    constructor
    · intro hc
      have hcr : (readX dom dR run).event i = some .crash := crash_reading.mp hc
      have hfalse : p i = false := by
        show (((readX dom dR run).event i).bind Ev.tickOf).isSome = false
        rw [hcr]
        rfl
      rw [hfalse] at hp
      cases hp
    · intro hc
      have hcr : (readX dom dR run).event i = some .crashWarm := crashWarm_reading.mp hc
      have hfalse : p i = false := by
        show (((readX dom dR run).event i).bind Ev.tickOf).isSome = false
        rw [hcr]
        rfl
      rw [hfalse] at hp
      cases hp
  obtain ⟨j, t, _, htT, hjt, hbound, hP⟩ :=
    stretch_of (fun m => run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm) (is.filter p) hT0 hPT
      (fun a ha b' hb' m h1 h2 => ⟨fun hc => (hnc a b' m (List.mem_filter.mp ha).1
        (List.mem_filter.mp hb').1 h1 h2).1 (crash_reading.mp hc), fun hc => (hnc a b' m
        (List.mem_filter.mp ha).1 (List.mem_filter.mp hb').1 h1 h2).2 (crashWarm_reading.mp hc)⟩)
  have htl : t < run.length := by
    obtain ⟨e, he, _⟩ := hdom t (List.mem_filter.mp htT).1
    exact (reading_at (he : (readRun (State.empty dom dR) [] run)[t]? = _)).1
  have hA := hR.guar.budgetsMet d b hb j (t + 1) (by omega) (fun m h1 h2 => hP m h1 (by omega))
  rw [arch_read dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (t + 1) (by omega) d, arch_read dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) j (by omega) d] at hA
  have hs := sum_le_range (chargeOf (readX dom dR run) (tickDom dom dR run) d) j (t + 1) (by omega) (is.filter p)
    (hnd.filter p) (fun x hx => ⟨(hbound x hx).1, by have := (hbound x hx).2; omega⟩)
  omega

end Gabbro.Core.AB
