module

public import Core.Trusted.Proofs.AB.Several.Next.Toil
public import Core.Trusted.Axiomatic.Liveness

/-
  Progress of a set of executions of B with several contexts (`progresses_crew`): as long as a started context has not
  ended some context can go on by an event of its own, and each works at most a bounded number of times after the last
  crash.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

namespace Next

theorem Execution.Extends.after {x y z : Execution} (h : x.Extends y) (h' : y.Extends z) : x.Extends z :=
  ⟨Nat.le_trans h.1 h'.1, h'.2.1.trans h.2.1,
    fun i hi => (h'.2.2.1 i (Nat.lt_of_lt_of_le hi h.1)).trans (h.2.2.1 i hi), fun i j hi hj =>
      have h1 := h'.2.2.2 i j (Nat.lt_of_lt_of_le hi h.1) (Nat.lt_of_lt_of_le hj h.1)
      have h2 := h.2.2.2 i j hi hj
      ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩⟩

theorem Execution.Extends.same (x : Execution) : x.Extends x :=
  ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩

section

variable {E : Execution → Prop} {xs : Nat → Execution}

theorem chain_size (h : ChainB E xs) (n : Nat) : ∀ k, (xs (n + k)).size = (xs n).size + k
  | 0 => rfl
  | k + 1 => ((h (n + k)).2.2).trans (congrArg (· + 1) (chain_size h n k))

theorem chain_extends (h : ChainB E xs) (n : Nat) : ∀ k, (xs n).Extends (xs (n + k))
  | 0 => Execution.Extends.same _
  | k + 1 => Execution.Extends.after (chain_extends h n k) (h (n + k)).2.1

/-- An event of a later execution of a chain is one the chain added. -/
theorem chain_added (h : ChainB E xs) {n m i : Nat} {e : Ev} (hw : ∀ m, (xs m).WellFormed) (hn : n ≤ m)
    (hi : (xs n).size ≤ i) (he : (xs m).event i = some e) : ∃ t, n ≤ t ∧ t < m ∧ i = (xs t).size ∧
      chainEvent xs t = some e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hlt := (hw _).lt_size he
  rw [chain_size h] at hlt
  have hj := Nat.lt_of_add_lt_add_left hlt
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hj
  refine ⟨n + j, Nat.le_add_right _ _, Nat.add_lt_add_left hj n, (chain_size h n j).symm, ?_⟩
  have h1 := (chain_extends h (n + j + 1) l).2.2.1 ((xs n).size + j) (by
    rw [Nat.add_assoc n j 1, chain_size h]; exact Nat.lt_succ_self _)
  rw [show n + j + 1 + l = n + (j + l + 1) by omega] at h1
  rw [chainEvent, chain_size h]
  exact h1.symm.trans he

/-- The work of a context in a chain does not fall. -/
theorem chain_toil (h : ChainB E xs) (d : Ctx) (z n k : Nat) :
    (xs n).toil d z (xs n).size ≤ (xs (n + k)).toil d z (xs (n + k)).size := by
  rw [← toil_same (chain_extends h n k).2.2.1, chain_size h n k]
  exact toil_grows k

end

/-- A sum is smaller if one part of it is and no part is greater. -/
theorem sum_less {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) →
    (∃ a ∈ l, f a < g a) → (l.map f).sum < (l.map g).sum
  | [], _, ⟨_, h, _⟩ => by cases h
  | a :: l, h, ⟨b, hb, h1⟩ => by
    have h2 := h a List.mem_cons_self
    have h3 : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := fun {l} h => by
      induction l with
      | nil => exact Nat.le_refl _
      | cons a l ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
        exact Nat.add_le_add (h a List.mem_cons_self) (ih fun c hc => h c (List.mem_cons_of_mem _ hc))
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.add_lt_add_of_lt_of_le h1 (h3 fun c hc => h c (List.mem_cons_of_mem _ hc))
    · exact Nat.add_lt_add_of_le_of_lt h2 (sum_less (fun c hc => h c (List.mem_cons_of_mem _ hc)) ⟨b, hb, h1⟩)

/-- A sum of parts each at most `B0` is at most the length times `B0`. -/
theorem sum_le_length_mul {f : Ctx → Nat} {B0 : Nat} : ∀ {l : List Ctx}, (∀ a ∈ l, f a ≤ B0) →
    (l.map f).sum ≤ l.length * B0
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    have ha0 := h a List.mem_cons_self
    have ih := sum_le_length_mul (fun c hc => h c (List.mem_cons_of_mem _ hc))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- No event a context adds is a crash, a fault, a glitch or a glitch skipping instructions. -/
theorem addsOf_clean {c : Ctx} {e : Ev} (h : e.AddsOf c) :
    e ≠ .crash ∧ e ≠ .crashWarm ∧ (∀ l v, e ≠ .fault l v) ∧
      (∀ c' pc r v hh, e ≠ .glitch c' pc r v hh) ∧ (∀ c' pc r v hh npc, e ≠ .glitchPc c' pc r v hh npc) := by
  refine ⟨fun he => by cases he; exact h.elim, fun he => by cases he; exact h.elim,
    fun _ _ he => by cases he; exact h.elim, fun _ _ _ _ _ he => by cases he; exact h.elim,
    fun _ _ _ _ _ _ he => by cases he; exact h.elim⟩

/-- A started context is still started in a crash-free extension. -/
theorem Execution.StartedThisStart.of_extends {x y : Execution} {c : Ctx} (hx : x.WellFormed)
    (hxy : x.Extends y) (hfree : ∀ i, x.size ≤ i → y.event i ≠ some .crash ∧
      y.event i ≠ some .crashWarm) (h : x.StartedThisStart c) : y.StartedThisStart c := by
  rcases h with rfl | ⟨i, c0, d, hi, hcrash⟩
  · exact .inl rfl
  · refine .inr ⟨i, c0, d, (hxy.2.2.1 i (hx.lt hi)).trans hi, fun k hk => ?_⟩
    by_cases hkk : k < x.size
    · have hyk : y.event k = x.event k := hxy.2.2.1 k hkk
      exact ⟨fun hh => (hcrash k hk).1 (hyk.symm.trans hh), fun hh => (hcrash k hk).2 (hyk.symm.trans hh)⟩
    · exact hfree k (Nat.not_lt.mp hkk)

/-- A context not ended in an extension was not ended before, if the extension adds no crash. -/
theorem Execution.NotEnded.of_extends {x y : Execution} {c : Ctx} (hx : x.WellFormed)
    (hxy : x.Extends y) (hfree : ∀ i, x.size ≤ i → y.event i ≠ some .crash ∧
      y.event i ≠ some .crashWarm) (h : y.NotEnded c) : x.NotEnded c := by
  intro i shp hi
  have hi_lt : i < x.size := by
    rcases hi with he | ⟨c0, hs, shp', he⟩
    · exact hx.lt he
    · exact hx.lt he
  have hy_end : y.event i = some (.endCtx c shp) ∨ ∃ c0 hs shp, y.event i = some (.preempt c0 c hs shp) := by
    rcases hi with he | ⟨c0, hs, shp', he⟩
    · exact .inl ((hxy.2.2.1 i hi_lt).trans he)
    · exact .inr ⟨c0, hs, shp', (hxy.2.2.1 i hi_lt).trans he⟩
  obtain ⟨k, hik, hkc⟩ := h i shp hy_end
  by_cases hklt : k < x.size
  · refine ⟨k, hik, ?_⟩
    rcases hkc with hc | hc
    · exact .inl ((hxy.2.2.1 k hklt).symm.trans hc)
    · exact .inr ((hxy.2.2.1 k hklt).symm.trans hc)
  · rcases hkc with hc | hc
    · exact ((hfree k (Nat.not_lt.mp hklt)).1 hc).elim
    · exact ((hfree k (Nat.not_lt.mp hklt)).2 hc).elim

/-- Adding an event that is not an end of `c` keeps `c` not ended. -/
theorem Execution.NotEnded.snoc {x : Execution} {a c : Ctx} {e : Ev} (hx : x.WellFormed)
    (ha : e.AddsOf a) (he : ∀ shp, e ≠ .endCtx c shp) (h : x.NotEnded c) : (x.snoc a e).NotEnded c := by
  intro i shp hi
  rcases hi with hend | ⟨c0, hs, shp', hpre⟩
  · rcases snoc_cases hx hend with ⟨-, hold⟩ | ⟨-, he_eq⟩
    · obtain ⟨k, hik, hkc⟩ := h i shp (.inl hold)
      have hklt : k < x.size := by
        rcases hkc with hc | hc <;> exact hx.lt hc
      refine ⟨k, hik, ?_⟩
      rcases hkc with hc | hc
      · exact .inl ((snoc_event hklt).trans hc)
      · exact .inr ((snoc_event hklt).trans hc)
    · exact (he shp he_eq.symm).elim
  · rcases snoc_cases hx hpre with ⟨-, hold⟩ | ⟨-, he_eq⟩
    · obtain ⟨k, hik, hkc⟩ := h i shp (.inr ⟨c0, hs, shp', hold⟩)
      have hklt : k < x.size := by
        rcases hkc with hc | hc <;> exact hx.lt hc
      refine ⟨k, hik, ?_⟩
      rcases hkc with hc | hc
      · exact .inl ((snoc_event hklt).trans hc)
      · exact .inr ((snoc_event hklt).trans hc)
    · cases he_eq
      cases ha

/-- Adding an event a context owns adds no crash beyond the old end. -/
theorem snoc_crashfree {x : Execution} {a : Ctx} {e : Ev} (hx : x.WellFormed) (ha : e.AddsOf a) :
    ∀ i, x.size ≤ i → (x.snoc a e).event i ≠ some .crash ∧ (x.snoc a e).event i ≠ some .crashWarm := by
  intro i hi
  refine ⟨fun hev => ?_, fun hev => ?_⟩
  · rcases snoc_cases hx hev with ⟨hlt, -⟩ | ⟨-, heq⟩
    · exact absurd hlt (Nat.not_lt.mpr hi)
    · exact (addsOf_clean ha).1 heq.symm
  · rcases snoc_cases hx hev with ⟨hlt, -⟩ | ⟨-, heq⟩
    · exact absurd hlt (Nat.not_lt.mpr hi)
    · exact (addsOf_clean ha).2.1 heq.symm

/-- The work below the added event is the work of the old execution. -/
theorem toil_snoc_size {x : Execution} {a c : Ctx} {e : Ev} {z : Nat} :
    (x.snoc a e).toil c z x.size = x.toil c z x.size :=
  toil_same (fun k hk => snoc_event hk)

/-- Adding an event does not decrease the work of any context. -/
theorem toil_snoc_ge {x : Execution} {a c : Ctx} {e : Ev} {z : Nat} (hz : z ≤ x.size) :
    x.toil c z x.size ≤ (x.snoc a e).toil c z (x.size + 1) := by
  by_cases h : (x.snoc a e).Toils c x.size
  · rw [toil_succ hz h, toil_snoc_size]
    exact Nat.le_succ _
  · rw [toil_rest h, toil_snoc_size]

/-- An event a context works at increases its work by one. -/
theorem toil_snoc_succ {x : Execution} {a : Ctx} {e : Ev} {z : Nat} (hz : z ≤ x.size)
    (h : (x.snoc a e).Toils a x.size) : (x.snoc a e).toil a z (x.size + 1) = x.toil a z x.size + 1 := by
  rw [toil_succ hz h, toil_snoc_size]

/-- A bound for each member of a list gives one bound for the whole list. -/
theorem exists_bound_of_forall {P : Nat → Ctx → Prop} {n : Nat} : ∀ {l : List Ctx},
    (∀ d ∈ l, ∃ N, ∀ m, N ≤ m → n ≤ m → ¬ P m d) →
      ∃ N, ∀ d ∈ l, ∀ m, N ≤ m → n ≤ m → ¬ P m d
  | [], _ => ⟨0, fun d hd => (List.not_mem_nil hd).elim⟩
  | a :: l, h => by
    obtain ⟨N1, h1⟩ := h a List.mem_cons_self
    obtain ⟨N2, h2⟩ := exists_bound_of_forall (fun d hd => h d (List.mem_cons_of_mem a hd))
    refine ⟨max N1 N2, fun d hd m hm1 hm2 => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h1 m (Nat.le_trans (Nat.le_max_left N1 N2) hm1) hm2
    · exact h2 d hd m (Nat.le_trans (Nat.le_max_right N1 N2) hm1) hm2

/-- Of a finite crew, one context does a thing at arbitrarily late times if some context always does. -/
theorem crew_inf {P : Nat → Ctx → Prop} {n : Nat} : ∀ {crew : List Ctx},
    (∀ m, n ≤ m → ∃ d ∈ crew, P m d) → ∃ d ∈ crew, ∀ N, ∃ m, N ≤ m ∧ n ≤ m ∧ P m d
  | [], h => by
    obtain ⟨d, hd, -⟩ := h n (Nat.le_refl n)
    exact (List.not_mem_nil hd).elim
  | a :: l, h => by
    by_cases hex : ∃ d ∈ l, ∀ N, ∃ m, N ≤ m ∧ n ≤ m ∧ P m d
    · obtain ⟨d, hd, hinf⟩ := hex
      exact ⟨d, List.mem_cons_of_mem a hd, hinf⟩
    · have hbd : ∀ d ∈ l, ∃ N, ∀ m, N ≤ m → n ≤ m → ¬ P m d := by
        intro d hd
        have hnot : ¬ ∀ N, ∃ m, N ≤ m ∧ n ≤ m ∧ P m d := fun hall => hex ⟨d, hd, hall⟩
        obtain ⟨N, hN⟩ := Classical.not_forall.mp hnot
        exact ⟨N, fun m hm1 hm2 hp => hN ⟨m, hm1, hm2, hp⟩⟩
      obtain ⟨N0, hN0⟩ := exists_bound_of_forall hbd
      refine ⟨a, List.mem_cons_self, fun N => ?_⟩
      obtain ⟨d, hdmem, hpd⟩ := h (max (max n N) N0)
        (Nat.le_trans (Nat.le_max_left n N) (Nat.le_max_left (max n N) N0))
      rcases List.mem_cons.mp hdmem with rfl | hd
      · exact ⟨max (max n N) N0, Nat.le_trans (Nat.le_max_right n N) (Nat.le_max_left (max n N) N0),
          Nat.le_trans (Nat.le_max_left n N) (Nat.le_max_left (max n N) N0), hpd⟩
      · exact (hN0 d hd (max (max n N) N0) (Nat.le_max_right (max n N) N0)
          (Nat.le_trans (Nat.le_max_left n N) (Nat.le_max_left (max n N) N0)) hpd).elim

end Next

/-- **An execution of several contexts goes on to the end of each of them.** -/
theorem goes_crew {E : Execution → Prop} {outside o : Ctx → Bool}
    {crew : List Ctx} {B : Nat} (wf : ∀ x, E x → x.WellFormed) (canon : ∀ x, E x → x.handoff = canonicalHandoff x.event)
    (next : ∀ x, E x → ∀ c, outside c = false → x.StartedThisStart c → x.NotEnded c →
      ∃ d ∈ crew, x.NotEnded d ∧ ∃ e : Ev, e.AddsOf d ∧ E (x.snoc d e))
    (bound : ∀ x, E x → ∀ d ∈ crew, x.NotEnded d → ∀ s, (∀ i, s ≤ i → x.event i ≠ some .crash ∧
      x.event i ≠ some .crashWarm) → x.toil d s x.size ≤ B) {y : Execution} (hy : E y) {c : Ctx}
    (hout : outside c = false) (hy_started : y.StartedThisStart c) (hn : y.NotEnded c) :
    ∃ z, E z ∧ y.Extends z ∧ (∀ i, y.size ≤ i → z.event i ≠ some .crash ∧
      z.event i ≠ some .crashWarm ∧ (∀ l v, z.event i ≠ some (.fault l v)) ∧
      (∀ c' pc r v h, z.event i ≠ some (.glitch c' pc r v h)) ∧
      (∀ c' pc r v h npc, z.event i ≠ some (.glitchPc c' pc r v h npc))) ∧
      ∃ i, y.size ≤ i ∧ z.AdvancesIn o c i := by
  classical
  let Φ : Execution → Nat := fun w => (crew.map fun d => if w.NotEnded d then w.toil d y.size w.size
    else B + 1).sum
  have main : ∀ m w, E w → y.Extends w →
      (∀ i e, y.size ≤ i → w.event i = some e → ∃ d ∈ crew, e.AddsOf d) → w.NotEnded c →
      w.StartedThisStart c → crew.length * (B + 1) < Φ w + m →
      ∃ z, E z ∧ y.Extends z ∧ (∀ i e, y.size ≤ i → z.event i = some e → ∃ d ∈ crew, e.AddsOf d) ∧
        ∃ i shp, y.size ≤ i ∧ z.event i = some (.endCtx c shp) := by
    intro m
    induction m with
    | zero =>
      intro w hwE h1 h2 h3 h4 h5
      have hcrash_w : ∀ i, y.size ≤ i → w.event i ≠ some .crash ∧ w.event i ≠ some .crashWarm := by
        intro i hi
        refine ⟨fun hev => ?_, fun hev => ?_⟩
        · obtain ⟨d, -, ha⟩ := h2 i .crash hi hev
          exact (Next.addsOf_clean ha).1 rfl
        · obtain ⟨d, -, ha⟩ := h2 i .crashWarm hi hev
          exact (Next.addsOf_clean ha).2.1 rfl
      have hle : Φ w ≤ crew.length * (B + 1) := by
        show (crew.map fun d => if w.NotEnded d then w.toil d y.size w.size else B + 1).sum ≤ _
        refine Next.sum_le_length_mul fun d hd => ?_
        by_cases hdnot : w.NotEnded d
        · rw [if_pos hdnot]
          exact Nat.le_succ_of_le (bound w hwE d hd hdnot y.size hcrash_w)
        · rw [if_neg hdnot]
      omega
    | succ m ih =>
      intro w hwE h1 h2 h3 h4 h5
      obtain ⟨d, hdmem, hdnot, e, ha, hzE⟩ := next w hwE c hout h4 h3
      have hcrash_w : ∀ i, y.size ≤ i → w.event i ≠ some .crash ∧ w.event i ≠ some .crashWarm := by
        intro i hi
        refine ⟨fun hev => ?_, fun hev => ?_⟩
        · obtain ⟨d0, -, ha0⟩ := h2 i .crash hi hev
          exact (Next.addsOf_clean ha0).1 rfl
        · obtain ⟨d0, -, ha0⟩ := h2 i .crashWarm hi hev
          exact (Next.addsOf_clean ha0).2.1 rfl
      have hadd' : ∀ i e', y.size ≤ i → (w.snoc d e).event i = some e' → ∃ d' ∈ crew, e'.AddsOf d' := by
        intro i e' hi hev
        rcases snoc_cases (wf w hwE) hev with ⟨-, hold⟩ | ⟨-, rfl⟩
        · exact h2 i e' hi hold
        · exact ⟨d, hdmem, ha⟩
      have h6 := Next.Execution.Extends.after h1 (snoc_extends (c := d) (e := e) (canon w hwE))
      by_cases hend : ∃ shp, e = .endCtx c shp
      · obtain ⟨shp, rfl⟩ := hend
        exact ⟨_, hzE, h6, hadd', w.size, shp, h1.1, snoc_last⟩
      · have hnotend : ∀ shp, e ≠ .endCtx c shp := fun shp he => hend ⟨shp, he⟩
        have hfree' := Next.snoc_crashfree (wf w hwE) ha
        have hstarted' : (w.snoc d e).StartedThisStart c :=
          Next.Execution.StartedThisStart.of_extends (wf w hwE) (snoc_extends (canon w hwE)) hfree' h4
        have hnot' : (w.snoc d e).NotEnded c :=
          Next.Execution.NotEnded.snoc (wf w hwE) ha hnotend h3
        have hlt : Φ w < Φ (w.snoc d e) := by
          show (crew.map fun d0 => if w.NotEnded d0 then w.toil d0 y.size w.size else B + 1).sum <
            (crew.map fun d0 => if (w.snoc d e).NotEnded d0 then (w.snoc d e).toil d0 y.size
              (w.snoc d e).size else B + 1).sum
          refine Next.sum_less (fun a hamem => ?_) ⟨d, hdmem, ?_⟩
          · by_cases haw' : (w.snoc d e).NotEnded a
            · have haw : w.NotEnded a := Next.Execution.NotEnded.of_extends (wf w hwE)
                (snoc_extends (canon w hwE)) hfree' haw'
              rw [if_pos haw, if_pos haw']
              exact Next.toil_snoc_ge h1.1
            · rw [if_neg haw']
              by_cases haw : w.NotEnded a
              · rw [if_pos haw]
                exact Nat.le_succ_of_le (bound w hwE a hamem haw y.size hcrash_w)
              · rw [if_neg haw]
          · have hd_bound : w.toil d y.size w.size ≤ B := bound w hwE d hdmem hdnot y.size hcrash_w
            by_cases hdw' : (w.snoc d e).NotEnded d
            · rw [if_pos hdnot, if_pos hdw']
              have ht : (w.snoc d e).Toils d w.size := ⟨e, snoc_last, ha.toils⟩
              show _ < (w.snoc d e).toil d y.size (w.size + 1)
              rw [Next.toil_snoc_succ h1.1 ht]
              exact Nat.lt_succ_self _
            · rw [if_pos hdnot, if_neg hdw']
              omega
        exact ih _ hzE h6 hadd' hnot' hstarted' (by omega)
  obtain ⟨z, hzE, hyz, haddz, i, shp, hi_ge, hend_ev⟩ := main (crew.length * (B + 1) + 1) y hy
    (Next.Execution.Extends.same y) (fun i e hi hev =>
      absurd ((wf y hy).lt_size hev) (Nat.not_lt.mpr hi)) hn hy_started (by omega)
  have hcleanz : ∀ i, y.size ≤ i → z.event i ≠ some .crash ∧ z.event i ≠ some .crashWarm ∧
      (∀ l v, z.event i ≠ some (.fault l v)) ∧ (∀ c' pc r v hh, z.event i ≠ some (.glitch c' pc r v hh)) ∧
      (∀ c' pc r v hh npc, z.event i ≠ some (.glitchPc c' pc r v hh npc)) := by
    intro i hi
    by_cases hex : ∃ e, z.event i = some e
    · obtain ⟨e, he⟩ := hex
      obtain ⟨d, -, ha⟩ := haddz i e hi he
      refine ⟨fun hh => (Next.addsOf_clean ha).1 (Option.some.inj (he.symm.trans hh)),
        fun hh => (Next.addsOf_clean ha).2.1 (Option.some.inj (he.symm.trans hh)),
        fun l v hh => (Next.addsOf_clean ha).2.2.1 l v (Option.some.inj (he.symm.trans hh)),
        fun c' pc r v hh0 hh => (Next.addsOf_clean ha).2.2.2.1 c' pc r v hh0
          (Option.some.inj (he.symm.trans hh)),
        fun c' pc r v hh0 npc hh => (Next.addsOf_clean ha).2.2.2.2 c' pc r v hh0 npc
          (Option.some.inj (he.symm.trans hh))⟩
    · have hnone : ∀ e, z.event i ≠ some e := fun e he => hex ⟨e, he⟩
      exact ⟨fun hh => hnone _ hh, fun hh => hnone _ hh, fun _ _ hh => hnone _ hh,
        fun _ _ _ _ _ hh => hnone _ hh, fun _ _ _ _ _ _ hh => hnone _ hh⟩
  have hadv : z.AdvancesIn o c i := by
    refine ⟨.endCtx c shp, hend_ev, rfl, rfl, fun d hh hh2 => ?_⟩
    rcases hh2 with ⟨a, shp', hg⟩ | ⟨shp', hg⟩ <;> cases hg
  exact ⟨z, hzE, hyz, hcleanz, i, hi_ge, hadv⟩

/-- **Every context of such a set ends in a chain that lets each context act that can again and again**, unless the
    machine crashes: each acts at most so many times, and while one has not ended some of them can act. -/
theorem ends_crew {E : Execution → Prop} {outside : Ctx → Bool} {crew : List Ctx} {B : Nat}
    (wf : ∀ x, E x → x.WellFormed) (canon : ∀ x, E x → x.handoff = canonicalHandoff x.event)
    (next : ∀ x, E x → ∀ c, outside c = false → x.StartedThisStart c → x.NotEnded c →
      ∃ d ∈ crew, x.NotEnded d ∧ ∃ e : Ev, e.AddsOf d ∧ E (x.snoc d e))
    (bound : ∀ x, E x → ∀ d ∈ crew, x.NotEnded d → ∀ s, (∀ i, s ≤ i → x.event i ≠ some .crash ∧
      x.event i ≠ some .crashWarm) → x.toil d s x.size ≤ B) {xs : Nat → Execution} (hc : ChainB E xs)
    (fair : ∀ c, (∀ n, ∃ m, n ≤ m ∧ EnabledB E (xs m) c) → ∀ n, ∃ m e, n ≤ m ∧ chainEvent xs m = some e ∧ e.ctx = c ∧
      (e.acts = true ∨ ∃ cell w, e = .touch c cell w)) {n : Nat} {c : Ctx} (hout : outside c = false)
    (hs : (xs n).StartedThisStart c) :
    ∃ m, n ≤ m ∧ (¬ (xs m).NotEnded c ∨ chainEvent xs m = some .crash ∨ chainEvent xs m = some .crashWarm) := by
  refine Classical.byContradiction fun no => ?_
  have wfs : ∀ m, (xs m).WellFormed := fun m => wf _ (hc m).1
  have up : ∀ m, n ≤ m → (xs m).NotEnded c := fun m hm =>
    Classical.byContradiction fun h => no ⟨m, hm, .inl h⟩
  have calm : ∀ t, n ≤ t → chainEvent xs t ≠ some .crash ∧ chainEvent xs t ≠ some .crashWarm :=
    fun t ht =>
    ⟨fun h => no ⟨t, ht, .inr (.inl h)⟩,
      fun h => no ⟨t, ht, .inr (.inr h)⟩⟩
  have tailfree : ∀ a b, n ≤ a → a ≤ b → ∀ i, (xs a).size ≤ i →
      (xs b).event i ≠ some .crash ∧ (xs b).event i ≠ some .crashWarm := by
    intro a b ha hab i hi
    refine ⟨fun hev => ?_, fun hev => ?_⟩
    · obtain ⟨t, ht, -, -, ht2⟩ := Next.chain_added hc wfs hab hi hev
      exact (calm t (Nat.le_trans ha ht)).1 ht2
    · obtain ⟨t, ht, -, -, ht2⟩ := Next.chain_added hc wfs hab hi hev
      exact (calm t (Nat.le_trans ha ht)).2 ht2
  have started_c : ∀ m, n ≤ m → (xs m).StartedThisStart c := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact Next.Execution.StartedThisStart.of_extends (wfs n) (Next.chain_extends hc n k)
      (tailfree n (n + k) (Nat.le_refl n) (Nat.le_add_right n k)) hs
  have hexist : ∀ m, n ≤ m → ∃ d ∈ crew, (xs m).NotEnded d ∧ EnabledB E (xs m) d := by
    intro m hm
    obtain ⟨d, hdmem, hdnot, e, ha, hzE⟩ := next _ (hc m).1 c hout (started_c m hm) (up m hm)
    exact ⟨d, hdmem, hdnot, _, e, hzE, snoc_extends (canon _ (hc m).1), rfl, snoc_last,
      ha.toils.1, ha.toils.2⟩
  obtain ⟨d, hdmem, hdinf⟩ := Next.crew_inf hexist
  have hd_notended : ∀ m, n ≤ m → (xs m).NotEnded d := by
    intro m hm
    refine Classical.byContradiction fun hnot => ?_
    obtain ⟨m1, hm1le, -, hm1P⟩ := hdinf m
    obtain ⟨k1, rfl⟩ := Nat.exists_eq_add_of_le hm1le
    exact hnot (Next.Execution.NotEnded.of_extends (wfs m) (Next.chain_extends hc m k1)
      (tailfree m (m + k1) hm (Nat.le_add_right m k1)) hm1P.1)
  have hfair := fair d (fun N => by
    obtain ⟨m, hmN, -, hmP⟩ := hdinf N
    exact ⟨m, hmN, hmP.2⟩)
  have more : ∀ j, ∃ k, j ≤ (xs (n + k)).toil d (xs n).size (xs (n + k)).size := by
    intro j
    induction j with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨k, ih⟩ := ih
      obtain ⟨m, e, h1, h2, h3⟩ := hfair (n + k)
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h1
      refine ⟨k + l + 1, ?_⟩
      rw [show n + (k + l + 1) = n + k + l + 1 by omega]
      have hmono := Next.chain_toil hc d (xs n).size (n + k) l
      have hzle : (xs n).size ≤ (xs (n + k + l)).size := by
        have hsz := (Next.chain_extends hc n (k + l)).1
        rwa [show n + (k + l) = n + k + l by omega] at hsz
      have ht : (xs (n + k + l + 1)).Toils d (xs (n + k + l)).size := ⟨e, h2, h3⟩
      have hstep_eq : (xs (n + k + l + 1)).toil d (xs n).size (xs (n + k + l + 1)).size =
          (xs (n + k + l)).toil d (xs n).size (xs (n + k + l)).size + 1 := by
        rw [(hc (n + k + l)).2.2, toil_succ hzle ht, toil_same (hc (n + k + l)).2.1.2.2.1]
      rw [hstep_eq]
      exact Nat.succ_le_succ (Nat.le_trans ih hmono)
  obtain ⟨k, hk⟩ := more (B + 1)
  refine absurd (bound _ (hc (n + k)).1 d hdmem (hd_notended _ (Nat.le_add_right n k)) (xs n).size
    (tailfree n (n + k) (Nat.le_refl n) (Nat.le_add_right n k))) (Nat.not_le.mpr hk)

/-- **Progress of several contexts.** -/
theorem progresses_crew {E : Execution → Prop} {code : Code} {hw : Hw} {outside device : Ctx → Bool}
    {crew : List Ctx} {B : Nat} (wf : ∀ x, E x → x.WellFormed) (canon : ∀ x, E x → x.handoff = canonicalHandoff x.event)
    (next : ∀ x, E x → ∀ c, outside c = false → x.StartedThisStart c → x.NotEnded c →
      ∃ d ∈ crew, x.NotEnded d ∧ ∃ e : Ev, e.AddsOf d ∧ E (x.snoc d e))
    (bound : ∀ x, E x → ∀ d ∈ crew, x.NotEnded d → ∀ s, (∀ i, s ≤ i → x.event i ≠ some .crash ∧
      x.event i ≠ some .crashWarm) → x.toil d s x.size ≤ B) :
    ProgressesB E code hw outside device := by
  constructor
  · intro x hx c hout hs y hy hxy hcrash hn
    exact .inr (goes_crew wf canon next bound hy hout
      (Next.Execution.StartedThisStart.of_extends (wf x hx) hxy hcrash hs) hn)
  · intro xs hc hf _ n c hout hs hn
    obtain ⟨m, h1, h2⟩ := ends_crew wf canon next bound hc (hf.2.2 · (.inl rfl)) hout hs
    exact ⟨m, h1, h2.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr ⟨m, h1, Nat.le_refl _, h⟩))⟩

end Gabbro.Core.Axiomatic
