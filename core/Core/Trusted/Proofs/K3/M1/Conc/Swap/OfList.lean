module

public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
public import Core.Trusted.Proofs.K3.PG.FormsB

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Clean executions from a list (assignment K3-W6b r4): an execution built from
  a list whose events are all among the classified forms of `p_spawnjoin` and
  `p_preempt` (no allocation, access, lock or switch) is well formed, satisfies
  the runtime except for the join-ended leg, which is transported separately,
  and its contexts are in domain `0` at their own events. These are the facts
  about the swapped execution of the tick-swap lemma: the swapped list keeps
  the classified forms.
-/

/-- A nonempty list of naturals has a greatest element. -/
theorem list_exists_max {l : List Nat} (h : l ≠ []) :
    ∃ m, m ∈ l ∧ ∀ x ∈ l, x ≤ m := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    by_cases hl : l = []
    · subst hl
      exact ⟨a, by simp only [List.mem_cons_self], fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_refl _
        · cases hx⟩
    · obtain ⟨m, hm, hmax⟩ := ih hl
      by_cases ham : a ≤ m
      · exact ⟨m, List.mem_cons_of_mem a hm, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ham
          · exact hmax x hx⟩
      · exact ⟨a, by simp only [List.mem_cons_self], fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_refl _
          · exact le_trans (hmax x hx) (le_of_not_ge ham)⟩

/-- An event acting in a nonzero context is no hardware event. -/
theorem not_ofHw_of_ctx_ne_zero {e : Ev} (h : e.ctx ≠ 0) : e.ofHw = false := by
  cases e <;> simp only [Ev.ofHw] <;> first | rfl | exact (h rfl).elim

/-- In an execution with no domain switch and whose spawns all name domain `0`
    from start domain `0`, every context is in domain `0` at every index. -/
theorem domainAt_zero_of_forms {x : Execution} {k : Ctx}
    (hwf : x.WellFormed)
    (hsw : ∀ i c d shp, x.event i ≠ some (.switchDomain c d shp))
    (hspawn : ∀ i c₀ c' d, x.event i = some (.spawn c₀ c' d) → c' = k ∧ d = 0)
    (hdom : ∀ c, x.domain0 c = 0)
    (c : Ctx) (i : Nat) :
    x.DomainAt c i 0 := by
  refine Or.inr ⟨?_, ?_⟩
  · intro s d' shp _ hsw'
    exact absurd hsw' (hsw s c d' shp)
  · by_cases hc' : c = k
    · classical
      by_cases hex : ∃ s c₀, x.event s = some (.spawn c₀ c 0) ∧ Hb x s i
      · obtain ⟨s0, c00, hs0ev, hs0hb⟩ := hex
        have hmem : s0 ∈ (List.range (i + 1)).filter
            (fun s => decide (∃ c₀, x.event s = some (.spawn c₀ c 0) ∧ Hb x s i)) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (by
            have h1 := hwf.hbForward s0 i hs0hb
            omega), decide_eq_true ⟨c00, hs0ev, hs0hb⟩⟩
        have hne : (List.range (i + 1)).filter
            (fun s => decide (∃ c₀, x.event s = some (.spawn c₀ c 0) ∧ Hb x s i)) ≠ [] :=
          fun he => by rw [he] at hmem; exact List.not_mem_nil hmem
        obtain ⟨s, hsmem, hsmax⟩ := list_exists_max hne
        obtain ⟨hsmemr, hsp⟩ := List.mem_filter.mp hsmem
        obtain ⟨c0s, hsev, hsform⟩ := decide_eq_true_eq.mp hsp
        refine Or.inl ⟨s, c0s, hsev, hsform, ?_⟩
        intro t c1 d' ht hst hti
        have hstlt : s < t := hwf.hbForward s t hst
        have htlt : t < i := hwf.hbForward t i hti
        have hd'0 : d' = 0 := by
          have h1 : x.event t = some (.spawn c1 k d') := by rw [← hc']; exact ht
          exact (hspawn t c1 k d' h1).2
        subst hd'0
        have htmem : t ∈ (List.range (i + 1)).filter
            (fun s => decide (∃ c₀, x.event s = some (.spawn c₀ c 0) ∧ Hb x s i)) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨c1, ht, hti⟩⟩
        have hle := hsmax t htmem
        omega
      · refine Or.inr ⟨?_, hdom c⟩
        intro s c0 d' hs hHb
        have hck : c = k := hc'
        have h1 : x.event s = some (.spawn c0 k d') := by rw [← hck]; exact hs
        have hd'0 : d' = 0 := (hspawn s c0 k d' h1).2
        subst hd'0
        exact hex ⟨s, c0, hs, hHb⟩
    · refine Or.inr ⟨?_, hdom c⟩
      intro s c0 d' hs _
      exact absurd (hspawn s c0 c d' hs).1 hc'

/-- In such an execution the domain of any context at any index where the
    domain is defined by `DomainAt` is `0`. -/
theorem domainAt_eq_zero_of_forms {x : Execution} {k : Ctx}
    (hsw : ∀ i c d shp, x.event i ≠ some (.switchDomain c d shp))
    (hspawn : ∀ i c₀ c' d, x.event i = some (.spawn c₀ c' d) → c' = k ∧ d = 0)
    (hdom : ∀ c, x.domain0 c = 0)
    {c : Ctx} {i dm : Nat} (hDm : x.DomainAt c i dm) : dm = 0 := by
  rcases hDm with ⟨s, shp, -, hs, -, -⟩ | ⟨-, hstart⟩
  · exact absurd hs (hsw s c dm shp)
  · rcases hstart with ⟨s, c0, hs, -, -⟩ | ⟨-, hd0⟩
    · exact (hspawn s c0 c dm hs).2
    · exact hd0.symm.trans (hdom c)

/-- The runtime of an execution from a clean list: every field but join-ended
    is vacuous or follows from well-formedness, and join-ended is the list
    hypothesis `hjoin`. -/
theorem runtime_ofList_clean {L : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hno : ∀ i e, (Execution.ofList L dom dur).event i = some e →
      (∀ c b s g o l kk p du ly shp, e ≠ .alloc c b s g o l kk p du ly shp) ∧
      (∀ h ev a d, e ≠ .access h ev a d) ∧
      (∀ c l r, e ≠ .lockAcquire c l r) ∧
      (∀ c l, e ≠ .lockWait c l))
    (hjoin : ∀ (j : Nat) (c c' : Ctx), L[j]? = some (Ev.join c c') →
      ∃ e shp : Nat, (L[e]? = some (Ev.endCtx c' shp) ∨ ∃ c₀ hs shp, L[e]? = some (Ev.preempt c₀ c' hs shp)) ∧
        e < j ∧ ∀ k : Nat, e < k → k < j → L[k]? ≠ some Ev.crash) :
    Runtime (Execution.ofList L dom dur) := by
  have hwf := ofList_wellFormed_any (evs := L) (dom := dom) (dur := dur)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a b s g o l kk p hcr
      obtain ⟨c, du, ly, _, hev⟩ := hcr
      exact ((hno a _ hev).1 c b s g o l kk p du ly _ rfl).elim
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hcr1 _ _ _ _
      obtain ⟨c, du, ly, _, hev⟩ := hcr1
      exact ((hno a _ hev).1 c b1 s1 g1 o1 l1 k1 p1 du ly _ rfl).elim
  · intro a b c1 c2 base s1 s2 g o1 o2 l1 l2 k1 k2 p1 p2 d1 d2 y1 y2 q1 q2 _ h1 h2
    exact ((hno a _ h1).1 c1 base s1 g o1 l1 k1 p1 d1 y1 _ rfl).elim
  · intro j h e a d i hev _
    exact ((hno j _ hev).2.1 h e a d rfl).elim
  · intro j h e a d w hev
    exact ((hno j _ hev).2.1 h e a d rfl).elim
  · intro i j c c' l r r' hev _ _
    exact ((hno i _ hev).2.2.1 c l r rfl).elim
  · intro j h e a d hev
    exact ((hno j _ hev).2.1 h e a d rfl).elim
  · intro kk i hcr hi hik
    by_cases hlt : i < kk
    · exact Or.inl (hwf.crashIn kk i hcr hlt)
    · have hgt : kk < i := by omega
      have his : ((Execution.ofList L dom dur).event i).isSome = true :=
        hwf.domain i |>.mpr hi
      cases hevi : (Execution.ofList L dom dur).event i with
      | none =>
        rw [hevi] at his
        cases his
      | some e =>
        exact Or.inr (hwf.crashOut kk i hcr ⟨e, hevi⟩ hgt)
  · intro i j c c' l hev _
    exact ((hno i _ hev).2.2.2 c l rfl).elim
  · intro w1 w2 a2 c1 c2 l r2 hev
    exact ((hno w1 _ hev).2.2.2 c1 l rfl).elim
  · refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun _ _ _ h1 h2 => Nat.lt_trans h1 h2,
      ?_, ?_, ?_⟩
    · intro i j hi _ _
      obtain ⟨h, e, a, d, hev2, -⟩ := hi
      exact ((hno i _ hev2).2.1 h e a d rfl).elim
    · intro i j hi _ _
      obtain ⟨h, e, a, d, hev2, -⟩ := hi
      exact ((hno i _ hev2).2.1 h e a d rfl).elim
    · intro j h e a d w v hev
      exact ((hno j _ hev).2.1 h e a d rfl).elim
  · intro j c c' hj
    have hjL : L[j]? = some (Ev.join c c') := by
      have h := hj
      rw [ofList_event] at h
      exact h
    obtain ⟨e, shp, hev, hlt, hcr⟩ := hjoin j c c' hjL
    refine ⟨e, shp, ?_, hlt, ?_⟩
    · rw [ofList_event]
      rcases hev with hev | ⟨c0, hs, shp2, hev⟩
      · exact Or.inl hev
      · exact Or.inr ⟨c0, hs, shp2, hev⟩
    · intro k hk1 hk2 hck
      rw [ofList_event] at hck
      exact hcr k hk1 hk2 hck
  · intro a c l r hev
    exact ((hno a _ hev).2.2.1 c l r rfl).elim
  · intro w1 w2 c l hev _
    exact ((hno w1 _ hev).2.2.2 c l rfl).elim

/-- Multi-copy atomicity of a clean list execution with no outside writes. -/
theorem multiCopyAtomic_ofList_clean {L : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} {outside : Ctx → Bool}
    (hno : ∀ i e, (Execution.ofList L dom dur).event i = some e →
      ∀ h ev a d, e ≠ .access h ev a d)
    (hout : ∀ c, outside c = false) :
    (Execution.ofList L dom dur).MultiCopyAtomic outside := by
  have hnot : ∀ i, ¬ (Execution.ofList L dom dur).IsScOrOutside outside i := by
    intro i h
    rcases h with ⟨h, e, a, d, hev, -⟩ | ⟨h, e, a, d, hev, -, hout2⟩
    · exact hno i _ hev h e a d rfl
    · rw [hout e.ctx] at hout2
      cases hout2
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h,
    fun _ _ _ h1 h2 => Nat.lt_trans h1 h2, fun i j hi _ _ => (hnot i hi).elim,
    fun i j hi _ _ => (hnot i hi).elim, ?_, ?_⟩
  · intro j h e a d w v hev
    exact (hno j _ hev h e a d rfl).elim
  · intro j h e a d v hev
    exact (hno j _ hev h e a d rfl).elim

end Gabbro.Core.Goal.M1
