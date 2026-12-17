module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemUpToAllocB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Helpers carrying the segment facts through a thread step over machine B:
  the head index of an event list (`memHeadIdx`) and its behaviour under
  dropping the head (`mem_head_le_tail`, `mem_head_lt_tail`), the completeness
  of the remaining event list, the crash conversion at the head, and the
  past-allocation and since-allocation facts at the tail. The allocation
  failure helpers live in `MemUpToAllocB.lean`.
-/

/-- The head index of an event list, or the size of the execution when empty. -/
def memHeadIdx (x : Execution) : List (Nat × Ev) → Nat
  | [] => x.size
  | (i, _) :: _ => i

/-- The head index does not exceed the head index of the tail. -/
theorem mem_head_le_tail {x : Execution} (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size) {i : Nat} {e0 : Ev}
    {evs : List (Nat × Ev)}
    (hxev : ∀ p ∈ (i, e0) :: evs, x.event p.1 = some p.2)
    (hpair : ((i, e0) :: evs).Pairwise (fun p q => Hb x p.1 q.1)) :
    i ≤ memHeadIdx x evs := by
  cases evs with
  | nil =>
    show i ≤ x.size
    have h2 : (x.event i).isSome = true := by
      rw [hxev _ List.mem_cons_self]
      rfl
    exact ((hdom i).mp h2).le
  | cons q _ =>
    exact Nat.le_of_lt (hbf ((List.pairwise_cons.mp hpair).1 q List.mem_cons_self))

/-- The head index is strictly below the head index of the tail. -/
theorem mem_head_lt_tail {x : Execution} (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size) {i : Nat} {e0 : Ev}
    {evs : List (Nat × Ev)}
    (hxev : ∀ p ∈ (i, e0) :: evs, x.event p.1 = some p.2)
    (hpair : ((i, e0) :: evs).Pairwise (fun p q => Hb x p.1 q.1)) :
    i < memHeadIdx x evs := by
  cases evs with
  | nil =>
    show i < x.size
    have h2 : (x.event i).isSome = true := by
      rw [hxev _ List.mem_cons_self]
      rfl
    exact (hdom i).mp h2
  | cons q _ =>
    exact hbf ((List.pairwise_cons.mp hpair).1 q List.mem_cons_self)

/-- Completeness of the remaining event list after dropping the head. -/
theorem mem_hcomplete_tail {x : Execution} (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size) {c : Ctx} {i : Nat} {e0 : Ev}
    {evs : List (Nat × Ev)}
    (hxev : ∀ p ∈ (i, e0) :: evs, x.event p.1 = some p.2)
    (hpair : ((i, e0) :: evs).Pairwise (fun p q => Hb x p.1 q.1))
    (hcomplete : ∀ j ev, x.event j = some ev →
      ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
      (j, ev) ∈ ((i, e0) :: evs) ∨ j ≤ memHeadIdx x ((i, e0) :: evs)) :
    ∀ j ev, x.event j = some ev → ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
      (j, ev) ∈ evs ∨ j ≤ memHeadIdx x evs := by
  intro j ev hj hctx
  rcases hcomplete j ev hj hctx with hmem | hle
  · simp only [List.mem_cons] at hmem
    rcases hmem with hmem | hmem
    · refine Or.inr ?_
      have hji : j = i := congrArg Prod.fst hmem
      rw [hji]
      exact mem_head_le_tail hbf hdom hxev hpair
    · exact Or.inl hmem
  · refine Or.inr ?_
    exact le_trans hle (mem_head_le_tail hbf hdom hxev hpair)

/-- A crash not at or before the allocation stays after the tail head. -/
theorem mem_crash_tail_conv {x : Execution} (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size) {c : Ctx} {i : Nat} {e0 : Ev}
    (he0 : e0 ≠ .crash) {evs : List (Nat × Ev)}
    (hxev : ∀ p ∈ (i, e0) :: evs, x.event p.1 = some p.2)
    (hpair : ((i, e0) :: evs).Pairwise (fun p q => Hb x p.1 q.1))
    (hcomplete : ∀ j ev, x.event j = some ev →
      ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
      (j, ev) ∈ ((i, e0) :: evs) ∨ j ≤ memHeadIdx x ((i, e0) :: evs)) :
    ∀ k a, x.event k = some .crash → (k ≤ a ∨ i ≤ k) →
      (k ≤ a ∨ memHeadIdx x evs ≤ k) := by
  have hmi : memHeadIdx x ((i, e0) :: evs) = i := rfl
  intro k a hk hle
  rcases hle with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    rcases hcomplete k .crash hk (Or.inr rfl) with hmem | hle2
    · simp only [List.mem_cons] at hmem
      rcases hmem with hmem | hmem
      · exfalso
        exact he0 (congrArg Prod.snd hmem).symm
      · cases evs with
        | nil => cases hmem
        | cons q qs =>
          have hmq : memHeadIdx x (q :: qs) = q.1 := rfl
          rcases List.mem_cons.mp hmem with h1 | h1
          · have h3 : k = q.1 := congrArg Prod.fst h1
            omega
          · have hpair2 := List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2
            exact Nat.le_of_lt (hbf (hpair2.1 _ h1))
    · exfalso
      have hki : k = i := by omega
      have hx1 := hxev _ List.mem_cons_self
      rw [← hki] at hx1
      rw [hk] at hx1
      exact he0 (Option.some.inj hx1).symm

/-- The past-allocation fact at the tail from the fact at the cons list, when
    the head is no allocation and the successor keeps the handle register. -/
theorem mem_hpast_tail {x : Execution} (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size) {c : Ctx} {i : Nat} {e0 : Ev}
    {evs : List (Nat × Ev)} {t t' : TCtl}
    (hxev : ∀ p ∈ (i, e0) :: evs, x.event p.1 = some p.2)
    (hpair : ((i, e0) :: evs).Pairwise (fun p q => Hb x p.1 q.1))
    (hcomplete : ∀ j ev, x.event j = some ev →
      ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
      (j, ev) ∈ ((i, e0) :: evs) ∨ j ≤ memHeadIdx x ((i, e0) :: evs))
    (hpast : ∀ a b g owner d shp,
      x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
      a < i → (∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k) →
      t.cap 1 = ⟨b, g, true⟩)
    (hheadNot : ∀ b g owner d shp, e0 ≠ .alloc c b 512 g owner 0 .data 0 d
      (fun _ => some (0, 1)) shp)
    (hcapEq : t'.cap 1 = t.cap 1) :
    ∀ a b g owner d shp,
      x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
      a < memHeadIdx x evs →
      (∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
      t'.cap 1 = ⟨b, g, true⟩ := by
  intro a b g owner d shp ha halt hnc
  have hle : i ≤ memHeadIdx x evs := mem_head_le_tail hbf hdom hxev hpair
  rw [hcapEq]
  rcases lt_trichotomy a i with hlt | heq | hgt
  · exact hpast a b g owner d shp ha hlt (fun k hk => by
      rcases hnc k hk with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (le_trans hle h1))
  · exfalso
    have hx1 := hxev _ List.mem_cons_self
    rw [← heq] at hx1
    exact hheadNot b g owner d shp (Option.some.inj (hx1.symm.trans ha))
  · exfalso
    have hmi : memHeadIdx x ((i, e0) :: evs) = i := rfl
    rcases hcomplete a _ ha (Or.inl ⟨rfl, rfl⟩) with hmem | hle2
    · simp only [List.mem_cons] at hmem
      rcases hmem with hmem | hmem
      · have hji : a = i := congrArg Prod.fst hmem
        omega
      · cases evs with
        | nil => cases hmem
        | cons q qs =>
          have halt' : a < q.1 := halt
          rcases List.mem_cons.mp hmem with h1 | h1
          · have h3 : a = q.1 := congrArg Prod.fst h1
            omega
          · have hpair2 := List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2
            have h5 : q.1 < a := hbf (hpair2.1 _ h1)
            omega
    · omega

/-- After a crash head, no earlier allocation in the same segment exists. -/
theorem mem_hpast_crash_absurd {x : Execution} (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size) {c : Ctx} {i : Nat}
    {evs : List (Nat × Ev)}
    (hxev : ∀ p ∈ (i, Ev.crash) :: evs, x.event p.1 = some p.2)
    (hpair : ((i, Ev.crash) :: evs).Pairwise (fun p q => Hb x p.1 q.1))
    (hcomplete : ∀ j ev, x.event j = some ev →
      ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
      (j, ev) ∈ ((i, Ev.crash) :: evs) ∨ j ≤ memHeadIdx x ((i, Ev.crash) :: evs)) :
    ∀ a b g owner d shp,
      x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
      a < memHeadIdx x evs →
      (∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) → False := by
  intro a b g owner d shp ha halt hnc
  have hle : i < memHeadIdx x evs := mem_head_lt_tail hbf hdom hxev hpair
  have hx1 := hxev _ List.mem_cons_self
  rcases lt_trichotomy a i with hlt | heq | hgt
  · rcases hnc i hx1 with h1 | h1 <;> omega
  · rw [heq] at ha
    rw [ha] at hx1
    cases hx1
  · have hmi : memHeadIdx x ((i, Ev.crash) :: evs) = i := rfl
    rcases hcomplete a _ ha (Or.inl ⟨rfl, rfl⟩) with hmem | hle2
    · simp only [List.mem_cons] at hmem
      rcases hmem with hmem | hmem
      · have hji : a = i := congrArg Prod.fst hmem
        omega
      · cases evs with
        | nil => cases hmem
        | cons q qs =>
          have halt' : a < q.1 := halt
          rcases List.mem_cons.mp hmem with h1 | h1
          · have h3 : a = q.1 := congrArg Prod.fst h1
            omega
          · have hpair2 := List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2
            have h5 : q.1 < a := hbf (hpair2.1 _ h1)
            omega
    · omega

/-- Before the first event of a thread, no allocation of its context lies in
    the same segment. -/
theorem mem_hpast_init_absurd {x : Execution} (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    {c : Ctx} {evs : List (Nat × Ev)}
    (hcomplete : ∀ j ev, x.event j = some ev →
      ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
      (j, ev) ∈ evs)
    (hpair : evs.Pairwise (fun p q => Hb x p.1 q.1)) :
    ∀ a b g owner d shp,
      x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
      a < memHeadIdx x evs →
      (∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) → False := by
  intro a b g owner d shp ha halt _
  have hmem := hcomplete a _ ha (Or.inl ⟨rfl, rfl⟩)
  cases evs with
  | nil => cases hmem
  | cons q qs =>
    have halt' : a < q.1 := halt
    have hhead := (List.pairwise_cons.mp hpair).1
    rcases List.mem_cons.mp hmem with h1 | h1
    · have h3 : a = q.1 := congrArg Prod.fst h1
      omega
    · have h5 : q.1 < a := hbf (hhead (a, _) h1)
      omega

/-- The since-allocation fact at a successor keeping the handle register, with
    the head index only advanced. -/
theorem mem_hsince_tail {x : Execution} {c : Ctx} {base n0 n1 : Nat} {t t' : TCtl}
    (hsince : ∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d shp,
      x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) ∧
      a < n0 ∧ b + 512 ≤ 2 ^ 64 ∧
      ∀ k, x.event k = some .crash → k ≤ a ∨ n0 ≤ k)
    (hcapEq : t'.cap 1 = t.cap 1) (hpc2 : base + 2 ≤ t'.pc → base + 2 ≤ t.pc)
    (hn : n0 ≤ n1)
    (hconv : ∀ k a, x.event k = some .crash → (k ≤ a ∨ n0 ≤ k) →
      (k ≤ a ∨ n1 ≤ k)) :
    ∀ b g, t'.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t'.pc → ∃ a owner d shp,
      x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) ∧
      a < n1 ∧ b + 512 ≤ 2 ^ 64 ∧
      ∀ k, x.event k = some .crash → k ≤ a ∨ n1 ≤ k := by
  intro b g hcap hpc'
  obtain ⟨a, owner, d, shp, ha, halt, hbound, hcrash⟩ := hsince b g (hcapEq ▸ hcap) (hpc2 hpc')
  exact ⟨a, owner, d, shp, ha, lt_of_lt_of_le halt hn, hbound,
    fun k hk => hconv k a hk (hcrash k hk)⟩

end Gabbro.Core.Goal.M1.Inout
