module

public import Core.MemoryModel.DRF
public import Mathlib.Order.Extension.Linear
public import Core.MemoryModel.DRFScA

/-
  DRF-SC over executions of B (PERFECT-MODEL §2.3, §8.6 item 3), completing the decomposition of
  `MemoryModelDRF`: every step of `po ∪ rf ∪ co ∪ rb` lies in RC11 happens-before or in `psc`
  reachability, the folded order `FoldedChainB` is transitive and irreflexive, and so a consistent
  execution with only `seq_cst` atomics and no race over `hbR` is sequentially consistent
  (`drf_sc`). Race freedom here is over `hbR`; `RaceFreeR.raceFree` records that it implies the
  access-access conjunct of B's own `RaceFree` leg, not conversely (and not the leg's drain
  conjuncts, whose pairs are no accesses and which `hbR` race freedom does not order).
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- The folded order: `hbR`, or `hbR?` then `psc` reachability then `hbR?`. -/
def FoldedChainB (x : Execution) (co : Nat → Nat → Prop) (a b : Nat) : Prop :=
  HbR x a b ∨ ∃ c d, (c = a ∨ HbR x a c) ∧ Reach (Psc x co) c d ∧ (d = b ∨ HbR x d b)

theorem chain_link {x : Execution} {a b y : Nat} (hx : a = b ∨ HbR x a b)
    (hy : y = b ∨ HbR x b y) : a = y ∨ HbR x a y := by
  cases hx with
  | inl hx =>
      subst hx
      cases hy with
      | inl hy => exact Or.inl hy.symm
      | inr hy => exact Or.inr hy
  | inr hx =>
      cases hy with
      | inl hy => subst hy; exact Or.inr hx
      | inr hy => exact Or.inr (HbR.trans hx hy)

/-- The endpoints of a `psc` path are `seq_cst`. -/
theorem psc_reach_sc {x : Execution} {co : Nat → Nat → Prop} {a b : Nat}
    (h : Reach (Psc x co) a b) : IsSc x a ∧ IsSc x b := by
  induction h with
  | step hstep => exact ⟨hstep.1, hstep.2.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- Two `psc` stretches joined by `hbR` form one (with only `seq_cst` atomics). -/
theorem psc_glue {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : OnlyScB x) {c d c' d' : Nat}
    (h1 : Reach (Psc x co) c d) (hm : d = c' ∨ HbR x d c')
    (h2 : Reach (Psc x co) c' d') : Reach (Psc x co) c d' := by
  cases hm with
  | inl hm => rw [← hm] at h2; exact Reach.trans h1 h2
  | inr hm =>
      exact Reach.trans h1
        (Reach.trans (hbR_sc_psc hk hn (psc_reach_sc h1).2 (psc_reach_sc h2).1 hm) h2)

theorem FoldedChainB_trans {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : OnlyScB x) {a b e : Nat}
    (h1 : FoldedChainB x co a b) (h2 : FoldedChainB x co b e) : FoldedChainB x co a e := by
  cases h1 with
  | inl h1 =>
      cases h2 with
      | inl h2 => exact Or.inl (HbR.trans h1 h2)
      | inr h2' =>
          obtain ⟨c', d', hc', hcd', hd'⟩ := h2'
          refine Or.inr ⟨c', d', Or.inr ?_, hcd', hd'⟩
          cases hc' with
          | inl hc' => rw [hc']; exact h1
          | inr hc' => exact HbR.trans h1 hc'
  | inr h1' =>
      obtain ⟨c, d, hc, hcd, hd⟩ := h1'
      cases h2 with
      | inl h2 =>
          refine Or.inr ⟨c, d, hc, hcd, Or.inr ?_⟩
          cases hd with
          | inl hd => rw [hd]; exact h2
          | inr hd => exact HbR.trans hd h2
      | inr h2' =>
          obtain ⟨c', d', hc', hcd', hd'⟩ := h2'
          exact Or.inr ⟨c, d', hc, psc_glue hk hn hcd (chain_link hd hc') hcd', hd'⟩

theorem FoldedChainB_irrefl {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : OnlyScB x) (a : Nat) : ¬ FoldedChainB x co a a := by
  rintro (h | ⟨c, d, hc, hcd, hd⟩)
  · exact hb_irrefl_of_wellFormed hk.wellFormed a (HbR_hb h)
  · cases chain_link hd hc with
    | inl hdc =>
        rw [hdc] at hcd
        exact hk.psc c hcd
    | inr hdc =>
        exact hk.psc c
          (Reach.trans hcd (hbR_sc_psc hk hn (psc_reach_sc hcd).2 (psc_reach_sc hcd).1 hdc))

/-- **DRF-SC.** A consistent execution (in the fragment of `MemoryModel`: `co` named, every read
    naming a writing access) whose atomic accesses are all `seq_cst` and which is race-free over
    `hbR` is sequentially consistent: `po ∪ rf ∪ co ∪ rb` is acyclic. -/
theorem drf_sc {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : OnlyScB x) (hr : RaceFreeR x) :
    ScConsistentB x co := by
  intro a ha
  have key : ∀ {u v : Nat}, Reach (ScEdge x co) u v → Reach (FoldedChainB x co) u v := by
    intro u v huv
    induction huv with
    | step hstep =>
        cases scEdge_embed hk hn hr hstep with
        | inl h => exact Reach.step (Or.inl h)
        | inr h => exact Reach.step (Or.inr ⟨_, _, Or.inl rfl, h, Or.inl rfl⟩)
    | trans _ _ ih1 ih2 => exact Reach.trans ih1 ih2
  have key2 : ∀ {u v : Nat}, Reach (FoldedChainB x co) u v → FoldedChainB x co u v := by
    intro u v huv
    induction huv with
    | step hstep => exact hstep
    | trans _ _ ih1 ih2 => exact FoldedChainB_trans hk hn ih1 ih2
  exact FoldedChainB_irrefl hk hn a (key2 (key ha))

/-- The reflexive-transitive closure of a relation on event indices. -/
def ReflReach (r : Nat → Nat → Prop) (a b : Nat) : Prop := a = b ∨ Reach r a b

/-- The reflexive closure of an acyclic relation is a partial order. -/
theorem reflReach_partialOrder {r : Nat → Nat → Prop} (h : Acyclic r) :
    IsPartialOrder Nat (ReflReach r) where
  refl _ := Or.inl rfl
  trans {a b c} hab hbc := by
    cases hab with
    | inl hab =>
        rw [hab]
        exact hbc
    | inr hab =>
        cases hbc with
        | inl hbc =>
            rw [← hbc]
            exact Or.inr hab
        | inr hbc => exact Or.inr (Reach.trans hab hbc)
  antisymm {a b} hab hba := by
    cases hab with
    | inl hab =>
        rw [hab]
    | inr hab =>
        cases hba with
        | inl hba =>
            rw [← hba]
        | inr hba => exact absurd (Reach.trans hab hba) (h _)

/-- Szpilrajn for an acyclic relation on event indices: a strict total order containing it. -/
theorem linear_extension {r : Nat → Nat → Prop} (h : Acyclic r) :
    ∃ T : Nat → Nat → Prop, (∀ a b c, T a b → T b c → T a c) ∧ (∀ a, ¬ T a a) ∧
      (∀ a b, a ≠ b → T a b ∨ T b a) ∧ (∀ a b, r a b → T a b) := by
  haveI := reflReach_partialOrder h
  obtain ⟨s, hs, hRs⟩ := extend_partialOrder (ReflReach r)
  haveI := hs
  refine ⟨fun a b => s a b ∧ a ≠ b, ?_, ?_, ?_, ?_⟩
  · intro a b c hab hbc
    refine ⟨IsTrans.trans (r := s) _ _ _ hab.1 hbc.1, ?_⟩
    rintro rfl
    exact hab.2 (Std.Antisymm.antisymm (r := s) _ _ hab.1 hbc.1)
  · intro a ha
    exact ha.2 rfl
  · intro a b hne
    cases Std.Total.total (r := s) a b with
    | inl h1 => exact Or.inl ⟨h1, hne⟩
    | inr h1 => exact Or.inr ⟨h1, fun e => hne e.symm⟩
  · intro a b hab
    refine ⟨hRs a b (Or.inr (Reach.step hab)), ?_⟩
    rintro rfl
    exact h a (Reach.step hab)

/-- A sequentially consistent execution is an interleaving on one memory: there is a strict
    total order of all indices (in particular of the events below `size`) extending program
    order and the write order, putting every read that names a source after the write it reads,
    in which no other write to the read's location lies between the two — every such read reads
    the last write before it. Initial reads are not covered by the last-write clause; they
    stand before every write by `Rb`'s initial clause. -/
theorem sc_interleaving {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hsc : ScConsistentB x co) :
    ∃ T : Nat → Nat → Prop, (∀ a b c, T a b → T b c → T a c) ∧ (∀ a, ¬ T a a) ∧
      (∀ a b, a ≠ b → T a b ∨ T b a) ∧ (∀ a b, x.po a b → T a b) ∧
      (∀ a b, co a b → T a b) ∧
      (∀ w r, Rf x w r → T w r ∧
        ∀ w', IsWrite x w' → SameLoc x w' r → T w' r → w' = w ∨ T w' w) := by
  obtain ⟨T, htr, hirr, htot, hext⟩ := linear_extension hsc
  refine ⟨T, htr, hirr, htot, fun a b h => hext a b (Or.inl h),
    fun a b h => hext a b (Or.inr (Or.inr (Or.inl h))), ?_⟩
  intro w r hrf
  refine ⟨hext w r (Or.inr (Or.inl hrf)), ?_⟩
  intro w' hw' ho hT
  by_cases he : w' = w
  · exact Or.inl he
  · have hort : SameLoc x w' w := by
      obtain ⟨l, hlw, hlr⟩ := rf_sameLoc hk hrf
      exact sameLoc_trans ho ⟨l, hlr, hlw⟩
    obtain ⟨l, hlw', hlw⟩ := hort
    cases hk.coWellFormed.total w' w l hlw' hlw hw' (hk.sourcesWrite w r hrf) he with
    | inl hmo => exact Or.inr (hext _ _ (Or.inr (Or.inr (Or.inl hmo))))
    | inr hmo =>
        have hne : r ≠ w' := by
          rintro rfl
          exact hirr _ hT
        have hrb : Rb x co r w' := Or.inl ⟨w, hrf, hmo, hne⟩
        exact absurd (htr _ _ _ hT (hext _ _ (Or.inr (Or.inr (Or.inr hrb))))) (hirr _)

end Gabbro.Core.Ref
