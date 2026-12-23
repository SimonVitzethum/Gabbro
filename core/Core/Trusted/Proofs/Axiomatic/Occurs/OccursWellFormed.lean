module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursRun
import Mathlib.Tactic.IntervalCases

/-
  The witness run is well formed. Every happens-before edge goes from a smaller index to a larger one:
  program-order edges do by definition, handoff edges do by definition, and each synchronisation edge
  does because the run holds a single access, a single spawn answered by context 1, a single matching
  end-of-context and join pair, and a single matching question and answer. Irreflexivity follows.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The single access of the run never releases. -/
theorem accessReleasesFalse : ∀ (i : Nat) (h : Handle) (e : Event) (a : Option Nat) (d : Nat),
    occursEvs[i]? = some (.access h e a d) → e.order.releases = false := by
  intro i h e a d hh
  obtain ⟨rfl, _, rfl, _, _⟩ := uniqAccess i h e a d hh
  rfl

/-- The single access of the run never acquires. -/
theorem accessAcquiresFalse : ∀ (i : Nat) (h : Handle) (e : Event) (a : Option Nat) (d : Nat),
    occursEvs[i]? = some (.access h e a d) → e.order.acquires = false := by
  intro i h e a d hh
  obtain ⟨rfl, _, rfl, _, _⟩ := uniqAccess i h e a d hh
  rfl

/-- Only index 26 runs in context 1. -/
theorem ctx1Idx : ∀ j e, occursEvs[j]? = some e → e.ctx = 1 → j = 26 := by
  intro j e hj hc
  have hb := occursEvLt j _ hj
  interval_cases j <;> cases hj <;> cases hc <;> rfl

/-- Every synchronisation edge of the witness run goes forward in the list. -/
theorem occursSwForward : ∀ i j, Sw occursX i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr, ha, hrf⟩ := h
    have hrel := accessReleasesFalse i h1 e1 a1 d1 hi
    rw [hrel] at hr
    cases hr
  · exact h.1
  · obtain ⟨c, c', d, e, _, hi, hj, hctx, _⟩ := h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqSpawn i c c' d hi
    have hj26 := ctx1Idx j e hj hctx
    omega
  · obtain ⟨c, c', shp, hi, hj, _⟩ := h
    rcases uniqEndCtx i c' shp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨rfl, _, _⟩ := uniqJoin j c 2 hj
      decide
    · obtain ⟨_, _, hc⟩ := uniqJoin j c 99 hj
      exact absurd hc (by decide)
  · exact h.1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, hpdr, _⟩ := h
    exact hpdr.2.2.2.1
  · obtain ⟨_, _, _, _, _, hpend⟩ := h
    exact hpend.2.2.2.1
  · obtain ⟨_, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij

/-- Every happens-before edge of the witness run goes forward in the list. -/
theorem occursHbForward : ∀ i j, Hb occursX i j → i < j := by
  intro i j h
  induction h with
  | po h => exact h.1
  | sw h => exact occursSwForward _ _ h
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- The witness run is well formed. -/
theorem occursWf : occursX.WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro h
      have h' : (occursEvs[i]?).isSome = true := h
      by_contra hc
      have hc' : ¬ i < occursEvs.length := hc
      have hle : occursEvs.length ≤ i := by omega
      have hn : occursEvs[i]? = none := List.getElem?_eq_none_iff.mpr hle
      rw [hn] at h'
      simp only [Option.isSome_none] at h'
      cases h'
    · intro h
      have h' : i < occursEvs.length := h
      show (occursEvs[i]?).isSome = true
      rw [List.getElem?_eq_getElem h']
      rfl
  · intro i j e1 e2 hpo he1 he2
    have he1' : occursEvs[i]? = some e1 := he1
    have he2' : occursEvs[j]? = some e2 := he2
    obtain ⟨_, a, b, ha, hb, hctx, _, _⟩ := hpo
    have ha1 : e1 = a := Option.some.inj (he1'.symm.trans ha)
    have hb1 : e2 = b := Option.some.inj (he2'.symm.trans hb)
    rw [ha1, hb1]
    exact hctx
  · intro i h
    exact absurd h.1 (Nat.lt_irrefl i)
  · intro i j k hij hjk
    obtain ⟨hlt1, a, b, ha, hb, hctx1, hfa, _⟩ := hij
    obtain ⟨hlt2, b', c, hb', hc, hctx2, _, hfc⟩ := hjk
    have hbb : b = b' := Option.some.inj (hb.symm.trans hb')
    refine ⟨Nat.lt_trans hlt1 hlt2, a, c, ha, hc, ?_, hfa, hfc⟩
    rw [hbb] at hctx1
    exact hctx1.trans hctx2
  · intro i j e1 e2 hne he1 he2 hctx hf1 hf2
    have he1' : occursEvs[i]? = some e1 := he1
    have he2' : occursEvs[j]? = some e2 := he2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl ⟨hlt, e1, e2, he1', he2', hctx, hf1, hf2⟩
    · exact Or.inr ⟨hlt, e2, e1, he2', he1', hctx.symm, hf2, hf1⟩
  · intro i j e1 e2 hpo he1 he2
    obtain ⟨_, a, b, ha, hb, _, hfa, hfb⟩ := hpo
    have ha1 : e1 = a := Option.some.inj ((he1 : occursEvs[i]? = some e1).symm.trans ha)
    have hb1 : e2 = b := Option.some.inj ((he2 : occursEvs[j]? = some e2).symm.trans hb)
    rw [ha1, hb1]
    exact ⟨hfa, hfb⟩
  · intro i j h
    rcases h with ⟨_, ⟨c, c', l, rank, hrel, hacq, _⟩ | ⟨c, d, h, a, e, hrel, hacq, he⟩ | ⟨⟨e, hrel⟩, hacq⟩ | ⟨c, d, h, e, hrel, hacq, he⟩ |
      ⟨c, h, d, sz, a, shf, c2, b, s, g, o, l, k, p, du, ly, hrel, _, ⟨_, _, _, _, _, _, _, _, _, _⟩, sha, hacq, _, _⟩ | ⟨c, q, m, hrel, hacq, hq⟩ | ⟨hrel, e, hacq⟩ | ⟨c, c', lw, hrel, hacq⟩⟩
    · exact Or.inl ⟨c, c', l, rank, hrel, hacq⟩
    · exact Or.inr (Or.inl ⟨c, d, h, a, e, hrel, hacq, he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨e, hrel⟩, hacq⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, h, e, hrel, hacq, he⟩)))
    · rcases hacq with hev | ⟨cv, hev⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨c, h, d, shf, hrel⟩, c2, b, s, g, o, l, k, p, du, ly, sha, Or.inl hev⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨c, h, d, shf, hrel⟩, c2, b, s, g, o, l, k, p, du, ly, sha, Or.inr ⟨c2, b, s, g, o, l, k, p, du, ly, sha, cv, hev⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m, hrel, hacq, hq⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hrel, e, hacq⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, c', lw, hrel, hacq⟩))))))
  · intro k i hk hik
    have hk' : occursEvs[k]? = some .crash ∨ occursEvs[k]? = some .crashWarm := hk
    have hkl : k < occursEvs.length := by rcases hk' with h1 | h1 <;> exact (List.getElem_of_getElem? h1).1
    cases he : occursEvs[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at he
      omega
    | some e =>
      exact Hb.sw (Or.inr (Or.inl ⟨hik, Or.inr (Or.inr (Or.inl ⟨⟨e, he⟩, hk'⟩))⟩))
  · intro k j hk hj hkj
    obtain ⟨e, he⟩ := hj
    have hk' : occursEvs[k]? = some .crash ∨ occursEvs[k]? = some .crashWarm := hk
    have he' : occursEvs[j]? = some e := he
    exact Hb.sw (Or.inr (Or.inl ⟨hkj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk', e, he'⟩))))))⟩))
  · exact occursHbForward
  · intro i j h
    obtain ⟨_, _, _, h1, h2, _⟩ := h
    exact ⟨(List.getElem?_eq_some_iff.mp h1).1, (List.getElem?_eq_some_iff.mp h2).1⟩

end Gabbro.Core.Axiomatic
