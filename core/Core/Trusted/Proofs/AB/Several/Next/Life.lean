module

public import Core.Trusted.Proofs.AB.Several.Next.Base
public import Core.Trusted.Proofs.Asked

/-
  The life of the cells and the handles of the contexts below an index is the same in two executions of B that are the
  same there (`Kin`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

namespace Kin

variable {x y : Execution} {n : Nat} (T : Kin x y n)
include T

theorem ends {f b g : Nat} (hf : f < n) (h : x.Ends f b g) : y.Ends f b g := by
  rcases h with ⟨c, h, d, shp, h1, h2, h3, h4⟩ | ⟨c, h, shp, h1, h2⟩ | ⟨c, h, shp, h1, h2⟩
  · exact .inl ⟨c, h, d, shp, T.old hf h1, h2, h3, fun ⟨r, c, h, s, h5, h6, h7⟩ =>
      h4 ⟨r, c, h, s, h5, T.symm.old (Nat.lt_trans h5 hf) h6, h7⟩⟩
  · exact .inr (.inl ⟨c, h, shp, T.old hf h1, h2⟩)
  · exact .inr (.inr ⟨c, h, shp, T.old hf h1, h2⟩)

theorem endedBefore {b g i : Nat} (hi : i ≤ n) (h : x.EndedBefore b g i) : y.EndedBefore b g i := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, h1, T.ends (Nat.lt_of_lt_of_le h1 hi) h2⟩

theorem gives {c : Ctx} {h : Handle} {s : Nat} (hs : s < n) : y.Gives c h s ↔ x.Gives c h s := by
  unfold Execution.Gives; rw [T.event s hs]

theorem loses {c : Ctx} {h : Handle} {s : Nat} (hs : s < n) : y.Loses c h s ↔ x.Loses c h s := by
  unfold Execution.Loses; rw [T.event s hs]

theorem losesSelf {c : Ctx} {h : Handle} {s : Nat} (hs : s < n) :
    y.LosesSelf c h s ↔ x.LosesSelf c h s := by
  unfold Execution.LosesSelf; rw [T.event s hs]

theorem holds {c : Ctx} {h : Handle} {i : Nat} (hi : i < n) (H : x.Holds c h i) : y.Holds c h i := by
  obtain ⟨s, h1, h2, h3⟩ := H
  refine ⟨s, (T.hb _ _ hi).mpr h1, (T.gives (T.ltl h1 hi)).mpr h2, fun l h4 h5 h6 => ?_⟩
  have hl := T.symm.ltl h5 hi
  exact h3 l ((T.hb _ _ hl).mp h4) ((T.hb _ _ hi).mp h5) ((T.loses hl).mp h6)

theorem staleBefore {hw : Hw} {c : Ctx} {h : Handle} {i : Nat} (hi : i < n) (H : x.StaleBefore hw c h i) :
    y.StaleBefore hw c h i := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := H
  have hr := Nat.lt_trans h1 hi
  refine ⟨r, h1, h2.imp (T.ends hr) (T.losesSelf hr).mpr, fun f h6 h7 h8 => h3 f h6 h7 (T.symm.old (Nat.lt_trans h7 hi)
    h8), fun f h6 h7 h8 => h4 f h6 h7 (T.symm.old (Nat.lt_trans h7 hi) h8), h5.imp_right ?_⟩
  rintro ⟨h6, h7, h', h8, h9, h10⟩
  exact ⟨T.ends hr h6, fun q c' h' s h11 h12 => h7 q c' h' s h11 (T.symm.old (Nat.lt_trans h11 hi) h12), h', h8, h9,
    T.holds hi h10⟩

/-- A cell in use stays so, if no event from `n` on ends it before. -/
theorem liveAt {i b g : Nat} (hi : i < n) (he : ∀ f, n ≤ f → ¬ y.Ends f b g) (H : x.LiveAt i b g) :
    y.LiveAt i b g := by
  obtain ⟨a, s, o, l, k, p, h1, h2, h3, h4⟩ := H
  refine ⟨a, s, o, l, k, p, T.created (T.ltl h2 hi) h1, (T.hb _ _ hi).mpr h2,
    fun h => h3 (T.symm.crashBetween hi h), fun f h5 => ?_⟩
  rcases Nat.lt_or_ge f n with hf | hf
  · exact (h4 f (T.symm.ends hf h5)).imp_right (T.hb _ _ hf).mpr
  · exact (he f hf h5).elim

theorem count {i : Nat} (hi : i < n) (c : Ctx) (m : Nat) :
    y.recvCount i c m = x.recvCount i c m ∧ y.askCount i c m = x.askCount i c m := by
  have he : ∀ k, k < i → y.event k = x.event k := fun k hk => T.event k (Nat.lt_trans hk hi)
  have h := fun k hk => cutBefore_congr he (fun j k _ hk => T.hb j k (Nat.lt_trans hk hi)) (k := k) hk
  rw [askCount_eq, askCount_eq, recvCount_eq, recvCount_eq]
  exact ⟨picked_congr he h, picked_congr he h⟩

end Kin
end Gabbro.Core.Axiomatic
