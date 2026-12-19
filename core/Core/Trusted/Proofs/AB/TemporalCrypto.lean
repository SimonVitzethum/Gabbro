module

public import Core.Trusted.Proofs.AB.Agree.Temporal
public import Core.Trusted.Proofs.AB.Agree.Crypto

/-!
  Temporal safety of the reading, completed with the wrap and nonce clauses cryptographic
  hygiene already gives for the reading, which `Agree.Temporal` cannot import without a cycle.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The reading of a run of A is temporally safe. -/
theorem agree_temporal {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.Temporal (readX dom dR run) := by
  refine ⟨fun i ev c h he hu => ?_, fun i c key dest he => ?_,
    fun i c key nl v purpose algo dur nf he => ?_, fun f g base gen hf hg => ?_,
    fun a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb => ?_⟩
  · by_cases hct : ∃ c' a b d fa fb, ev = .ctEq c' a b d fa fb
    · obtain ⟨c', a, b, d, fa, fb, rfl⟩ := hct
      obtain ⟨rfl, hh⟩ := hu
      exact ctEq_use hR he hh
    · have hne : ∀ c' a b d fa fb, ev ≠ .ctEq c' a b d fa fb :=
        fun c' a b d fa fb h => hct ⟨c', a, b, d, fa, fb, h⟩
      obtain ⟨r, cap, hr, hcu, hcap, hc⟩ := use_of_ev hR he hu hne
      subst hcap hc
      exact ⟨holds_of_use hR hr hcu, live_of_use hR hr hcu⟩
  · have h := (agree_cryptoHygiene hR).2.2.1 i c key dest he
    obtain ⟨_, ⟨b, size, gen, owner, label, kind, purpose, n, _, hb, _, hlive, _, hd, hholds, hdb, hdg, hwr⟩, _⟩ := h
    exact ⟨hd, hholds, hdb.trans hb, hwr, by rw [hdb, hdg]; exact hlive⟩
  · have h := (agree_cryptoHygiene hR).2.1 i c key (some (nl, v)) purpose algo dur nf he
    obtain ⟨_, _, _, hnc⟩ := h
    obtain ⟨hn, hh, hb, hl, _⟩ := (hnc nl v rfl).1
    exact ⟨hn, hh, hb, hl⟩
  · have once : ∀ f g, f < g → (readX dom dR run).Ends f base gen → (readX dom dR run).Ends g base gen → False := by
      intro f g hfg hf hg
      obtain ⟨r, cap, hr, hcu, hl, hgn⟩ := end_used hg
      have hgl : g < run.length := (List.getElem?_eq_some_iff.mp hr).1
      obtain ⟨_, cell, hcell, hlive, hgen⟩ := usable_of_use hR hr hcu
      rw [hl] at hcell
      exact noEnds dom run hR.guar.memorySafe (Nat.le_of_lt hgl) hcell (hgen.symm.trans hgn) hlive f hfg hf
    rcases Nat.lt_trichotomy f g with h | h | h
    · exact (once f g h hf hg).elim
    · exact h
    · exact (once g f h hg hf).elim
  · by_cases hab : a = b
    · exact hab
    · rcases ha with ⟨c1, d1, y1, shp1, ha'⟩ | ⟨c1, d1, y1, shp1, cv1, ha'⟩ <;>
        rcases hb with ⟨c2, d2, y2, shp2, hb'⟩ | ⟨c2, d2, y2, shp2, cv2, hb'⟩
      · exact (reading_freshGen _ run dom a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) hab (Or.inl ha') (Or.inl hb')).elim
      · exact (reading_freshGen _ run dom a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) cv2 hab (Or.inl ha') (Or.inr hb')).elim
      · exact (reading_freshGen _ run dom a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv1 (fun _ => 0) hab (Or.inr ha') (Or.inl hb')).elim
      · exact (reading_freshGen _ run dom a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv1 cv2 hab (Or.inr ha') (Or.inr hb')).elim


end Gabbro.Core.AB
