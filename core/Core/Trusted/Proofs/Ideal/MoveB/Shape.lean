module

public import Core.Trusted.Proofs.Ideal.MoveB.Fresh
public import Core.Trusted.Proofs.AB.Run.DomainDet
public import Core.Trusted.Proofs.Axiomatic.Flow

/-
  The form of an execution after the exchange of two neighbours: it is well formed again, and every context has the
  domain it had.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

/-- Every start of a context has a crash between it and the next one. -/
def StartsOnce (x : Execution) : Prop :=
  ∀ i j c₁ c₂ c' d₁ d₂, x.event i = some (.spawn c₁ c' d₁) → x.event j = some (.spawn c₂ c' d₂) → i ≠ j →
    x.CrashBetween i j ∨ x.CrashBetween j i

/-- An event before the exchange, with the event after it. -/
theorem Swapped.from_ (S : Swapped x y f m o c) {k : Nat} {e : Ev} (h : y.event k = some e) :
    ∃ e' g, x.event (f k) = some e' ∧ e'.ctx = e.ctx ∧ e'.ofHw = e.ofHw ∧ e = e'.recite g := by
  have h1 := S.ev (f k)
  rw [S.inv, h] at h1
  cases h2 : x.event (f k) with
  | none => rw [h2] at h1; cases h1
  | some e' =>
      rw [h2] at h1
      have h3 : e = e'.recite (cite f (f k)) := Option.some.inj h1
      exact ⟨e', _, rfl, by rw [h3, Ev.recite_ctx], by rw [h3, Ev.recite_ofHw], h3⟩

namespace Exchanged

/-- What stands where the quiet event stands is quiet. -/
theorem still_at (K : Exchanged x y f m o c) {j : Nat} {e : Ev} (he : x.event j = some e) (hj : j = m) :
    e.still = true := by
  obtain ⟨q, h1, h2, -⟩ := K.quiet
  rw [hj, h1] at he
  cases he
  exact h2

/-- Both neighbours are events. -/
theorem inside (K : Exchanged x y f m o c) (k : Nat) : f k < x.size ↔ k < x.size := by
  obtain ⟨hmo, hfm, hfo, hf⟩ := K.places
  obtain ⟨q, h1, -⟩ := K.quiet
  have h2 : m < x.size := (K.wf.domain m).mp (by rw [h1]; rfl)
  by_cases h3 : k = m
  · rw [h3, hfm]; omega
  · by_cases h4 : k = o
    · rw [h4, hfo]; omega
    · rw [hf k h3 h4]

theorem wellFormed (K : Exchanged x y f m o c) : y.WellFormed where
  domain i := by
    have h1 := K.ev (f i)
    rw [K.inv] at h1
    rw [h1, Option.isSome_map, K.wf.domain, K.size, K.inside]
  poSameCtx i j e1 e2 h h1 h2 := by
    obtain ⟨e1', _, h3, h4, -⟩ := K.from_ h1
    obtain ⟨e2', _, h5, h6, -⟩ := K.from_ h2
    rw [← h4, ← h6]
    exact K.wf.poSameCtx _ _ _ _ (K.level.po_back.mp h) h3 h5
  poIrrefl i h := K.wf.poIrrefl _ (K.level.po_back.mp h)
  poTrans i j k h h' := K.level.po_back.mpr (K.wf.poTrans _ _ _ (K.level.po_back.mp h) (K.level.po_back.mp h'))
  poTotal i j e1 e2 h h1 h2 h7 h8 h9 := by
    obtain ⟨e1', _, h3, h4, h10, -⟩ := K.from_ h1
    obtain ⟨e2', _, h5, h6, h11, -⟩ := K.from_ h2
    exact (K.wf.poTotal _ _ _ _ (fun h12 => h (K.inj h12)) h3 h5 (h4.trans (h7.trans h6.symm)) (h10.trans h8)
      (h11.trans h9)).imp K.level.po_back.mpr K.level.po_back.mpr
  poProgram i j e1 e2 h h1 h2 := by
    obtain ⟨e1', _, h3, -, h4, -⟩ := K.from_ h1
    obtain ⟨e2', _, h5, -, h6, -⟩ := K.from_ h2
    rw [← h4, ← h6]
    exact K.wf.poProgram _ _ _ _ (K.level.po_back.mp h) h3 h5
  handoffShape i j h := by
    rw [K.handy] at h
    rcases h.2 with ⟨a, b, l, r, h1, h2, -⟩ | h1 | h1 | h1 |
      ⟨a, h, d, sz, a', shp, c2, b, s, g, ow, l, k, p, du, ly, h1, -, -, shp2, h2, -⟩ | h1 | h1 | h1
    · exact Or.inl ⟨a, b, l, r, h1, h2⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨a, h, d, shp, h1⟩, ?_⟩))))
      rcases h2 with h2 | ⟨ct, h2⟩
      · exact ⟨c2, b, s, g, ow, l, k, p, du, ly, shp2, Or.inl h2⟩
      · exact ⟨c2, b, s, g, ow, l, k, p, du, ly, shp2, Or.inr ⟨c2, b, s, g, ow, l, k, p, du, ly, shp2, ct, h2⟩⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))))
  crashIn k i h h1 := by
    refine K.crash_in h (Option.isSome_iff_exists.mp ?_) h1
    have h2 := K.level.symm.fell h
    have h3 : f k < x.size := (K.wf.domain _).mp (by rcases h2.1 with h3 | h3 <;> rw [h3] <;> rfl)
    have h4 := K.ev (f i)
    rw [K.inv] at h4
    rw [h4, Option.isSome_map, K.wf.domain, K.inside]
    exact Nat.lt_trans h1 ((K.inside k).mp h3)
  crashOut k j h h1 h2 := K.crash_out h h1 h2
  hbForward i j h := K.forward h
  poIn i j h := by
    obtain ⟨h1, h2⟩ := K.wf.poIn _ _ (K.level.po_back.mp h)
    rw [K.size]
    exact ⟨(K.inside i).mp h1, (K.inside j).mp h2⟩

theorem startsOnce (K : Exchanged x y f m o c) (h : StartsOnce x) : StartsOnce y := by
  intro i j c₁ c₂ c' d₁ d₂ h1 h2 h3
  obtain ⟨h4, h5⟩ := K.back h1 rfl rfl
  obtain ⟨h6, h7⟩ := K.back h2 rfl rfl
  have h8 := (h _ _ _ _ _ _ _ h4 h6 fun h8 => h3 (K.inj h8)).imp (K.level.crashBetween h7) (K.level.crashBetween h5)
  rw [K.inv, K.inv] at h8
  exact h8

theorem domainAtDet (K : Exchanged x y f m o c) (h : StartsOnce x) (d : Ctx) {j : Nat} (hj : j ≠ m) :
    y.domainAtDet d (f j) = x.domainAtDet d j :=
  AB.domainAt_unique_of_spawnCrash K.wellFormed (K.startsOnce h) (domainAtDet_domainAt K.wellFormed d (f j))
    (K.level.domainAt hj (domainAtDet_domainAt K.wf d j))

end Exchanged

end Gabbro.Core.Axiomatic
