module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.PartnerB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The canonical hand-over and well-formedness of a partner execution (assignment K3-W1c,
  part 4): both read only event shapes other than answers, contexts, hardware flags,
  answer questions and happens-before, all preserved by a `recvOnly` map.
-/

/-- The canonical hand-over is the same for a partner execution. -/
theorem canonicalHandoff_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution)
    {i j : Nat} : canonicalHandoff (recvMap φ x).event i j ↔ canonicalHandoff x.event i j := by
  have hrel : ∀ k c l, (recvMap φ x).event k = some (.lockRelease c l) ↔
      x.event k = some (.lockRelease c l) :=
    fun k c l => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hacq : ∀ k c l r, (recvMap φ x).event k = some (.lockAcquire c l r) ↔
      x.event k = some (.lockAcquire c l r) :=
    fun k c l r => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hmark : ∀ k c p, (recvMap φ x).event k = some (.mark c p) ↔ x.event k = some (.mark c p) :=
    fun k c p => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hreq : ∀ k c p, (recvMap φ x).event k = some (.require c p) ↔
      x.event k = some (.require c p) :=
    fun k c p => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hgrant : ∀ k c d hh a shp, (recvMap φ x).event k = some (.grant c d hh a shp) ↔
      x.event k = some (.grant c d hh a shp) :=
    fun k c d hh a shp => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hshare : ∀ k c d hh shp, (recvMap φ x).event k = some (.share c d hh shp) ↔
      x.event k = some (.share c d hh shp) :=
    fun k c d hh shp => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hfree : ∀ k c hh d shp, (recvMap φ x).event k = some (.free c hh d shp) ↔
      x.event k = some (.free c hh d shp) :=
    fun k c hh d shp => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have halloc : ∀ k c b s g o l kk pp du ly shp,
      (recvMap φ x).event k = some (.alloc c b s g o l kk pp du ly shp) ↔
        x.event k = some (.alloc c b s g o l kk pp du ly shp) :=
    fun k c b s g o l kk pp du ly shp =>
      recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hask : ∀ k c q, (recvMap φ x).event k = some (.ask c q) ↔ x.event k = some (.ask c q) :=
    fun k c q => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hcrash : ∀ k, (recvMap φ x).event k = some .crash ↔ x.event k = some .crash :=
    fun k => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hlwait : ∀ k c l, (recvMap φ x).event k = some (.lockWait c l) ↔
      x.event k = some (.lockWait c l) :=
    fun k c l => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  simp only [canonicalHandoff]
  constructor <;> intro h
  · obtain ⟨hij, hcases⟩ := h
    refine ⟨hij, ?_⟩
    rcases hcases with ⟨c, c', l, rank, hi1, hj1, hmid⟩ | ⟨c, c', pp, hi1, hj1⟩ |
      ⟨c, d, hh, a, shp, e, hi1, hi2, hctx⟩ | ⟨⟨e, hi1⟩, hj1⟩ | ⟨c, d, hh, shp, e, hi1, hi2, hctx⟩ |
      ⟨c, hh, d, sz, aidx, shf, c2, b, s1, g, o, l, kk, pp, du, ly, hfree1, hlt, halloc1, sha, hj1,
        hov1, hov2⟩ | ⟨c, q, m, hi1, hi2, hqid⟩ | ⟨hi1, e, hi2⟩ | ⟨c, c', l, hi1, hi2⟩
    · refine Or.inl ⟨c, c', l, rank, (hrel i c l).mp hi1, (hacq j c' l rank).mp hj1, ?_⟩
      intro k hk1 hk2 c'' r
      obtain ⟨h1, h2⟩ := hmid k hk1 hk2 c'' r
      exact ⟨fun hc => h1 ((hrel k c'' l).mpr hc), fun hc => h2 ((hacq k c'' l r).mpr hc)⟩
    · exact Or.inr (Or.inl ⟨c, c', pp, (hmark i c pp).mp hi1, (hreq j c' pp).mp hj1⟩)
    · obtain ⟨e0, hj, rfl⟩ := recvMap_event_preimage hi2
      refine Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, shp, e0, (hgrant i c d hh a shp).mp hi1, hj, ?_⟩))
      rwa [recvOnly_ctx hφ] at hctx
    · obtain ⟨e0, hi0, rfl⟩ := recvMap_event_preimage hi1
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e0, hi0⟩, (hcrash j).mp hj1⟩)))
    · obtain ⟨e0, hj, rfl⟩ := recvMap_event_preimage hi2
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, shp, e0, (hshare i c d hh shp).mp hi1, hj,
        ?_⟩))))
      rwa [recvOnly_ctx hφ] at hctx
    · obtain ⟨c', o', l', k', pp', d', shp', ly', ha1, hno⟩ := halloc1
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hh, d, sz, aidx, shf, c2, b, s1, g, o,
        l, kk, pp, du, ly, (hfree i c hh d shf).mp hfree1, hlt, ⟨c', o', l', k', pp', d', shp', ly',        (halloc aidx c' hh.base sz hh.gen o' l' k' pp' d' ly' shp').mp ha1, ?_⟩,
        sha, (halloc j c2 b s1 g o l kk pp du ly sha).mp hj1, hov1, hov2⟩)))))
      intro a' c'' sz'' o'' l'' k'' pp'' d'' shp'' ly'' ha1' ha2 hc
      exact hno a' c'' sz'' o'' l'' k'' pp'' d'' shp'' ly'' ha1' ha2
        ((halloc a' c'' hh.base sz'' hh.gen o'' l'' k'' pp'' d'' ly'' shp'').mpr hc)
    · obtain ⟨m0, hj0, hqid0, -⟩ := recvMap_event_recv_elim hφ hi2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m0, (hask i c q).mp hi1,
        hj0, by rw [← hqid0]; exact hqid⟩))))))
    · obtain ⟨e0, hj0, rfl⟩ := recvMap_event_preimage hi2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(hcrash i).mp hi1, e0, hj0⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c, c', l, (hlwait i c l).mp hi1, (hlwait j c' l).mp hi2⟩)))))))
  · obtain ⟨hij, hcases⟩ := h
    refine ⟨hij, ?_⟩
    rcases hcases with ⟨c, c', l, rank, hi1, hj1, hmid⟩ | ⟨c, c', pp, hi1, hj1⟩ |
      ⟨c, d, hh, a, shp, e, hi1, hi2, hctx⟩ | ⟨⟨e, hi1⟩, hj1⟩ | ⟨c, d, hh, shp, e, hi1, hi2, hctx⟩ |
      ⟨c, hh, d, sz, aidx, shf, c2, b, s1, g, o, l, kk, pp, du, ly, hfree1, hlt, halloc1, sha, hj1,
        hov1, hov2⟩ | ⟨c, q, m, hi1, hi2, hqid⟩ | ⟨hi1, e, hi2⟩ | ⟨c, c', l, hi1, hi2⟩
    · refine Or.inl ⟨c, c', l, rank, (hrel i c l).mpr hi1, (hacq j c' l rank).mpr hj1, ?_⟩
      intro k hk1 hk2 c'' r
      obtain ⟨h1, h2⟩ := hmid k hk1 hk2 c'' r
      exact ⟨fun hc => h1 ((hrel k c'' l).mp hc), fun hc => h2 ((hacq k c'' l r).mp hc)⟩
    · exact Or.inr (Or.inl ⟨c, c', pp, (hmark i c pp).mpr hi1, (hreq j c' pp).mpr hj1⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, shp, φ j e, (hgrant i c d hh a shp).mpr hi1, ?_, ?_⟩))
      · show (x.event j).map (φ j) = some (φ j e)
        rw [hi2]
        rfl
      · rwa [recvOnly_ctx hφ]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨φ i e, ?_⟩, (hcrash j).mpr hj1⟩)))
      show (x.event i).map (φ i) = some (φ i e)
      rw [hi1]
      rfl
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, shp, φ j e,
        (hshare i c d hh shp).mpr hi1, ?_, ?_⟩))))
      · show (x.event j).map (φ j) = some (φ j e)
        rw [hi2]
        rfl
      · rwa [recvOnly_ctx hφ]
    · obtain ⟨c', o', l', k', pp', d', shp', ly', ha1, hno⟩ := halloc1
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hh, d, sz, aidx, shf, c2, b, s1, g, o,
        l, kk, pp, du, ly, (hfree i c hh d shf).mpr hfree1, hlt, ⟨c', o', l', k', pp', d', shp', ly',        (halloc aidx c' hh.base sz hh.gen o' l' k' pp' d' ly' shp').mpr ha1, ?_⟩,
        sha, (halloc j c2 b s1 g o l kk pp du ly sha).mpr hj1, hov1, hov2⟩)))))
      intro a' c'' sz'' o'' l'' k'' pp'' d'' shp'' ly'' ha1' ha2 hc
      exact hno a' c'' sz'' o'' l'' k'' pp'' d'' shp'' ly'' ha1' ha2
        ((halloc a' c'' hh.base sz'' hh.gen o'' l'' k'' pp'' d'' ly'' shp'').mp hc)
    · obtain ⟨m', hj', hqid', -⟩ := recvMap_event_of_recv hφ hi2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m', (hask i c q).mpr hi1,
        hj', by rw [hqid']; exact hqid⟩))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(hcrash i).mpr hi1, φ j e, ?_⟩)))))))
      show (x.event j).map (φ j) = some (φ j e)
      rw [hi2]
      rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c, c', l, (hlwait i c l).mpr hi1, (hlwait j c' l).mpr hi2⟩)))))))

/-- Well-formedness is preserved by a partner map. -/
theorem wellFormed_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {x : Execution}
    (hwf : x.WellFormed) : (recvMap φ x).WellFormed := by
  have hrel : ∀ k c l, (recvMap φ x).event k = some (.lockRelease c l) ↔
      x.event k = some (.lockRelease c l) :=
    fun k c l => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hacq : ∀ k c l r, (recvMap φ x).event k = some (.lockAcquire c l r) ↔
      x.event k = some (.lockAcquire c l r) :=
    fun k c l r => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hmark : ∀ k c p, (recvMap φ x).event k = some (.mark c p) ↔ x.event k = some (.mark c p) :=
    fun k c p => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hreq : ∀ k c p, (recvMap φ x).event k = some (.require c p) ↔
      x.event k = some (.require c p) :=
    fun k c p => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hgrant : ∀ k c d hh a shp, (recvMap φ x).event k = some (.grant c d hh a shp) ↔
      x.event k = some (.grant c d hh a shp) :=
    fun k c d hh a shp => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hshare : ∀ k c d hh shp, (recvMap φ x).event k = some (.share c d hh shp) ↔
      x.event k = some (.share c d hh shp) :=
    fun k c d hh shp => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hfree : ∀ k c hh d shp, (recvMap φ x).event k = some (.free c hh d shp) ↔
      x.event k = some (.free c hh d shp) :=
    fun k c hh d shp => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have halloc : ∀ k c b s g o l kk pp du ly shp,
      (recvMap φ x).event k = some (.alloc c b s g o l kk pp du ly shp) ↔
        x.event k = some (.alloc c b s g o l kk pp du ly shp) :=
    fun k c b s g o l kk pp du ly shp =>
      recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hask : ∀ k c q, (recvMap φ x).event k = some (.ask c q) ↔ x.event k = some (.ask c q) :=
    fun k c q => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hcrash : ∀ k, (recvMap φ x).event k = some .crash ↔ x.event k = some .crash :=
    fun k => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hlwait : ∀ k c l, (recvMap φ x).event k = some (.lockWait c l) ↔
      x.event k = some (.lockWait c l) :=
    fun k c l => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  refine ⟨?_, ?_, hwf.poIrrefl, hwf.poTrans, ?_, ?_, ?_, ?_, ?_,
    fun i j h => hwf.hbForward i j ((hb_recvMap hφ x).mp h)⟩
  · intro i
    show (((x.event i).map (φ i)).isSome = true) ↔ i < x.size
    rw [← hwf.domain i]
    cases hxi : x.event i with
    | none => exact Iff.rfl
    | some e => exact Iff.rfl
  · intro i j e1 e2 hpo hi1 hi2
    obtain ⟨e10, hi10, rfl⟩ := recvMap_event_preimage hi1
    obtain ⟨e20, hi20, rfl⟩ := recvMap_event_preimage hi2
    have hctx := hwf.poSameCtx i j e10 e20 hpo hi10 hi20
    rw [recvOnly_ctx hφ i e10, recvOnly_ctx hφ j e20]
    exact hctx
  · intro i j e1 e2 hij hi1 hi2 hctx hof1 hof2
    obtain ⟨e10, hi10, he1⟩ := recvMap_event_preimage hi1
    obtain ⟨e20, hi20, he2⟩ := recvMap_event_preimage hi2
    have hctx0 : e10.ctx = e20.ctx := by
      rw [← recvOnly_ctx hφ i e10, ← recvOnly_ctx hφ j e20, ← he1, ← he2]
      exact hctx
    have hof10 : e10.ofHw = false := by
      rw [← recvOnly_ofHw hφ i e10, ← he1]
      exact hof1
    have hof20 : e20.ofHw = false := by
      rw [← recvOnly_ofHw hφ j e20, ← he2]
      exact hof2
    exact hwf.poTotal i j e10 e20 hij hi10 hi20 hctx0 hof10 hof20
  · intro i j e1 e2 hpo hi1 hi2
    obtain ⟨e10, hi10, he1⟩ := recvMap_event_preimage hi1
    obtain ⟨e20, hi20, he2⟩ := recvMap_event_preimage hi2
    have h1 := (hwf.poProgram i j e10 e20 hpo hi10 hi20).1
    have h2 := (hwf.poProgram i j e10 e20 hpo hi10 hi20).2
    refine ⟨?_, ?_⟩
    · rw [he1, recvOnly_ofHw hφ i e10]
      exact h1
    · rw [he2, recvOnly_ofHw hφ j e20]
      exact h2
  · intro i j hho
    rcases hwf.handoffShape i j hho with ⟨c, c', l, rank, hi1, hj1⟩ | ⟨c, c', pp, hi1, hj1⟩ |
      ⟨c, d, hh, a, shp, e, hi1, hi2, hctx⟩ | ⟨⟨e, hi1⟩, hj1⟩ | ⟨c, d, hh, shp, e, hi1, hi2, hctx⟩ |
      ⟨⟨c, hh, d, shp, hi1⟩, c2, b, s1, g, o, l, kk, pp, du, ly, sha, hj1⟩ | ⟨c, q, m, hi1, hi2, hqid⟩ |
      ⟨hi1, e, hi2⟩ | ⟨c, c', l, hi1, hi2⟩
    · exact Or.inl ⟨c, c', l, rank, (hrel i c l).mpr hi1, (hacq j c' l rank).mpr hj1⟩
    · exact Or.inr (Or.inl ⟨c, c', pp, (hmark i c pp).mpr hi1, (hreq j c' pp).mpr hj1⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, shp, φ j e, (hgrant i c d hh a shp).mpr hi1, ?_, ?_⟩))
      · show (x.event j).map (φ j) = some (φ j e)
        rw [hi2]
        rfl
      · rwa [recvOnly_ctx hφ]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨φ i e, ?_⟩, (hcrash j).mpr hj1⟩)))
      show (x.event i).map (φ i) = some (φ i e)
      rw [hi1]
      rfl
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, shp, φ j e,
        (hshare i c d hh shp).mpr hi1, ?_, ?_⟩))))
      · show (x.event j).map (φ j) = some (φ j e)
        rw [hi2]
        rfl
      · rwa [recvOnly_ctx hφ]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨⟨c, hh, d, shp, (hfree i c hh d shp).mpr hi1⟩, c2, b, s1, g, o, l, kk, pp, du, ly, sha,
        (halloc j c2 b s1 g o l kk pp du ly sha).mpr hj1⟩)))))
    · obtain ⟨m', hj', hqid', -⟩ := recvMap_event_of_recv hφ hi2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m',
        (hask i c q).mpr hi1, hj', by rw [hqid']; exact hqid⟩))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(hcrash i).mpr hi1, φ j e, ?_⟩)))))))
      show (x.event j).map (φ j) = some (φ j e)
      rw [hi2]
      rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c, c', l, (hlwait i c l).mpr hi1, (hlwait j c' l).mpr hi2⟩)))))))
  · intro k i hk hi
    have hk0 := (hcrash k).mp hk
    exact (hb_recvMap hφ x).mpr (hwf.crashIn k i hk0 hi)
  · intro k j hk hj hlt
    have hk0 := (hcrash k).mp hk
    obtain ⟨e, he⟩ := hj
    obtain ⟨e0, he0, rfl⟩ := recvMap_event_preimage he
    exact (hb_recvMap hφ x).mpr (hwf.crashOut k j hk0 ⟨e0, he0⟩ hlt)

end Gabbro.Core.Goal.M1.FamB
