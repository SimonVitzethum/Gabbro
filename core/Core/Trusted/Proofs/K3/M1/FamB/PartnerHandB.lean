module

public import Core.Trusted.Proofs.K3.M1.FamB.PartnerB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The canonical hand-over is the same for a partner execution: it reads only event
    shapes, contexts and answer questions. -/
theorem canonicalHandoff_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution)
    {i j : Nat} : canonicalHandoff (recvMap φ x).event i j ↔ canonicalHandoff x.event i j := by
  have hnr : ∀ {k : Nat} {e : Ev}, (∀ c m, e ≠ .recv c m) →
      ((recvMap φ x).event k = some e ↔ x.event k = some e) :=
    fun hk => recvMap_event_eq_of_not_recv hφ hk
  simp only [canonicalHandoff]
  constructor <;> intro h
  · obtain ⟨hij, hcases⟩ := h
    refine ⟨hij, ?_⟩
    rcases hcases with ⟨c, c', l, rank, hi1, hj1, hmid⟩ | ⟨c, c', pp, hi1, hj1⟩ |
      ⟨c, d, hh, a, e, hi1, hi2, hctx⟩ | ⟨⟨e, hi1⟩, hj1⟩ | ⟨c, d, hh, e, hi1, hi2, hctx⟩ |
      ⟨c, hh, d, sz, aidx, hlt, halloc, hj1, hover⟩ | ⟨c, q, m, hi1, hi2, hqid⟩ |
      ⟨hi1, e, hi2⟩ | ⟨c, c', l, hi1, hi2⟩
    · refine Or.inl ⟨c, c', l, rank, (hnr (fun c0 m hc => by cases hc)).mp hi1,
        (hnr (fun c0 m hc => by cases hc)).mp hj1, ?_⟩
      intro k hk1 hk2 c'' r
      obtain ⟨h1, h2⟩ := hmid k hk1 hk2 c'' r
      exact ⟨fun hc => h1 ((hnr (fun c0 m hc => by cases hc)).mp hc),
        fun hc => h2 ((hnr (fun c0 m hc => by cases hc)).mp hc)⟩
    · exact Or.inr (Or.inl ⟨c, c', pp, (hnr (fun c0 m hc => by cases hc)).mp hi1,
        (hnr (fun c0 m hc => by cases hc)).mp hj1⟩)
    · obtain ⟨e0, hj, rfl⟩ := recvMap_event_preimage hi2
      refine Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, e0, (hnr (fun c0 m hc => by cases hc)).mp hi1,
        hj, ?_⟩))
      rwa [recvOnly_ctx hφ] at hctx
    · obtain ⟨e0, hi0, rfl⟩ := recvMap_event_preimage hi1
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e0, hi0⟩,
        (hnr (fun c0 m hc => by cases hc)).mp hj1⟩)))
    · obtain ⟨e0, hj, rfl⟩ := recvMap_event_preimage hi2
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, e0,
        (hnr (fun c0 m hc => by cases hc)).mp hi1, hj, ?_⟩))))
      rwa [recvOnly_ctx hφ] at hctx
    · obtain ⟨hfree, hlast, hj2, hover2⟩ := ⟨hi1, halloc, hj1, hover⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hh, d, sz, aidx, hlt, ?_, hj2,
        hover2⟩)))))
      obtain ⟨c', o', l', k', p', d', ly', halloc2, hno⟩ := hlast
      refine ⟨c', o', l', k', p', d', ly', (hnr (fun c0 m hc => by cases hc)).mp halloc2, ?_⟩
      intro a' c'' sz'' o'' l'' k'' p'' d'' ly'' ha1 ha2 hc
      exact hno a' c'' sz'' o'' l'' k'' p'' d'' ly'' ha1 ha2
        (((hnr (fun c0 m hc => by cases hc)).mp hc))
    · obtain ⟨m0, hj0, hqid0, -⟩ := recvMap_event_recv_elim hφ hi2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m0,
        (hnr (fun c0 m hc => by cases hc)).mp hi1, hj0, by rw [← hqid0]; exact hqid⟩))))))
    · obtain ⟨e0, hj0, rfl⟩ := recvMap_event_preimage hi2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(hnr (fun c0 m hc => by cases hc)).mp hi1, e0, hj0⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c, c', l, (hnr (fun c0 m hc => by cases hc)).mp hi1,
        (hnr (fun c0 m hc => by cases hc)).mp hi2⟩)))))))
  · obtain ⟨hij, hcases⟩ := h
    refine ⟨hij, ?_⟩
    rcases hcases with ⟨c, c', l, rank, hi1, hj1, hmid⟩ | ⟨c, c', pp, hi1, hj1⟩ |
      ⟨c, d, hh, a, e, hi1, hi2, hctx⟩ | ⟨⟨e, hi1⟩, hj1⟩ | ⟨c, d, hh, e, hi1, hi2, hctx⟩ |
      ⟨c, hh, d, sz, aidx, hlt, halloc, hj1, hover⟩ | ⟨c, q, m, hi1, hi2, hqid⟩ |
      ⟨hi1, e, hi2⟩ | ⟨c, c', l, hi1, hi2⟩
    · refine Or.inl ⟨c, c', l, rank, (hnr (fun c0 m hc => by cases hc)).mpr hi1,
        (hnr (fun c0 m hc => by cases hc)).mpr hj1, ?_⟩
      intro k hk1 hk2 c'' r
      obtain ⟨h1, h2⟩ := hmid k hk1 hk2 c'' r
      exact ⟨fun hc => h1 ((hnr (fun c0 m hc => by cases hc)).mpr hc),
        fun hc => h2 ((hnr (fun c0 m hc => by cases hc)).mpr hc)⟩
    · exact Or.inr (Or.inl ⟨c, c', pp, (hnr (fun c0 m hc => by cases hc)).mpr hi1,
        (hnr (fun c0 m hc => by cases hc)).mpr hj1⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, φ j e, (hnr (fun c0 m hc => by cases hc)).mpr hi1,
        ?_, ?_⟩))
      · show (x.event j).map (φ j) = some (φ j e)
        rw [hi2]
        rfl
      · rwa [recvOnly_ctx hφ]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨φ i e, ?_⟩,
        (hnr (fun c0 m hc => by cases hc)).mpr hj1⟩)))
      show (x.event i).map (φ i) = some (φ i e)
      rw [hi1]
      rfl
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, φ j e,
        (hnr (fun c0 m hc => by cases hc)).mpr hi1, ?_, ?_⟩))))
      · show (x.event j).map (φ j) = some (φ j e)
        rw [hi2]
        rfl
      · rwa [recvOnly_ctx hφ]
    · obtain ⟨c', o', l', k', p', d', ly', halloc2, hno⟩ := halloc
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hh, d, sz, aidx, hlt, ⟨c', o', l',
        k', p', d', ly', (hnr (fun c0 m hc => by cases hc)).mpr halloc2, ?_⟩,
        (hnr (fun c0 m hc => by cases hc)).mpr hj1, hover⟩)))))
      intro a' c'' sz'' o'' l'' k'' p'' d'' ly'' ha1 ha2 hc
      exact hno a' c'' sz'' o'' l'' k'' p'' d'' ly'' ha1 ha2
        (((hnr (fun c0 m hc => by cases hc)).mpr hc))
    · obtain ⟨m', hj', hqid', -⟩ := recvMap_event_of_recv hφ hi2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m',
        (hnr (fun c0 m hc => by cases hc)).mpr hi1, hj', by rw [hqid']; exact hqid⟩))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(hnr (fun c0 m hc => by cases hc)).mpr hi1, φ j e, ?_⟩)))))))
      show (x.event j).map (φ j) = some (φ j e)
      rw [hi2]
      rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c, c', l, (hnr (fun c0 m hc => by cases hc)).mpr hi1,
        (hnr (fun c0 m hc => by cases hc)).mpr hi2⟩)))))))

/-- Well-formedness is preserved by a partner map: every field reads only event
    shapes, contexts, hardware flags, answer questions and happens-before. -/
theorem wellFormed_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {x : Execution}
    (hwf : x.WellFormed) : (recvMap φ x).WellFormed := by
  have hnr : ∀ {k : Nat} {e : Ev}, (∀ c m, e ≠ .recv c m) →
      ((recvMap φ x).event k = some e ↔ x.event k = some e) :=
    fun hk => recvMap_event_eq_of_not_recv hφ hk
  refine ⟨?_, ?_, hwf.poIrrefl, hwf.poTrans, ?_, ?_, ?_, ?_, ?_, hwf.hbForward⟩
  · intro i
    simp only [recvMap]
    cases hxi : x.event i with
    | none => simp only [hxi, Option.map_none, Option.isSome_none,↓reduceIte]
    | some e => simp only [hxi, Option.map_some, Option.isSome_some,↓reduceIte]
  · intro i j e1 e2 hpo hi1 hi2
    obtain ⟨e10, hi10, rfl⟩ := recvMap_event_preimage hi1
    obtain ⟨e20, hi20, rfl⟩ := recvMap_event_preimage hi2
    have hctx := hwf.poSameCtx i j e10 e20 hpo hi10 hi20
    rw [recvOnly_ctx hφ i e10, recvOnly_ctx hφ j e20]
    exact hctx
  · intro i j hij hi1 hi2 hctx hof1 hof2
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
    exact hwf.poTotal i j hij hi10 hi20 hctx0 hof10 hof20
  · intro i j hpo hi1 hi2
    obtain ⟨e10, hi10, he1⟩ := recvMap_event_preimage hi1
    obtain ⟨e20, hi20, he2⟩ := recvMap_event_preimage hi2
    have h1 := (hwf.poProgram i j e10 e20 hpo hi10 hi20).1
    have h2 := (hwf.poProgram i j e10 e20 hpo hi10 hi20).2
    refine ⟨?_, ?_⟩
    · rw [← he1, recvOnly_ofHw hφ i e10]
      exact h1
    · rw [← he2, recvOnly_ofHw hφ j e20]
      exact h2
  · intro i j hho
    rcases hwf.handoffShape i j hho with ⟨c, c', l, rank, hi1, hj1⟩ | ⟨c, c', pp, hi1, hj1⟩ |
      ⟨c, d, hh, a, e, hi1, hi2, hctx⟩ | ⟨⟨e, hi1⟩, hj1⟩ | ⟨c, d, hh, e, hi1, hi2, hctx⟩ |
      ⟨⟨c, hh, d, hi1⟩, c2, b, s, g, o, l, k, p, du, ly, hj1⟩ | ⟨c, q, m, hi1, hi2, hqid⟩ |
      ⟨hi1, e, hi2⟩ | ⟨c, c', l, hi1, hi2⟩
    · exact Or.inl ⟨c, c', l, rank, (hnr (fun c0 m hc => by cases hc)).mpr hi1,
        (hnr (fun c0 m hc => by cases hc)).mpr hj1⟩
    · exact Or.inr (Or.inl ⟨c, c', pp, (hnr (fun c0 m hc => by cases hc)).mpr hi1,
        (hnr (fun c0 m hc => by cases hc)).mpr hj1⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, φ j e,
        (hnr (fun c0 m hc => by cases hc)).mpr hi1, ?_, ?_⟩))
      · show (x.event j).map (φ j) = some (φ j e)
        rw [hi2]
        rfl
      · rwa [recvOnly_ctx hφ]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨φ i e, ?_⟩,
        (hnr (fun c0 m hc => by cases hc)).mpr hj1⟩)))
      show (x.event i).map (φ i) = some (φ i e)
      rw [hi1]
      rfl
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, φ j e,
        (hnr (fun c0 m hc => by cases hc)).mpr hi1, ?_, ?_⟩))))
      · show (x.event j).map (φ j) = some (φ j e)
        rw [hi2]
        rfl
      · rwa [recvOnly_ctx hφ]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨⟨c, hh, d, (hnr (fun c0 m hc => by cases hc)).mpr hi1⟩, c2, b, s, g, o, l, k, p, du, ly,
        (hnr (fun c0 m hc => by cases hc)).mpr hj1⟩)))))
    · obtain ⟨m', hj', hqid', -⟩ := recvMap_event_of_recv hφ hi2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m',
        (hnr (fun c0 m hc => by cases hc)).mpr hi1, hj', by rw [hqid']; exact hqid⟩))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(hnr (fun c0 m hc => by cases hc)).mpr hi1, φ j e, ?_⟩)))))))
      show (x.event j).map (φ j) = some (φ j e)
      rw [hi2]
      rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c, c', l, (hnr (fun c0 m hc => by cases hc)).mpr hi1,
        (hnr (fun c0 m hc => by cases hc)).mpr hi2⟩)))))))
  · intro k i hk hi
    have hk0 := (hnr (fun c m hc => by cases hc)).mp hk
    exact (hb_recvMap hφ x).mpr (hwf.crashIn k i hk0 hi)
  · intro k j hk hj hlt
    have hk0 := (hnr (fun c m hc => by cases hc)).mp hk
    obtain ⟨e, he⟩ := hj
    exact (hb_recvMap hφ x).mpr (hwf.crashOut k j hk0 ⟨φ j e, by
      show (x.event j).map (φ j) = some (φ j e)
      rw [he]
      rfl⟩ hlt)

end Gabbro.Core.Goal.M1.FamB
