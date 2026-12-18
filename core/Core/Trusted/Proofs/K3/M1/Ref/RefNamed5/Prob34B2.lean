module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed5.Prob34B

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The events of the prefix executions over B (continued): context `0` has
  exactly its prefix events, the timing cell stays in state `0`, canonical
  hand-offs agree below a length, and each prefix extends its predecessor.
-/

/-- The events of a positive context in a prefix execution: none. -/
theorem eventsOf34_ne {v n c : Ctx} (hc : c ≠ 0) : (x34 v n).EventsOf c [] := by
  refine ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩
  intro i e hi hdisj
  obtain ⟨-, rfl⟩ := x34_event_cases hi
  rcases hdisj with ⟨hctx, -⟩ | hcr
  · rw [(ev34val_ctx v i).1] at hctx
    exact absurd hctx.symm hc
  · rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at hcr <;>
      simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
        reduceCtorEq] at hcr

/-- The events of context `0` in a prefix execution are its prefix events. -/
theorem eventsOf34_zero (v n : Nat) : (x34 v n).EventsOf 0 (pairs34 v n) := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → (x34 v n).event a = some ea →
      (x34 v n).event b = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb (x34 v n) a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    refine Hb.po ?_
    show (Execution.ofList (evs34 v n) (fun _ => 0) none).po a b
    rw [ofList_po]
    exact ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi _
    obtain ⟨hin, rfl⟩ := x34_event_cases hi
    have hmem : (pairs34 v n)[i]? = some (i, ev34val v i) := by
      simp only [pairs34, List.getElem?_map, List.getElem?_range, hin, ↓reduceIte,
        Option.map_some]
    exact List.mem_of_getElem? hmem
  · intro p hp
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
    have hin : i < n := by
      simpa only [pairs34, List.length_map, List.length_range] using hi
    have hgi : (pairs34 v n)[i]'hi = (i, ev34val v i) := by
      have h1 : (pairs34 v n)[i]? = some (i, ev34val v i) := by
        simp only [pairs34, List.getElem?_map, List.getElem?_range, hin, ↓reduceIte,
          Option.map_some]
      rw [List.getElem?_eq_getElem hi] at h1
      exact Option.some_inj.mp h1
    rw [hgi] at hpi
    subst hpi
    exact ⟨x34_event_lt hin, Or.inl ⟨(ev34val_ctx v i).1, (ev34val_ctx v i).2⟩⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hin : i < n := by simpa only [pairs34, List.length_map, List.length_range] using hi
    have hjn : j < n := by simpa only [pairs34, List.length_map, List.length_range] using hj
    have hgi : (pairs34 v n)[i]'hi = (i, ev34val v i) := by
      have h1 : (pairs34 v n)[i]? = some (i, ev34val v i) := by
        simp only [pairs34, List.getElem?_map, List.getElem?_range, hin, ↓reduceIte,
          Option.map_some]
      rw [List.getElem?_eq_getElem hi] at h1
      exact Option.some_inj.mp h1
    have hgj : (pairs34 v n)[j]'hj = (j, ev34val v j) := by
      have h1 : (pairs34 v n)[j]? = some (j, ev34val v j) := by
        simp only [pairs34, List.getElem?_map, List.getElem?_range, hjn, ↓reduceIte,
          Option.map_some]
      rw [List.getElem?_eq_getElem hj] at h1
      exact Option.some_inj.mp h1
    rw [hgi, hgj]
    refine hpo hij (x34_event_lt hin) (x34_event_lt hjn) ?_ ?_ ?_
    · rw [(ev34val_ctx v i).1, (ev34val_ctx v j).1]
    · exact (ev34val_ctx v i).2
    · exact (ev34val_ctx v j).2

/-- The timing cell `0` is in state `0` before every event of a prefix
    execution. -/
theorem x34_uarch0 (v n : Nat) : ∀ i, i ≤ n → (x34 v n).uarchAt i 0 = 0 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hfold : ((List.range i).foldl
        (fun w j => (((x34 v n).event j).bind Ev.setsCell).elim w
          (fun p => if p.1 = 0 then p.2 else w)) 0) = 0 := ih (by omega)
    show (x34 v n).uarchAt (i + 1) 0 = 0
    simp only [Execution.uarchAt, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, hfold]
    rw [x34_event_lt (show i < n by omega)]
    rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] <;>
      simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34, Ev.setsCell] <;>
      rfl

/-- Canonical hand-offs agree on indices below `n` for event functions that
    agree below `n`. -/
theorem canonicalHandoff_congr {a b : Nat → Option Ev} {n : Nat}
    (h : ∀ i, i < n → a i = b i) {i j : Nat} (hi : i < n) (hj : j < n) :
    canonicalHandoff a i j ↔ canonicalHandoff b i j := by
  have aux : ∀ {a b : Nat → Option Ev}, (∀ i, i < n → a i = b i) →
      canonicalHandoff a i j → canonicalHandoff b i j := by
    intro a b key hh
    obtain ⟨hlt, hdisj⟩ := hh
    refine ⟨hlt, ?_⟩
    rcases hdisj with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · obtain ⟨c, c', l, rank, e1, e2, hk⟩ := h1
      refine Or.inl ⟨c, c', l, rank, ?_, ?_, ?_⟩
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
      · intro k hk1 hk2
        rw [← key k (by omega)]
        exact hk k hk1 hk2
    · obtain ⟨c, c', p, e1, e2⟩ := h1
      refine Or.inr (Or.inl ⟨c, c', p, ?_, ?_⟩)
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
    · obtain ⟨c, d, hh2, aa, shp, e, e1, e2, he⟩ := h1
      refine Or.inr (Or.inr (Or.inl ⟨c, d, hh2, aa, shp, e, ?_, ?_, he⟩))
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
    · obtain ⟨⟨e, e1⟩, e2⟩ := h1
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, ?_⟩, ?_⟩)))
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
    · obtain ⟨c, d, hh2, shp, e, e1, e2, he⟩ := h1
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh2, shp, e, ?_, ?_, he⟩))))
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
    · obtain ⟨c, hh2, d, sz, aa, shf, c2, bb, s, g, o, l, kk, p, du, ly, e1, halt, hex, shp2, e2, hb1,
        hb2⟩ := h1
      obtain ⟨c', o', l', kk', p', d', shp', ly', ea, haa⟩ := hex
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c, hh2, d, sz, aa, shf, c2, bb, s, g, o, l, kk, p, du, ly, ?_, halt,
          ⟨c', o', l', kk', p', d', shp', ly', ?_, ?_⟩, shp2, ?_, hb1, hb2⟩)))))
      · rw [← key i hi]; exact e1
      · rw [← key aa (by omega)]; exact ea
      · intro a' c'' sz'' o'' l'' kk'' p'' d'' shp'' ly'' ha1 ha2
        rw [← key a' (by omega)]
        exact haa a' c'' sz'' o'' l'' kk'' p'' d'' shp'' ly'' ha1 ha2
      · rw [← key j hj]; exact e2
    · obtain ⟨c, q, m, e1, e2, hq⟩ := h1
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m, ?_, ?_, hq⟩))))))
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
    · obtain ⟨e1, e, e2⟩ := h1
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, e, ?_⟩)))))))
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
    · obtain ⟨c, c', l, e1, e2⟩ := h1
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c, c', l, ?_, ?_⟩)))))))
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
  exact ⟨aux h, aux (fun k hk => (h k hk).symm)⟩

/-- A prefix execution extends its predecessor. -/
theorem x34_extends_succ (v m : Nat) : (x34 v m).Extends (x34 v (m + 1)) := by
  have hev : ∀ i, i < m → (x34 v (m + 1)).event i = (x34 v m).event i := by
    intro i hi
    rw [x34_event_lt (Nat.lt_succ_of_lt hi), x34_event_lt hi]
  have hev' : ∀ i, i < (x34 v m).size → (x34 v (m + 1)).event i = (x34 v m).event i := by
    intro i hi
    rw [x34_size] at hi
    exact hev i hi
  refine ⟨by rw [x34_size, x34_size]; exact Nat.le_add_right m 1, rfl, hev', ?_⟩
  intro i j hi hj
  rw [x34_size] at hi hj
  have hpo : (x34 v (m + 1)).po i j ↔ (x34 v m).po i j := by
    show (Execution.ofList (evs34 v (m + 1)) (fun _ => 0) none).po i j ↔
      (Execution.ofList (evs34 v m) (fun _ => 0) none).po i j
    rw [ofList_po, ofList_po]
    constructor <;> rintro ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
    · have hai : i < m := hi
      have hbj : j < m := hj
      refine ⟨hlt, ea, eb, ?_, ?_, hctx, hfa, hfb⟩
      · have h1 := x34_event_lt (v := v) (Nat.lt_succ_of_lt hai)
        have h2 : (x34 v (m + 1)).event i = some ea := ha
        rw [h1] at h2
        have h3 : ea = ev34val v i := (Option.some_inj.mp h2).symm
        rw [h3]
        exact x34_event_lt hai
      · have h1 := x34_event_lt (v := v) (Nat.lt_succ_of_lt hbj)
        have h2 : (x34 v (m + 1)).event j = some eb := hb
        rw [h1] at h2
        have h3 : eb = ev34val v j := (Option.some_inj.mp h2).symm
        rw [h3]
        exact x34_event_lt hbj
    · refine ⟨hlt, ea, eb, ?_, ?_, hctx, hfa, hfb⟩
      · have h1 := x34_event_lt (v := v) hi
        have h2 : (x34 v m).event i = some ea := ha
        rw [h1] at h2
        have h3 : ea = ev34val v i := (Option.some_inj.mp h2).symm
        rw [h3]
        exact x34_event_lt (Nat.lt_succ_of_lt hi)
      · have h1 := x34_event_lt (v := v) hj
        have h2 : (x34 v m).event j = some eb := hb
        rw [h1] at h2
        have h3 : eb = ev34val v j := (Option.some_inj.mp h2).symm
        rw [h3]
        exact x34_event_lt (Nat.lt_succ_of_lt hj)
  refine ⟨hpo, ?_⟩
  have hh : ∀ k, k < m → (x34 v (m + 1)).event k = (x34 v m).event k := hev
  exact canonicalHandoff_congr hh hi hj

end Gabbro.Core.Goal.M1.RefNamed
