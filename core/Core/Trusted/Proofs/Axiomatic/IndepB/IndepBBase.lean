module

public import Core.Staged.Axiomatic
public import Core.Trusted.Proofs.Axiomatic.Required
import Init.Omega
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Order.BigOperators.Group.List

/-
  Shared tools for the independence witnesses of the guarantees 12 to 22 of machine B
  (`NonVacuous.GuaranteeList`): every witness run is read off a concrete event list with
  `Execution.ofList`, so program order is the index order within one context and every
  happens-before edge goes forward once synchronisation does. The three helpers here are
  generic in the list: happens-before implies index order, well-formedness from that fact,
  and the budget bound from per-event durations.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {dur0 : Option (Nat × Nat)}

/-- The event projection of an event-list run is the list lookup. -/
theorem ofList_event (evs : List Ev) (dom0 : Ctx → Nat) (i : Nat) :
    (Execution.ofList evs dom0 dur0).event i = evs[i]? := rfl

/-- The size of an event-list run is the list length. -/
theorem ofList_size (evs : List Ev) (dom0 : Ctx → Nat) :
    (Execution.ofList evs dom0 dur0).size = evs.length := rfl

/-- Program order of an event-list run is the index order within one context. -/
theorem ofList_po (evs : List Ev) (dom0 : Ctx → Nat) (i j : Nat) :
    (Execution.ofList evs dom0 dur0).po i j =
      (i < j ∧ ∃ a b, evs[i]? = some a ∧ evs[j]? = some b ∧ a.ctx = b.ctx ∧ a.ofHw = false ∧ b.ofHw = false) :=
  rfl

/-- Every happens-before edge of an event-list run without synchronisation goes forward
    in the index order. -/
theorem ofList_hb_lt {evs : List Ev} {dom0 : Ctx → Nat}
    (hsw : ∀ i j, ¬ Sw (Execution.ofList evs dom0 dur0) i j)
    (a b : Nat) (h : Hb (Execution.ofList evs dom0 dur0) a b) : a < b := by
  induction h with
  | po h =>
    rw [ofList_po] at h
    exact h.1
  | sw h => exact (hsw _ _ h).elim
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- An event-list run without synchronisation is well formed. -/
theorem ofList_wellFormed (evs : List Ev) (dom0 : Ctx → Nat)
    (hsw : ∀ i j, ¬ Sw (Execution.ofList evs dom0 dur0) i j) :
    (Execution.ofList evs dom0 dur0).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [ofList_event, ofList_size]
    constructor
    · intro h
      by_contra hc
      have hc' : evs.length ≤ i := not_lt.mp hc
      rw [List.getElem?_eq_none_iff.mpr hc'] at h
      cases h
    · intro h
      have hne : evs[i]? ≠ none := by
        intro he
        rw [List.getElem?_eq_none_iff] at he
        exact absurd he (not_le.mpr h)
      cases h' : evs[i]? with
      | none => exact absurd h' hne
      | some _ => rfl
  · intro i j e1 e2 h he1 he2
    simp only [ofList_po, ofList_event] at h he1 he2
    obtain ⟨_, a, b, ha, hb2, hctx, _, _⟩ := h
    rw [he1] at ha
    rw [he2] at hb2
    have ha' : e1 = a := Option.some_inj.mp ha
    have hb' : e2 = b := Option.some_inj.mp hb2
    rw [ha', hb']
    exact hctx
  · intro i h
    rw [ofList_po] at h
    exact absurd h.1 (Nat.lt_irrefl i)
  · intro i j k h1 h2
    simp only [ofList_po] at h1 h2 ⊢
    obtain ⟨lt1, a, b, ha, hb, hctx, hfa, _⟩ := h1
    obtain ⟨lt2, c, d, hc, hd, hctx2, _, hfd⟩ := h2
    rw [hc] at hb
    have hbc : c = b := Option.some_inj.mp hb
    subst hbc
    exact ⟨Nat.lt_trans lt1 lt2, a, d, ha, hd, hctx.trans hctx2, hfa, hfd⟩
  · intro i j e1 e2 hne he1 he2 hctx hf1 hf2
    simp only [ofList_po, ofList_event] at he1 he2 ⊢
    by_cases h : i < j
    · exact Or.inl ⟨h, e1, e2, he1, he2, hctx, hf1, hf2⟩
    · have h' : j < i := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
      exact Or.inr ⟨h', e2, e1, he2, he1, hctx.symm, hf2, hf1⟩
  · intro i j e1 e2 h he1 he2
    simp only [ofList_po, ofList_event] at h he1 he2
    obtain ⟨_, a, b, ha, hb, _, hfa, hfb⟩ := h
    rw [he1] at ha
    rw [he2] at hb
    cases ha
    cases hb
    exact ⟨hfa, hfb⟩
  · intro i j h
    simp only [ofList_event] at h ⊢
    rcases h with ⟨_, ⟨c, c', l, rank, hi, hj, _⟩ | ⟨c, d, h, a, e, hi, hj, he⟩ | ⟨⟨e, hi⟩, hj⟩ | ⟨c, d, h, e, hi, hj, he⟩ |
      ⟨c, h, d, sz, a, shf, c2, b, s, g, o, l, k, p, du, ly, hi, _, ⟨_, _, _, _, _, _, _, _, _, _⟩, sha, hj, _, _⟩ | ⟨c, q, m, hi, hj, hq⟩ | ⟨hi, e, hj⟩ | ⟨c, c', lw, hi, hj⟩⟩
    · exact Or.inl ⟨c, c', l, rank, hi, hj⟩
    · exact Or.inr (Or.inl ⟨c, d, h, a, e, hi, hj, he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨e, hi⟩, hj⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, h, e, hi, hj, he⟩)))
    · rcases hj with hev | ⟨cv, hev⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨c, h, d, shf, hi⟩, c2, b, s, g, o, l, k, p, du, ly, sha, Or.inl hev⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨c, h, d, shf, hi⟩, c2, b, s, g, o, l, k, p, du, ly, sha, Or.inr ⟨c2, b, s, g, o, l, k, p, du, ly, sha, cv, hev⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m, hi, hj, hq⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, e, hj⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, c', lw, hi, hj⟩))))))
  · intro k i hk hik
    have hk' : evs[k]? = some .crash ∨ evs[k]? = some .crashWarm := hk
    have hkl : k < evs.length := by rcases hk' with h1 | h1 <;> exact (List.getElem_of_getElem? h1).1
    cases he : evs[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at he
      omega
    | some e =>
      exact Hb.sw (Or.inr (Or.inl ⟨hik, Or.inr (Or.inr (Or.inl ⟨⟨e, he⟩, hk'⟩))⟩))
  · intro k j hk hj hkj
    obtain ⟨e, he⟩ := hj
    have hk' : evs[k]? = some .crash ∨ evs[k]? = some .crashWarm := hk
    have he' : evs[j]? = some e := he
    exact Hb.sw (Or.inr (Or.inl ⟨hkj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk', e, he'⟩))))))⟩))
  · exact ofList_hb_lt hsw
  · intro i j h
    obtain ⟨_, _, _, h1, h2, _⟩ := h
    exact ⟨(List.getElem?_eq_some_iff.mp h1).1, (List.getElem?_eq_some_iff.mp h2).1⟩

/-- An event-list run meets every budget once the list length times the per-event duration
    bound fits: every indexed event lies below the length, and every charged duration is
    bounded by `D`. -/
theorem ofList_budgetsMet (evs : List Ev) (D B : Nat)
    (hdur : ∀ e ∈ evs, e.duration ≤ D) (hle : evs.length * D ≤ B) :
    BudgetsMet (Execution.ofList evs (fun _ => 0)) (fun _ => some B) := by
  intro d b hb is hnodup _ hall
  have hbB : B = b := Option.some_inj.mp hb
  rw [←hbB]
  have hlen : is.length ≤ evs.length := by
    have hsub : is.toFinset ⊆ Finset.range evs.length := by
      intro i hi
      have hmem : i ∈ is := List.mem_toFinset.mp hi
      obtain ⟨e, he, _⟩ := hall i hmem
      have he' : evs[i]? = some e := he
      have hlt : i < evs.length := (List.getElem?_eq_some_iff.mp he').1
      exact Finset.mem_range.mpr hlt
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup hnodup] at hcard
    exact hcard
  have hmem : ∀ x ∈ is.filterMap (fun i => ((Execution.ofList evs (fun _ => 0)).event i).map Ev.archDuration),
      x ≤ D := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := List.mem_filterMap.mp hx
    obtain ⟨e, he, _⟩ := hall i hi
    have he' : evs[i]? = some e := he
    have hle : e.duration ≤ D := hdur e (List.mem_of_getElem? he')
    have hdur : e.archDuration ≤ D := by cases e <;> first | exact hle | exact Nat.zero_le _
    rw [he] at hxi
    simp only [Option.map_some, Option.some.injEq] at hxi
    rw [hxi] at hdur
    exact hdur
  have h4 := List.sum_le_length_nsmul _ _ hmem
  simp only [nsmul_eq_mul] at h4
  have h5 : (is.filterMap (fun i => ((Execution.ofList evs (fun _ => 0)).event i).map Ev.archDuration)).length ≤
      is.length :=
    List.length_filterMap_le _ _
  exact Nat.le_trans h4
    (Nat.le_trans (Nat.mul_le_mul h5 le_rfl) (Nat.le_trans (Nat.mul_le_mul hlen le_rfl) hle))

/-- Satisfiable: a transient run of summed duration 100 and one tick of 3 meet budget 10 in B. -/
theorem budgetsMetB_spec_erfuellbar :
    BudgetsMet (Execution.ofList [.spec 0 0 1 0 0 [] 100, .tick 0 3 false] (fun _ => 0)) (fun _ => some 10) := by
  intro d b hb is hnodup _ hall
  have hb10 : b = 10 := (Option.some_inj.mp hb).symm
  subst hb10
  have hlen : is.length ≤ 2 := by
    have hsub : is.toFinset ⊆ Finset.range 2 := by
      intro i hi
      have hmem : i ∈ is := List.mem_toFinset.mp hi
      obtain ⟨e, he, _⟩ := hall i hmem
      have he' : ([.spec 0 0 1 0 0 [] 100, .tick 0 3 false] : List Ev)[i]? = some e := he
      exact Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp he').1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup hnodup] at hcard
    exact hcard
  have hmem : ∀ x ∈ is.filterMap (fun i => ((Execution.ofList [.spec 0 0 1 0 0 [] 100, .tick 0 3 false]
      (fun _ => 0)).event i).map Ev.archDuration), x ≤ 3 := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := List.mem_filterMap.mp hx
    obtain ⟨e, he, _⟩ := hall i hi
    have he' : ([.spec 0 0 1 0 0 [] 100, .tick 0 3 false] : List Ev)[i]? = some e := he
    have hev : e ∈ ([.spec 0 0 1 0 0 [] 100, .tick 0 3 false] : List Ev) := List.mem_of_getElem? he'
    rw [he] at hxi
    simp only [Option.map_some, Option.some.injEq] at hxi
    rw [← hxi]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have h4 := List.sum_le_length_nsmul _ _ hmem
  simp only [nsmul_eq_mul] at h4
  have h5 : (is.filterMap (fun i => ((Execution.ofList [.spec 0 0 1 0 0 [] 100, .tick 0 3 false]
      (fun _ => 0)).event i).map Ev.archDuration)).length ≤ is.length :=
    List.length_filterMap_le _ _
  exact Nat.le_trans h4 (Nat.le_trans (Nat.mul_le_mul h5 le_rfl)
    (Nat.le_trans (Nat.mul_le_mul hlen le_rfl) (by omega)))

/-- Every happens-before edge of an event-list run goes forward in the index: program order and the canonical
    hand-over do by definition, and every synchronisation clause carries its index bound. -/
theorem ofList_hb_forward_all (evs : List Ev) (dom0 : Ctx → Nat) :
    ∀ i j, Hb (Execution.ofList evs dom0 dur0) i j → i < j := by
  intro i j h
  induction h with
  | po h => exact h.1
  | sw h =>
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hij⟩ | h | ⟨_, _, _, _, hij, _, _, _, _⟩ |
      ⟨_, _, _, _, _, hij⟩ | ⟨hij, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hij, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ | ⟨_, _, _, hpdr, _⟩ | ⟨_, _, _, _, _, hpend⟩ |
      ⟨_, _, _, _, _, _, _, _, hij, _⟩
    · exact hij
    · exact h.1
    · exact hij
    · exact hij
    · exact hij
    · exact hij
    · exact hij
    · exact hij
    · exact hij
    · exact hpdr.2.2.2.1
    · exact hpend.2.2.2.1
    · exact hij
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- The persist alternative of `MayPersist` is satisfiable with the update before the persist: a write, a
    persist of its cell and a crash, in that order in one context. -/
theorem mayPersist_erfuellbar : ∃ (x : Execution) (u l k p : Nat), x.MayPersist u l k ∧
    x.WritesAt u l ∧ x.Persists p l ∧ u < p ∧ x.event k = some .crash := by
  refine ⟨Execution.ofList [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0,
      .access ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 0, none, 1, 0, 0⟩ none 0,
      .persist 0 ⟨0, 0, true⟩, .crash] (fun _ => 0), 1, 0, 3, 2, ?_, ?_, ?_, by omega, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2,
      Or.inl ⟨0, ⟨0, 0, true⟩, rfl, 0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, le_rfl, by omega⟩,
      fun hb => absurd (ofList_hb_forward_all _ _ _ _ hb) (by omega),
      Hb.sw (Or.inr (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inl ⟨⟨_, rfl⟩, Or.inl rfl⟩))⟩)),
      fun k _ h1 h2 => by
        have ha := ofList_hb_forward_all _ _ _ _ h1
        have hb := ofList_hb_forward_all _ _ _ _ h2
        omega, by omega⟩))))
  · exact Or.inl ⟨⟨0, 0, true⟩, ⟨0, .write, 0, .na, 0, none, 1, 0, 0⟩, none, 0, rfl, rfl, rfl⟩
  · exact Or.inl ⟨0, ⟨0, 0, true⟩, rfl, 0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, le_rfl, by omega⟩

end Gabbro.Core.Axiomatic
