module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.FormsEndsB
public import Core.Trusted.Proofs.K3.BP.DetB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Prefix infrastructure for appending events to an execution of `p_ends` over B
  (assignment K3-W8, continuation r4): agreement of events, program order,
  hand-overs and happens-before on a prefix, the domain of context `0` in list
  executions and in executions of `p_ends`, and timing-cell states inside an
  appended tail, all for an arbitrary starting-domain function and durable region.
-/

/-- Appending events to the event list of an execution keeps its events on the prefix. -/
theorem ofList_append_event_ends {y : Execution} (hWF : y.WellFormed)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} (tail : List Ev)
    {i : Nat} (hi : i < y.size) :
    (Execution.ofList (evList y ++ tail) dom0 dur).event i = y.event i := by
  obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
  rw [he, ofList_event, List.getElem?_append_left (by
    rw [length_evList hWF]; exact hi)]
  exact hi'

/-- The size of an execution built by appending to the event list. -/
theorem ofList_append_size_ends {y : Execution} (hWF : y.WellFormed)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} (tail : List Ev) :
    (Execution.ofList (evList y ++ tail) dom0 dur).size =
      y.size + tail.length := by
  rw [ofList_size, List.length_append, length_evList hWF]

/-- Program order agrees on a prefix between an execution and its event-list append. -/
theorem po_append_iff_ends {y : Execution} (hWF : y.WellFormed)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} (tail : List Ev)
    {i j : Nat} (hi : i < y.size) (hj : j < y.size) :
    (Execution.ofList (evList y ++ tail) dom0 dur).po i j ↔ y.po i j := by
  constructor
  · intro hpo
    rw [ofList_po] at hpo
    obtain ⟨hlt, a, b, ha, hb, hctx, hfa, hfb⟩ := hpo
    have hae : (evList y)[i]? = some a := by
      rw [← List.getElem?_append_left (l₂ := tail) (by
        rw [length_evList hWF]; exact hi)]
      exact ha
    have hbe : (evList y)[j]? = some b := by
      rw [← List.getElem?_append_left (l₂ := tail) (by
        rw [length_evList hWF]; exact hj)]
      exact hb
    obtain ⟨ae, hae', hae''⟩ := getElem_evList hWF hi
    obtain ⟨be, hbe', hbe''⟩ := getElem_evList hWF hj
    have haeq : ae = a := Option.some.inj (hae''.symm.trans hae)
    have hbeq : be = b := Option.some.inj (hbe''.symm.trans hbe)
    rw [haeq] at hae'
    rw [hbeq] at hbe'
    have hne : i ≠ j := by omega
    rcases hWF.poTotal i j a b hne hae' hbe' hctx hfa hfb with h | h
    · exact h
    · have := hWF.hbForward j i (Hb.po h)
      omega
  · intro hpo
    have hlt : i < j := hWF.hbForward i j (Hb.po hpo)
    obtain ⟨a, ha⟩ : ∃ a, y.event i = some a := by
      have h := hWF.domain i
      cases he : y.event i with
      | none =>
        simp only [he, Option.isSome_none, Bool.false_eq_true, false_iff] at h
        exact absurd hi h
      | some a => exact ⟨a, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, y.event j = some b := by
      have h := hWF.domain j
      cases he : y.event j with
      | none =>
        simp only [he, Option.isSome_none, Bool.false_eq_true, false_iff] at h
        exact absurd hj h
      | some b => exact ⟨b, rfl⟩
    obtain ⟨hfa, hfb⟩ := hWF.poProgram i j a b hpo ha hb
    have hctx : a.ctx = b.ctx := hWF.poSameCtx i j a b hpo ha hb
    rw [ofList_po]
    refine ⟨hlt, a, b, ?_, ?_, hctx, hfa, hfb⟩
    · have hevi : (Execution.ofList (evList y ++ tail) dom0 dur).event i =
          y.event i := ofList_append_event_ends hWF tail hi
      rw [ofList_event] at hevi
      rw [hevi]
      exact ha
    · have hevj : (Execution.ofList (evList y ++ tail) dom0 dur).event j =
          y.event j := ofList_append_event_ends hWF tail hj
      rw [ofList_event] at hevj
      rw [hevj]
      exact hb

/-- The canonical hand-overs at two prefix indices depend only on the prefix events. -/
theorem canonical_append_iff_ends {y : Execution} (hWF : y.WellFormed)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} (tail : List Ev)
    {i j : Nat} (hi : i < y.size) (hj : j < y.size) :
    canonicalHandoff (Execution.ofList (evList y ++ tail) dom0 dur).event i j ↔
      canonicalHandoff y.event i j := by
  have hev : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) dom0 dur).event k = y.event k :=
    fun k hk => ofList_append_event_ends hWF tail hk
  unfold canonicalHandoff
  constructor
  · rintro ⟨hlt, h⟩
    refine ⟨hlt, ?_⟩
    rcases h with ⟨c, c', l, rank, h1, h2, h3⟩ | ⟨c, c', p, h1, h2⟩ |
      ⟨c, d, hh, a, shp, e, h1, h2, h3⟩ | ⟨⟨e, h1⟩,
      h2⟩ | ⟨c, d, hh, shp, e, h1, h2, h3⟩ |
      ⟨c, hh, d, sz, a, shf, c2, b, s, g, o, l, k, p, du, ly, h1, hai, hex, shp2, h2, h5,
      h6⟩ | ⟨c, q, m, h1, h2, h3⟩ | ⟨h1, e, h2⟩ | ⟨c, c', l, h1, h2⟩
    · refine Or.inl ⟨c, c', l, rank, ?_, ?_, ?_⟩
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
      · intro k hik hkj c'' r
        obtain ⟨h3a, h3b⟩ := h3 k hik hkj c'' r
        refine ⟨fun hh => h3a ?_, fun hh => h3b ?_⟩
        · rwa [hev k (by omega)]
        · rwa [hev k (by omega)]
    · refine Or.inr (Or.inl ⟨c, c', p, ?_, ?_⟩)
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
    · refine Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, shp, e, ?_, ?_, ?_⟩))
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
      · exact h3
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, ?_⟩, ?_⟩)))
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, shp, e, ?_, ?_, ?_⟩))))
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
      · exact h3
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hh, d, sz, a, shf, c2, b, s, g, o, l, k, p, du, ly, ?_,
      ?_, ?_, shp2, ?_, ?_, ?_⟩)))))
      · rwa [hev i hi] at h1
      · exact hai
      · obtain ⟨c', o', l', k', p', d', shp', ly', h4a, h4b⟩ := hex
        refine ⟨c', o', l', k', p', d', shp', ly', ?_, ?_⟩
        · rwa [hev a (by omega)] at h4a
        · intro a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' ha1 ha2 ha'
          exact h4b a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' ha1 ha2 (by rwa [hev a' (by omega)])
      · rwa [hev j hj] at h2
      · exact h5
      · exact h6
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m, ?_, ?_, ?_⟩))))))
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
      · exact h3
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, e, ?_⟩)))))))
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨c, c', l, ?_, ?_⟩))))))))
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
  · rintro ⟨hlt, h⟩
    refine ⟨hlt, ?_⟩
    rcases h with ⟨c, c', l, rank, h1, h2, h3⟩ | ⟨c, c', p, h1, h2⟩ |
      ⟨c, d, hh, a, shp, e, h1, h2, h3⟩ | ⟨⟨e, h1⟩,
      h2⟩ | ⟨c, d, hh, shp, e, h1, h2, h3⟩ |
      ⟨c, hh, d, sz, a, shf, c2, b, s, g, o, l, k, p, du, ly, h1, hai, hex, shp2, h2, h5,
      h6⟩ | ⟨c, q, m, h1, h2, h3⟩ | ⟨h1, e, h2⟩ | ⟨c, c', l, h1, h2⟩
    · refine Or.inl ⟨c, c', l, rank, ?_, ?_, ?_⟩
      · rwa [hev i hi]
      · rwa [hev j hj]
      · intro k hik hkj c'' r
        obtain ⟨h3a, h3b⟩ := h3 k hik hkj c'' r
        refine ⟨fun hh => h3a ?_, fun hh => h3b ?_⟩
        · rwa [hev k (by omega)] at hh
        · rwa [hev k (by omega)] at hh
    · refine Or.inr (Or.inl ⟨c, c', p, ?_, ?_⟩)
      · rwa [hev i hi]
      · rwa [hev j hj]
    · refine Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, shp, e, ?_, ?_, ?_⟩))
      · rwa [hev i hi]
      · rwa [hev j hj]
      · exact h3
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, ?_⟩, ?_⟩)))
      · rwa [hev i hi]
      · rwa [hev j hj]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, shp, e, ?_, ?_, ?_⟩))))
      · rwa [hev i hi]
      · rwa [hev j hj]
      · exact h3
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hh, d, sz, a, shf, c2, b, s, g, o, l, k, p, du, ly, ?_,
      ?_, ?_, shp2, ?_, ?_, ?_⟩)))))
      · rwa [hev i hi]
      · exact hai
      · obtain ⟨c', o', l', k', p', d', shp', ly', h4a, h4b⟩ := hex
        refine ⟨c', o', l', k', p', d', shp', ly', ?_, ?_⟩
        · rwa [hev a (by omega)]
        · intro a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' ha1 ha2 ha'
          exact h4b a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' ha1 ha2 (by rwa [hev a' (by omega)] at ha')
      · rwa [hev j hj]
      · exact h5
      · exact h6
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m, ?_, ?_, ?_⟩))))))
      · rwa [hev i hi]
      · rwa [hev j hj]
      · exact h3
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, e, ?_⟩)))))))
      · rwa [hev i hi]
      · rwa [hev j hj]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨c, c', l, ?_, ?_⟩))))))))
      · rwa [hev i hi]
      · rwa [hev j hj]

/-- Happens-before on a prefix agrees between an execution of `p_ends` and its
    event-list append: accesses, spawns, joins and forced exits do not stand in the
    prefix, and the hand-overs there are the canonical ones. -/
theorem hb_append_iff_ends {y : Execution} (hWF : y.WellFormed)
    (hcls : ∀ i e, y.event i = some e → endsBEventForm e)
    (hHoffY : y.handoff = canonicalHandoff y.event)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} (tail : List Ev) :
    ∀ {i j : Nat}, i < y.size → j < y.size →
      (Hb y i j ↔ Hb (Execution.ofList (evList y ++ tail) dom0 dur) i j) := by
  have hevZ : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) dom0 dur).event k = y.event k :=
    fun k hk => ofList_append_event_ends hWF tail hk
  have hclsZ : ∀ i e, i < y.size → (Execution.ofList (evList y ++ tail) dom0 dur).event i =
      some e → endsBEventForm e := by
    intro i e hi hiev
    rw [hevZ i hi] at hiev
    exact hcls i e hiev
  intro i j hi hj
  constructor
  · intro hHb
    induction hHb with
    | po hpo =>
      exact Hb.po ((po_append_iff_ends hWF tail hi hj).mpr hpo)
    | sw hsw =>
      rcases hsw with ⟨hh1, e1, a1, d1, hh2, e2, a2, d2, hiEv, -, -, -, -, -, -, -⟩ |
        hh | ⟨c, c', d, e, -, hsp, -, -, -⟩ | ⟨c, c', hEnd, hJoin, -⟩ | ⟨-, hpre⟩ | hrev
      · exact (ends_not_access (hcls _ _ hiEv) rfl).elim
      · rw [hHoffY] at hh
        exact Hb.sw (Or.inr (Or.inl ((canonical_append_iff_ends (dom0 := dom0) (dur := dur) hWF tail hi hj).mpr hh)))
      · exact (ends_not_spawn (hcls _ _ hsp) rfl).elim
      · exact (ends_not_join (hcls _ _ hJoin) rfl).elim
      · rcases hpre with ⟨c, c', hs, e, hpreJ, -⟩ | ⟨c, c', hs, c'', hpreI, -⟩
        · exact (ends_not_preempt (hcls _ _ hpreJ) rfl).elim
        · exact (ends_not_preempt (hcls _ _ hpreI) rfl).elim
      · rcases hrev with ⟨hh, e, a, d, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, e, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, cg, ddg, ag, shpg, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, csh, ddsh, shpsh, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, e, l, hnew, hdrain⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, e, a, d, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · exact (hevZ _ hi).trans hiEv
          · exact (hevZ _ hj).trans hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hevZ k (by omega)).symm.trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj, (hevZ s (by omega)).symm.trans hsp⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, e, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · exact (hevZ _ hi).trans hiEv
          · exact (hevZ _ hj).trans hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hevZ k (by omega)).symm.trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj, (hevZ s (by omega)).symm.trans hsp⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, cg, ddg, ag, shpg, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · exact (hevZ _ hi).trans hiEv
          · exact (hevZ _ hj).trans hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hevZ k (by omega)).symm.trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj, (hevZ s (by omega)).symm.trans hsp⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, csh, ddsh, shpsh, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · exact (hevZ _ hi).trans hiEv
          · exact (hevZ _ hj).trans hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hevZ k (by omega)).symm.trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj, (hevZ s (by omega)).symm.trans hsp⟩
        · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hh, e, l, ⟨?_, hnew.2.1, hnew.2.2.1, hnew.2.2.2.1, ?_, ?_, ?_⟩, ?_⟩)))))))))
          · exact (hevZ _ hi).trans hnew.1
          · intro w' h' e' hw1 hw2 hdev' hww
            have hw'lt : w' < y.size := by omega
            exact hnew.2.2.2.2.1 w' h' e' hw1 hw2 ((Eq.symm (hevZ _ hw'lt)).trans hdev') hww
          · intro k hk1 hk2 hkd
            have hklt : k < y.size := by omega
            exact hnew.2.2.2.2.2.1 k hk1 hk2 ((Eq.symm (hevZ _ hklt)).trans hkd)
          · intro k hk1 hk2 hkc
            have hklt : k < y.size := by omega
            exact hnew.2.2.2.2.2.2 k hk1 hk2 ((Eq.symm (hevZ _ hklt)).trans hkc)
          · exact (hevZ _ hj).symm.trans hdrain
    | trans h1 h2 ih1 ih2 =>
      refine Hb.trans (ih1 hi ?_) (ih2 ?_ hj)
      · have hbc := hWF.hbForward _ _ h2
        omega
      · have hbc := hWF.hbForward _ _ h2
        omega
  · intro hHb
    induction hHb with
    | po hpo =>
      exact Hb.po ((po_append_iff_ends hWF tail hi hj).mp hpo)
    | sw hsw =>
      rcases hsw with ⟨hh1, e1, a1, d1, hh2, e2, a2, d2, hiEv, -, -, -, -, -, -, -⟩ |
        hh | ⟨c, c', d, e, -, hsp, -, -, -⟩ | ⟨c, c', hEnd, hJoin, -⟩ | ⟨-, hpre⟩ | hrev
      · exact (ends_not_access (hclsZ _ _ hi hiEv) rfl).elim
      · have hhY : canonicalHandoff y.event _ _ :=
          (canonical_append_iff_ends (dom0 := dom0) (dur := dur) hWF tail hi hj).mp hh
        exact Hb.sw (Or.inr (Or.inl (by rw [hHoffY]; exact hhY)))
      · exact (ends_not_spawn (hclsZ _ _ hi hsp) rfl).elim
      · exact (ends_not_join (hclsZ _ _ hj hJoin) rfl).elim
      · rcases hpre with ⟨c, c', hs, e, hpreJ, -⟩ | ⟨c, c', hs, c'', hpreI, -⟩
        · exact (ends_not_preempt (hclsZ _ _ hj hpreJ) rfl).elim
        · exact (ends_not_preempt (hclsZ _ _ hi hpreI) rfl).elim
      · rcases hrev with ⟨hh, e, a, d, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, e, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, cg, ddg, ag, shpg, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, csh, ddsh, shpsh, c, h2, hiEv, hjEv, hbase, hgen, hlt, hnc, hctx, hns⟩ |
          ⟨hh, e, l, hnew, hdrain⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, e, a, d, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · exact (hevZ _ hi).symm.trans hiEv
          · exact (hevZ _ hj).symm.trans hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hevZ k (by omega)).trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj, (hevZ s (by omega)).trans hsp⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, e, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · exact (hevZ _ hi).symm.trans hiEv
          · exact (hevZ _ hj).symm.trans hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hevZ k (by omega)).trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj, (hevZ s (by omega)).trans hsp⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, cg, ddg, ag, shpg, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · exact (hevZ _ hi).symm.trans hiEv
          · exact (hevZ _ hj).symm.trans hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hevZ k (by omega)).trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj, (hevZ s (by omega)).trans hsp⟩
        · apply Hb.sw
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨hh, csh, ddsh, shpsh, c, h2, ?_, ?_, hbase, hgen, hlt, ?_, hctx, ?_⟩
          · exact (hevZ _ hi).symm.trans hiEv
          · exact (hevZ _ hj).symm.trans hjEv
          · intro k hk1 hk2 hkcr
            exact hnc k hk1 hk2 ((hevZ k (by omega)).trans hkcr)
          · rintro ⟨s, c0, d, hsj, hsp⟩
            exact hns ⟨s, c0, d, hsj, (hevZ s (by omega)).trans hsp⟩
        · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hh, e, l, ⟨?_, hnew.2.1, hnew.2.2.1, hnew.2.2.2.1, ?_, ?_, ?_⟩, ?_⟩)))))))))
          · exact (hevZ _ hi).trans hnew.1
          · intro w' h' e' hw1 hw2 hdev' hww
            exact hnew.2.2.2.2.1 w' h' e' hw1 hw2 ((Eq.symm (hevZ _ (show w' < y.size by omega))).trans hdev')) hww
          · intro k hk1 hk2 hkd
            exact hnew.2.2.2.2.2.1 k hk1 hk2 ((Eq.symm (hevZ _ (show k < y.size by omega))).trans hkd)
          · intro k hk1 hk2 hkc
            exact hnew.2.2.2.2.2.2 k hk1 hk2 ((Eq.symm (hevZ _ (show k < y.size by omega))).trans hkc)
          · exact (hevZ _ hj).symm.trans hdrain
    | trans h1 h2 ih1 ih2 =>
      have hbc := (ofList_wellFormed_any (evs := evList y ++ tail) (dom := dom0)
        (dur := dur)).hbForward _ _ h2
      exact Hb.trans (ih1 hi (by omega)) (ih2 (by omega) hj)

/-- Context `0` is in its starting domain at every index of an execution from a list of
    classified events of `p_ends`. -/
theorem domainAt_ofList_ends {evs : List Ev} {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hno : ∀ (i : Nat) (e : Ev), evs[i]? = some e → endsBEventForm e) (i : Nat) :
    (Execution.ofList evs dom0 dur).DomainAt 0 i (dom0 0) := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s d' _ hsw
    exact (ends_not_switch (hno s _ hsw) rfl).elim
  · intro s c0 d' hsp _
    exact (ends_not_spawn (hno s _ hsp) rfl).elim

/-- Context `0` is in its starting domain at every index of an execution of `p_ends`. -/
theorem domainAt_zero_of_ends {y : Execution}
    (hcls : ∀ i e, y.event i = some e → endsBEventForm e) {i d : Nat}
    (h : y.DomainAt 0 i d) : d = y.domain0 0 := by
  rcases h with ⟨s, -, hsw, -, -⟩ | ⟨-, hstart⟩
  · exact (ends_not_switch (hcls _ _ hsw) rfl).elim
  · rcases hstart with ⟨s, c0, hsp, -, -⟩ | ⟨-, hdom⟩
    · exact (ends_not_spawn (hcls _ _ hsp) rfl).elim
    · exact hdom.symm

/-- Taking `k` more events after a whole list. -/
theorem take_append_length_add_ends (L T : List Ev) (k : Nat) :
    (L ++ T).take (L.length + k) = L ++ T.take k := by
  induction L generalizing k with
  | nil => simp only [List.length_nil, Nat.zero_add, List.nil_append]
  | cons a L ih =>
    simp only [List.cons_append, List.length_cons]
    rw [show L.length + 1 + k = (L.length + k) + 1 by omega, List.take_succ_cons, ih]

/-- The tick of a list built so far, read off its prefix in the final execution. -/
theorem uarchAt_append_take_ends {L tail : List Ev} {dom0 : Ctx → Nat}
    {dur : Option (Nat × Nat)} {cell : Nat} :
    (Execution.ofList (L ++ tail) dom0 dur).uarchAt L.length cell =
      cellFold cell L := by
  rw [uarchAt_ofList_take]
  have htake : (L ++ tail).take L.length = L := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [htake]
  rfl

/-- The timing-cell state inside an appended tail. -/
theorem uarchAt_append_add_ends {L tail : List Ev} {dom0 : Ctx → Nat}
    {dur : Option (Nat × Nat)} (k cell : Nat) :
    (Execution.ofList (L ++ tail) dom0 dur).uarchAt (L.length + k) cell =
      cellFold cell (L ++ tail.take k) := by
  rw [uarchAt_ofList_take, take_append_length_add_ends]
  rfl

/-- The next index of a thread event list is the same in an appended execution. -/
theorem nextIndex_append_ends {y : Execution} (hWF : y.WellFormed)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} (tail : List Ev)
    (evs : List (Nat × Ev)) :
    nextIndex (Execution.ofList (evList y ++ tail) dom0 dur)
      (evs ++ idxList (evList y).length tail) = nextIndex y evs := by
  cases evs with
  | nil =>
    have hlen : (evList y).length = y.size := length_evList hWF
    cases tail with
    | nil =>
      simp only [idxList, List.append_nil, nextIndex]
      rw [ofList_size, hlen]
    | cons e tail =>
      simp only [List.nil_append, idxList, hlen, nextIndex]
  | cons p evs =>
    rfl

end Gabbro.Core.Goal.M1.ProbB
