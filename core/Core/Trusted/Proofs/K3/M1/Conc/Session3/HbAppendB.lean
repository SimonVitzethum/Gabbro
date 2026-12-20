module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.AppendFormsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-- Appending events to the event list of an execution keeps its events on
    the prefix, at any domain map. -/
theorem sess_ofList_append_event {dom : Ctx → Nat} {y : Execution} (hWF : y.WellFormed)
    (tail : List Ev) {i : Nat} (hi : i < y.size) :
    (Execution.ofList (evList y ++ tail) dom none).event i = y.event i := by
  obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
  rw [he, ofList_event, List.getElem?_append_left (by
    rw [length_evList hWF]; exact hi)]
  exact hi'

/-- The size of an execution built by appending to the event list. -/
theorem sess_ofList_append_size {dom : Ctx → Nat} {y : Execution} (hWF : y.WellFormed)
    (tail : List Ev) :
    (Execution.ofList (evList y ++ tail) dom none).size =
      y.size + tail.length := by
  rw [ofList_size, List.length_append, length_evList hWF]

/-- Program order agrees on a prefix between an execution and its event-list
    append, at any domain map. -/
theorem sess_po_append_iff {dom : Ctx → Nat} {y : Execution} (hWF : y.WellFormed)
    (tail : List Ev) {i j : Nat} (hi : i < y.size) (hj : j < y.size) :
    (Execution.ofList (evList y ++ tail) dom none).po i j ↔ y.po i j := by
  constructor
  · intro hpo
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
    have hpa := hWF.poProgram i j a b hpo ha hb
    refine ⟨hlt, a, b, ?_, ?_, hWF.poSameCtx i j a b hpo ha hb, hpa.1, hpa.2⟩
    · have hevi := sess_ofList_append_event (dom := dom) hWF tail hi
      rw [ofList_event] at hevi
      rw [hevi]
      exact ha
    · have hevj := sess_ofList_append_event (dom := dom) hWF tail hj
      rw [ofList_event] at hevj
      rw [hevj]
      exact hb
/-- The canonical hand-overs at two prefix indices depend only on the prefix
    events, at any domain map. -/
theorem sess_canonical_append_iff {dom : Ctx → Nat} {y : Execution} (hWF : y.WellFormed) (tail : List Ev)
    {i j : Nat} (hi : i < y.size) (hj : j < y.size) :
    canonicalHandoff (Execution.ofList (evList y ++ tail) dom none).event i j ↔
      canonicalHandoff y.event i j := by
  have hev : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) dom none).event k = y.event k :=
    fun k hk => sess_ofList_append_event hWF tail hk
  unfold canonicalHandoff
  constructor
  · rintro ⟨hlt, h⟩
    refine ⟨hlt, ?_⟩
    rcases h with ⟨c, c', l, rank, h1, h2, h3⟩ | ⟨c, c', p, h1, h2⟩ | ⟨c, d, hh, a, shp, e, h1, h2, h3⟩ | ⟨⟨e, h1⟩, h2⟩ | ⟨c, d, hh, shp, e, h1, h2, h3⟩ | ⟨c, hh, d, sz, a, shp, c2, b, s, g, o, l, k, p, du, ly, h1, hai, hex, h2⟩ | ⟨c, q, m, h1, h2, h3⟩ | ⟨h1, e, h2⟩ | ⟨c, c', l, h1, h2⟩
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
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hh, d, sz, a, shp, c2, b, s, g, o, l, k, p, du, ly, ?_, ?_, ?_, ?_⟩)))))
      · rwa [hev i hi] at h1
      · exact hai
      · obtain ⟨c', o', l', k', p', d', shp', ly', h4a, h4b⟩ := hex
        refine ⟨c', o', l', k', p', d', shp', ly', ?_, ?_⟩
        · rwa [hev a (by omega)] at h4a
        · intro a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' ha1 ha2 ha'
          exact h4b a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' ha1 ha2 (by rwa [hev a' (by omega)])
      · obtain ⟨shp2, hj1, hj2, hj3⟩ := h2
        refine ⟨shp2, ?_, hj2, hj3⟩
        rwa [hev j hj] at hj1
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
    rcases h with ⟨c, c', l, rank, h1, h2, h3⟩ | ⟨c, c', p, h1, h2⟩ | ⟨c, d, hh, a, shp, e, h1, h2, h3⟩ | ⟨⟨e, h1⟩, h2⟩ | ⟨c, d, hh, shp, e, h1, h2, h3⟩ | ⟨c, hh, d, sz, a, shp, c2, b, s, g, o, l, k, p, du, ly, h1, hai, hex, h2⟩ | ⟨c, q, m, h1, h2, h3⟩ | ⟨h1, e, h2⟩ | ⟨c, c', l, h1, h2⟩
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
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hh, d, sz, a, shp, c2, b, s, g, o, l, k, p, du, ly, ?_, ?_, ?_, ?_⟩)))))
      · rwa [hev i hi]
      · exact hai
      · obtain ⟨c', o', l', k', p', d', shp', ly', h4a, h4b⟩ := hex
        refine ⟨c', o', l', k', p', d', shp', ly', ?_, ?_⟩
        · rwa [hev a (by omega)]
        · intro a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' ha1 ha2 ha'
          exact h4b a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' ha1 ha2 (by rwa [hev a' (by omega)] at ha')
      · obtain ⟨shp2, hj1, hj2, hj3⟩ := h2
        refine ⟨shp2, ?_, hj2, hj3⟩
        rwa [hev j hj]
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

/-- Happens-before on a prefix is preserved under appending, at any domain
    map. -/
theorem sess_hb_append {dom : Ctx → Nat} {y : Execution} (hWF : y.WellFormed)
    (hcls : ∀ i e, y.event i = some e → SessBEventForm e)
    {tail : List Ev} (hHoffY : y.handoff = canonicalHandoff y.event) :
    ∀ {i j : Nat}, i < y.size → j < y.size → Hb y i j →
      Hb (Execution.ofList (evList y ++ tail) dom none) i j := by
  intro i j hi hj hHb
  induction hHb with
  | po hpo =>
    exact Hb.po ((sess_po_append_iff hWF tail hi hj).mpr hpo)
  | sw hsw =>
    rcases hsw with ⟨⟨hh1, e1, a1, d1, hh2, e2, a2, d2, hiEv, -, -, -, -, -, -, -⟩⟩ |
      hh | ⟨c, c', d, e, -, hsp, -, -, -⟩ | ⟨c, c', hEnd, -, -⟩ | ⟨-, hpre⟩ |
      ⟨hh1, e1, a1, d1, c, h2, hiEv, -, -, -, -, -⟩ | ⟨hh1, e1, c, h2, hiEv, -, -, -, -, -⟩ |
      ⟨hh1, cg, ddg, ag, shpg, cg', h2, hiEv, -, -, -, -, -, -⟩ |
      ⟨hh1, csh, ddsh, shpsh, csh', h2, hiEv, -, -, -, -, -⟩ |
      ⟨hh, e, l, hw, hjEv⟩
    · exact (sessB_not_access (hcls _ _ hiEv) rfl).elim
    · rw [hHoffY] at hh
      exact Hb.sw (Or.inr (Or.inl ((sess_canonical_append_iff (dom := dom) hWF tail hi hj).mpr hh)))
    · exact (sessB_not_spawn (hcls _ _ hsp) rfl).elim
    · exact (sessB_not_endCtx (hcls _ _ hEnd) rfl).elim
    · rcases hpre with ⟨c, c', hs, e, hpreJ, -⟩ | ⟨c, c', hs, c'', hpreI, -⟩
      · exact (sessB_not_preempt (hcls _ _ hpreJ) rfl).elim
      · exact (sessB_not_preempt (hcls _ _ hpreI) rfl).elim
    · exact (sessB_not_access (hcls _ _ hiEv) rfl).elim
    · exact (sessB_not_devWrite (hcls _ _ hiEv) rfl).elim
    · exact (sessB_not_grant (hcls _ _ hiEv) rfl).elim
    · exact (sessB_not_share (hcls _ _ hiEv) rfl).elim
    · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hh, e, l, ?_, ?_⟩)))))))))
      · refine ⟨?_, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_, ?_, ?_⟩
        · rw [sess_ofList_append_event hWF tail hi]; exact hw.1
        · intro w' h' e' ha hb hev hc
          exact hw.2.2.2.2.1 w' h' e' ha hb
            ((sess_ofList_append_event hWF tail (show w' < y.size by omega)).symm.trans hev) hc
        · intro k ha hb hkcr
          exact hw.2.2.2.2.2.1 k ha hb
            ((sess_ofList_append_event hWF tail (show k < y.size by omega)).symm.trans hkcr)
        · intro k ha hb hkcr
          exact hw.2.2.2.2.2.2 k ha hb
            ((sess_ofList_append_event hWF tail (show k < y.size by omega)).symm.trans hkcr)
      · rw [sess_ofList_append_event hWF tail hj]; exact hjEv
  | trans h1 h2 ih1 ih2 =>
    have hk1 : _ < y.size := Nat.lt_trans (hWF.hbForward _ _ h2) hj
    exact Hb.trans (ih1 hi hk1) (ih2 hk1 hj)

/-- Happens-before on a prefix is preserved backwards under appending, at any
    domain map. -/
theorem sess_hb_append_rev {dom : Ctx → Nat} {y : Execution} (hWF : y.WellFormed)
    (hcls : ∀ i e, y.event i = some e → SessBEventForm e)
    {tail : List Ev} (hHoffY : y.handoff = canonicalHandoff y.event)
    {i j : Nat} (hi : i < y.size) (hj : j < y.size)
    (hHb : Hb (Execution.ofList (evList y ++ tail) dom none) i j) :
    Hb y i j := by
  have hwfZ := ofList_wellFormed_any (evs := evList y ++ tail) (dom := dom) (dur := none)
  induction hHb with
  | po hpo =>
    exact Hb.po ((sess_po_append_iff hWF tail hi hj).mp hpo)
  | sw hsw =>
    rcases hsw with ⟨⟨hh1, e1, a1, d1, hh2, e2, a2, d2, hiEv, -, -, -, -, -, -, -⟩⟩ |
      hh | ⟨c, c', d, e, -, hsp, -, -, -⟩ | ⟨c, c', hEnd, -, -⟩ | ⟨-, hpre⟩ |
      ⟨hh1, e1, a1, d1, c, h2, hiEv, -, -, -, -, -⟩ | ⟨hh1, e1, c, h2, hiEv, -, -, -, -, -⟩ |
      ⟨hh1, cg, ddg, ag, shpg, cg', h2, hiEv, -, -, -, -, -, -⟩ |
      ⟨hh1, csh, ddsh, shpsh, csh', h2, hiEv, -, -, -, -, -⟩ |
      ⟨hh, e, l, hw, hjEv⟩
    · exact (sessB_not_access (hcls _ _ (by
        have h2 : (evList y ++ tail)[_]? = some (Ev.access hh1 e1 a1 d1) := hiEv
        rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hi)] at h2
        obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
        rw [he, Option.some.inj (hi'.symm.trans h2)])) rfl).elim
    · exact Hb.sw (Or.inr (Or.inl (by
        rw [hHoffY]
        exact (sess_canonical_append_iff (dom := dom) hWF tail hi hj).mp hh)))
    · exact (sessB_not_spawn (hcls _ _ (by
        have h2 : (evList y ++ tail)[_]? = some (Ev.spawn c c' d) := hsp
        rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hi)] at h2
        obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
        rw [he, Option.some.inj (hi'.symm.trans h2)])) rfl).elim
    · exact (sessB_not_endCtx (hcls _ _ (by
        have h2 : (evList y ++ tail)[_]? = some (Ev.endCtx c') := hEnd
        rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hi)] at h2
        obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
        rw [he, Option.some.inj (hi'.symm.trans h2)])) rfl).elim
    · rcases hpre with ⟨c, c', hs, e, hpreJ, -⟩ | ⟨c, c', hs, c'', hpreI, -⟩
      · exact (sessB_not_preempt (hcls _ _ (by
          have h2 : (evList y ++ tail)[_]? = some (Ev.preempt c c' hs) := hpreJ
          rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hj)] at h2
          obtain ⟨e, he, hi'⟩ := getElem_evList hWF hj
          rw [he, Option.some.inj (hi'.symm.trans h2)])) rfl).elim
      · exact (sessB_not_preempt (hcls _ _ (by
          have h2 : (evList y ++ tail)[_]? = some (Ev.preempt c c' hs) := hpreI
          rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hi)] at h2
          obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
          rw [he, Option.some.inj (hi'.symm.trans h2)])) rfl).elim
    · exact (sessB_not_access (hcls _ _ (by
        have h2 : (evList y ++ tail)[_]? = some (Ev.access hh1 e1 a1 d1) := hiEv
        rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hi)] at h2
        obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
        rw [he, Option.some.inj (hi'.symm.trans h2)])) rfl).elim
    · exact (sessB_not_devWrite (hcls _ _ (by
        have h2 : (evList y ++ tail)[_]? = some (Ev.devWrite hh1 e1) := hiEv
        rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hi)] at h2
        obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
        rw [he, Option.some.inj (hi'.symm.trans h2)])) rfl).elim
    · exact (sessB_not_grant (hcls _ _ (by
        have h2 : (evList y ++ tail)[_]? = some (Ev.grant cg ddg hh1 ag shpg) := hiEv
        rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hi)] at h2
        obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
        rw [he, Option.some.inj (hi'.symm.trans h2)])) rfl).elim
    · exact (sessB_not_share (hcls _ _ (by
        have h2 : (evList y ++ tail)[_]? = some (Ev.share csh ddsh hh1 shpsh) := hiEv
        rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hi)] at h2
        obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
        rw [he, Option.some.inj (hi'.symm.trans h2)])) rfl).elim
    · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hh, e, l, ?_, ?_⟩)))))))))
      · refine ⟨?_, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_, ?_, ?_⟩
        · rw [← sess_ofList_append_event hWF tail hi]; exact hw.1
        · intro w' h' e' ha hb hev hc
          exact hw.2.2.2.2.1 w' h' e' ha hb
            ((sess_ofList_append_event hWF tail (show w' < y.size by omega)).trans hev) hc
        · intro k ha hb hkcr
          exact hw.2.2.2.2.2.1 k ha hb
            ((sess_ofList_append_event hWF tail (show k < y.size by omega)).trans hkcr)
        · intro k ha hb hkcr
          exact hw.2.2.2.2.2.2 k ha hb
            ((sess_ofList_append_event hWF tail (show k < y.size by omega)).trans hkcr)
      · rw [← sess_ofList_append_event hWF tail hj]; exact hjEv
  | trans h1 h2 ih1 ih2 =>
    have hk1 : _ < y.size := Nat.lt_trans (hwfZ.hbForward _ _ h2) hj
    exact Hb.trans (ih1 hi hk1) (ih2 hk1 hj)

/-- The indexed events of a list are pairwise increasing. -/
theorem sess_idxList_pairwise_lt {n : Nat} {l : List Ev} :
    (idxList n l).Pairwise (fun p q => p.1 < q.1) := by
  induction l generalizing n with
  | nil => exact List.Pairwise.nil
  | cons e l ih =>
    refine List.Pairwise.cons (fun p hp => ?_) ih
    obtain ⟨k, hik, -⟩ := mem_idxList.mp hp
    omega


end Gabbro.Core.Goal.M1.Session
