module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.AppendFormsB
public import Core.Trusted.Proofs.K3.M1.Conc.Session.BridgeB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Assembly of an appended execution of the session body over machine B
  (assignment K3-W5b r2, tasks 1–2; the `AssemblyF1B` pattern of W1e): an
  execution built by appending built events to the event list of an execution
  of a session text is again an execution of it, it extends the original, and
  its appended events contain no crash, fault or register fault.
-/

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
    · rw [sess_ofList_append_event hWF tail hi]
      exact ha
    · rw [sess_ofList_append_event hWF tail hj]
      exact hb

/-- The canonical hand-overs at two prefix indices depend only on the prefix
    events, at any domain map. -/
theorem sess_canonical_append_iff {dom : Ctx → Nat} {y : Execution} (hWF : y.WellFormed)
    (tail : List Ev) {i j : Nat} (hi : i < y.size) (hj : j < y.size) :
    canonicalHandoff (Execution.ofList (evList y ++ tail) dom none).event i j ↔
      canonicalHandoff y.event i j := by
  have hev : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) dom none).event k = y.event k :=
    fun k hk => sess_ofList_append_event hWF tail hk
  unfold canonicalHandoff
  constructor
  · rintro ⟨hlt, h⟩
    refine ⟨hlt, ?_⟩
    rcases h with ⟨c, c', l, rank, h1, h2, h3⟩ | ⟨c, c', p, h1, h2⟩ |
      ⟨c, d, hh, a, e, h1, h2, h3⟩ | ⟨⟨e, h1⟩, h2⟩ | ⟨c, d, hh, e, h1, h2, h3⟩ |
      ⟨c, hh, d, sz, a, c2, b, s, g, o, l, k, p, du, ly, h1, hai, hex, h2, h5, h6⟩ |
      ⟨c, q, m, h1, h2, h3⟩ | ⟨h1, e, h2⟩ | ⟨c, c', l, h1, h2⟩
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
    · refine Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, e, ?_, ?_, ?_⟩))
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
      · exact h3
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, ?_⟩, ?_⟩)))
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, e, ?_, ?_, ?_⟩))))
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
      · exact h3
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c, hh, d, sz, a, c2, b, s, g, o, l, k, p, du, ly, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))
      · rwa [hev i hi] at h1
      · exact hai
      · obtain ⟨c', o', l', k', p', d', ly', h4a, h4b⟩ := hex
        refine ⟨c', o', l', k', p', d', ly', ?_, ?_⟩
        · rwa [hev a (by omega)] at h4a
        · intro a' c'' sz'' o'' l'' k'' p'' d'' ly'' ha1 ha2 ha'
          obtain ⟨h4b1, h4b2⟩ := h4b a' c'' sz'' o'' l'' k'' p'' d'' ly'' ha1 ha2
          refine ⟨fun hh => h4b1 ?_, fun hh => h4b2 ?_⟩
          · rwa [hev a' (by omega)]
          · rwa [hev a' (by omega)]
      · rwa [hev j hj] at h2
      · exact h5
      · exact h6
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c, q, m, ?_, ?_, ?_⟩))))))
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
      · exact h3
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨?_, e, ?_⟩)))))))
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨c, c', l, ?_, ?_⟩)))))))
      · rwa [hev i hi] at h1
      · rwa [hev j hj] at h2
  · rintro ⟨hlt, h⟩
    refine ⟨hlt, ?_⟩
    rcases h with ⟨c, c', l, rank, h1, h2, h3⟩ | ⟨c, c', p, h1, h2⟩ |
      ⟨c, d, hh, a, e, h1, h2, h3⟩ | ⟨⟨e, h1⟩, h2⟩ | ⟨c, d, hh, e, h1, h2, h3⟩ |
      ⟨c, hh, d, sz, a, c2, b, s, g, o, l, k, p, du, ly, h1, hai, hex, h2, h5, h6⟩ |
      ⟨c, q, m, h1, h2, h3⟩ | ⟨h1, e, h2⟩ | ⟨c, c', l, h1, h2⟩
    · refine Or.inl ⟨c, c', l, rank, ?_, ?_, ?_⟩
      · rw [hev i hi]
        exact h1
      · rw [hev j hj]
        exact h2
      · intro k hik hkj c'' r
        obtain ⟨h3a, h3b⟩ := h3 k hik hkj c'' r
        refine ⟨fun hh => h3a ?_, fun hh => h3b ?_⟩
        · rw [hev k (by omega)]
          exact hh
        · rw [hev k (by omega)]
          exact hh
    · refine Or.inr (Or.inl ⟨c, c', p, ?_, ?_⟩)
      · rw [hev i hi]
        exact h1
      · rw [hev j hj]
        exact h2
    · refine Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, e, ?_, ?_, ?_⟩))
      · rw [hev i hi]
        exact h1
      · rw [hev j hj]
        exact h2
      · exact h3
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, ?_⟩, ?_⟩)))
      · rw [hev i hi]
        exact h1
      · rw [hev j hj]
        exact h2
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, e, ?_, ?_, ?_⟩))))
      · rw [hev i hi]
        exact h1
      · rw [hev j hj]
        exact h2
      · exact h3
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c, hh, d, sz, a, c2, b, s, g, o, l, k, p, du, ly, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))
      · rw [hev i hi]
        exact h1
      · exact hai
      · obtain ⟨c', o', l', k', p', d', ly', h4a, h4b⟩ := hex
        refine ⟨c', o', l', k', p', d', ly', ?_, ?_⟩
        · rw [hev a (by omega)]
          exact h4a
        · intro a' c'' sz'' o'' l'' k'' p'' d'' ly'' ha1 ha2 ha'
          obtain ⟨h4b1, h4b2⟩ := h4b a' c'' sz'' o'' l'' k'' p'' d'' ly'' ha1 ha2
          refine ⟨fun hh => h4b1 ?_, fun hh => h4b2 ?_⟩
          · rw [hev a' (by omega)]
            exact hh
          · rw [hev a' (by omega)]
            exact hh
      · rw [hev j hj]
        exact h2
      · exact h5
      · exact h6
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c, q, m, ?_, ?_, ?_⟩))))))
      · rw [hev i hi]
        exact h1
      · rw [hev j hj]
        exact h2
      · exact h3
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨?_, e, ?_⟩)))))))
      · rw [hev i hi]
        exact h1
      · rw [hev j hj]
        exact h2
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨c, c', l, ?_, ?_⟩)))))))
      · rw [hev i hi]
        exact h1
      · rw [hev j hj]
        exact h2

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
      hh | ⟨c, c', d, e, -, hsp, -, -, -⟩ | ⟨c, c', hEnd, -, -⟩ | ⟨-, hpre⟩
    · exact (sessB_not_access (hcls i _ hiEv) rfl).elim
    · rw [hHoffY] at hh
      exact Hb.sw (Or.inr (Or.inl ((sess_canonical_append_iff hWF tail hi hj).mpr hh)))
    · exact (sessB_not_spawn (hcls i _ (by
        rw [sess_ofList_append_event hWF tail hi]
        exact hsp)) rfl).elim
    · exact (sessB_not_endCtx (hcls i _ (by
        rw [sess_ofList_append_event hWF tail hi]
        exact hEnd)) rfl).elim
    · rcases hpre with ⟨c, c', hs, e, hpreJ, -⟩ | ⟨c, c', hs, c'', hpreI, -⟩
      · exact (sessB_not_preempt (hcls j _ (by
          rw [sess_ofList_append_event hWF tail hj]
          exact hpreJ)) rfl).elim
      · exact (sessB_not_preempt (hcls i _ (by
          rw [sess_ofList_append_event hWF tail hi]
          exact hpreI)) rfl).elim
  | trans h1 h2 ih1 ih2 =>
    refine Hb.trans (ih1 hi ?_) (ih2 ?_ hj)
    · have hbc := hWF.hbForward _ _ h2
      omega
    · have hbc := hWF.hbForward _ _ h1
      omega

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
      hh | ⟨c, c', d, e, -, hsp, -, -, -⟩ | ⟨c, c', hEnd, -, -⟩ | ⟨-, hpre⟩
    · have hevi : y.event i = some (.access hh1 e1 a1 d1) := by
        have h2 : (evList y ++ tail)[i]? = some (.access hh1 e1 a1 d1) := hiEv
        rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hi)] at h2
        obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
        rw [he, Option.some.inj (hi'.symm.trans h2)]
      exact (sessB_not_access (hcls i _ hevi) rfl).elim
    · exact Hb.sw (Or.inr (Or.inl (by
        rw [← hHoffY]
        exact (sess_canonical_append_iff hWF tail hi hj).mp hh)))
    · have hevi : y.event i = some (.spawn c c' d) := by
        have h2 : (evList y ++ tail)[i]? = some (.spawn c c' d) := by
          have h3 : (Execution.ofList (evList y ++ tail) dom none).event i =
              some (.spawn c c' d) := hsp
          exact h3
        rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hi)] at h2
        obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
        rw [he, Option.some.inj (hi'.symm.trans h2)]
      exact (sessB_not_spawn (hcls i _ hevi) rfl).elim
    · have hevi : y.event i = some (.endCtx c') := by
        have h2 : (evList y ++ tail)[i]? = some (.endCtx c') := by
          have h3 : (Execution.ofList (evList y ++ tail) dom none).event i =
              some (.endCtx c') := hEnd
          exact h3
        rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hi)] at h2
        obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
        rw [he, Option.some.inj (hi'.symm.trans h2)]
      exact (sessB_not_endCtx (hcls i _ hevi) rfl).elim
    · rcases hpre with ⟨c, c', hs, e, hpreJ, -⟩ | ⟨c, c', hs, c'', hpreI, -⟩
      · have hevj : y.event j = some (.preempt c c' hs) := by
          have h2 : (evList y ++ tail)[j]? = some (.preempt c c' hs) := by
            have h3 : (Execution.ofList (evList y ++ tail) dom none).event j =
                some (.preempt c c' hs) := hpreJ
            exact h3
          rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hj)] at h2
          obtain ⟨e, he, hi'⟩ := getElem_evList hWF hj
          rw [he]
          exact h2
        exact (sessB_not_preempt (hcls j _ hevj) rfl).elim
      · have hevi : y.event i = some (.preempt c c' hs) := by
          have h2 : (evList y ++ tail)[i]? = some (.preempt c c' hs) := by
            have h3 : (Execution.ofList (evList y ++ tail) dom none).event i =
                some (.preempt c c' hs) := hpreI
            exact h3
          rw [List.getElem?_append_left (by rw [length_evList hWF]; exact hi)] at h2
          obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
          rw [he]
          exact h2
        exact (sessB_not_preempt (hcls i _ hevi) rfl).elim
  | trans h1 h2 ih1 ih2 =>
    refine Hb.trans (ih1 hi ?_) (ih2 ?_ hj)
    · have hbc := hwfZ.hbForward _ _ h2
      omega
    · have hbc := hwfZ.hbForward _ _ h1
      omega

/-- The indexed events of a list are pairwise increasing. -/
theorem sess_idxList_pairwise_lt {n : Nat} {l : List Ev} :
    (idxList n l).Pairwise (fun p q => p.1 < q.1) := by
  induction l generalizing n with
  | nil => exact List.Pairwise.nil
  | cons e l ih =>
    refine List.Pairwise.cons (fun p hp => ?_) ih
    obtain ⟨k, hik, -⟩ := mem_idxList.mp hp
    omega

/-- The assembled appended execution. -/
theorem sess_execsB_append {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {h : Hw} (hc : h.cpuFaults = false) {y : Execution}
    (hyE : M.execsB txt h y) {tail : List Ev}
    (htail : ∀ e ∈ tail, SessYEvForm e) (htailnc : ∀ e ∈ tail, e ≠ .crash)
    {evs0 : List (Nat × Ev)} (hEvOf0 : y.EventsOf 0 evs0)
    (hth : Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none) (M.code txt) h 0
      (TCtl.init (M.code txt) 0) (evs0 ++ idxList (evList y).length tail)) :
    M.execsB txt h (Execution.ofList (evList y ++ tail) (M.initDom txt) none) ∧
    y.Extends (Execution.ofList (evList y ++ tail) (M.initDom txt) none) ∧
    (∀ i, y.size ≤ i →
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i ≠ some .crash ∧
      (∀ l v, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i ≠
        some (.fault l v)) ∧
      ∀ c' pc r v hh, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i ≠
        some (.glitch c' pc r v hh)) ∧
    (Execution.ofList (evList y ++ tail) (M.initDom txt) none).size =
      y.size + tail.length := by
  have hcls : ∀ i e, y.event i = some e → SessBEventForm e :=
    sess_b_class F hc hyE
  have hformsZ : ∀ e ∈ evList y ++ tail, SessBEventForm e :=
    fun e he => (List.mem_append.mp he).elim
      (sessBform_evList F hc hyE e)
      (fun hh => sessY_to_sessB (htail e hh))
  obtain ⟨hExec, hDurY, hRecvY, -, hFaultValY, -⟩ := hyE
  obtain ⟨hWF, hDom0, -, hFaultY, hCrashY, -, hNoiseY, hWbY, -, hHoffY⟩ := hExec
  set dom0 : Ctx → Nat := M.initDom txt with hdom0def
  have hlen : (evList y).length = y.size := length_evList hWF
  have hsizeZ : (Execution.ofList (evList y ++ tail) (M.initDom txt) none).size =
      y.size + tail.length := by
    rw [ofList_size, List.length_append, length_evList hWF]
  have hevZ : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event k = y.event k :=
    fun k hk => sess_ofList_append_event hWF tail hk
  have hltOfMem : ∀ p ∈ evs0, p.1 < y.size := by
    intro p hp
    have hevp := (hEvOf0.2.1 p hp).1
    exact (hWF.domain p.1).mp (by rw [hevp]; exact Option.isSome_some)
  have hEvOfZ : (Execution.ofList (evList y ++ tail) (M.initDom txt) none).EventsOf 0
      (evs0 ++ idxList (evList y).length tail) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i e hi hdisj
      by_cases hi2 : i < y.size
      · have hiy : y.event i = some e := by
          rw [← hevZ i hi2]
          exact hi
        exact List.mem_append_left _ (hEvOf0.1 i e hiy hdisj)
      · have hi' : (evList y ++ tail)[i]? = some e := hi
        have hk : tail[i - (evList y).length]? = some e := by
          rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
          exact hi'
        exact List.mem_append_right _ (mem_idxList.mpr ⟨i - (evList y).length, by omega, hk⟩)
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨hev, hcond⟩ := hEvOf0.2.1 p hp
        refine ⟨?_, hcond⟩
        rw [hevZ p.1 (hltOfMem p hp)]
        exact hev
      · obtain ⟨k, hik, hk⟩ := mem_idxList.mp hp
        have hform : SessYEvForm p.2 := htail p.2 (List.mem_of_getElem? hk)
        refine ⟨?_, ?_⟩
        · show (Execution.ofList (evList y ++ tail) dom0 none).event p.1 = some p.2
          rw [hik, ofList_event, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          exact hk
        · rcases hform with h1 | ⟨v, h1, -⟩ | ⟨dd, _rd, h1⟩ | ⟨cell, w, h1⟩ | ⟨m, h1, -, -⟩
          · rw [h1]
            exact Or.inl ⟨rfl, rfl⟩
          · rw [h1]
            exact Or.inl ⟨rfl, rfl⟩
          · rw [h1]
            exact Or.inl ⟨rfl, rfl⟩
          · rw [h1]
            exact Or.inl ⟨rfl, rfl⟩
          · rw [h1]
            exact Or.inl ⟨rfl, rfl⟩
    · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · exact hEvOf0.2.2.imp_of_mem (fun {p} {q} hp hq hHb =>
          sess_hb_append hWF hcls hHoffY (hltOfMem p hp) (hltOfMem q hq) hHb)
      · exact sess_idxList_pairwise_lt.imp_of_mem (fun {p} {q} hp hq hlt => by
          obtain ⟨k, hik, hk⟩ := mem_idxList.mp hp
          obtain ⟨k', hik', hk'⟩ := mem_idxList.mp hq
          have hevp : (evList y ++ tail)[p.1]? = some p.2 := by
            rw [hik, List.getElem?_append_right (by omega : (evList y).length ≤ p.1)]
            have hsub : p.1 = (evList y).length + k := by omega
            rw [hsub, Nat.add_sub_cancel_left]
            exact hk
          have hevq : (evList y ++ tail)[q.1]? = some q.2 := by
            rw [hik', List.getElem?_append_right (by omega : (evList y).length ≤ q.1)]
            have hsub : q.1 = (evList y).length + k' := by omega
            rw [hsub, Nat.add_sub_cancel_left]
            exact hk'
          have hformp : SessYEvForm p.2 := htail p.2 (List.mem_of_getElem? hk)
          have hformq : SessYEvForm q.2 := htail q.2 (List.mem_of_getElem? hk')
          by_cases hcrp : p.2 = .crash
          · rw [hcrp] at hevp
            exact hb_crash_left_pg hlt hevp ⟨q.2, hevq⟩
          by_cases hcrq : q.2 = .crash
          · rw [hcrq] at hevq
            exact hb_crash_right_pg hlt ⟨p.2, hevp⟩ hevq
          · obtain ⟨hctxp, hofp⟩ := sessY_ctx0_ne hformp hcrp
            obtain ⟨hctxq, hofq⟩ := sessY_ctx0_ne hformq hcrq
            exact Hb.po ⟨hlt, p.2, q.2, hevp, hevq, by rw [hctxp, hctxq], hofp, hofq⟩)
      · intro p hp q hq
        obtain ⟨k', hik', hk'⟩ := mem_idxList.mp hq
        have hlt : p.1 < q.1 := by
          have hp1 := hltOfMem p hp
          omega
        have hevp : (evList y ++ tail)[p.1]? = some p.2 := by
          have hev := (hEvOf0.2.1 p hp).1
          have h2 : (Execution.ofList (evList y ++ tail) dom0 none).event p.1 =
              some p.2 := by
            rw [hevZ p.1 (hltOfMem p hp)]
            exact hev
          exact h2
        have hevq : (evList y ++ tail)[q.1]? = some q.2 := by
          rw [hik', List.getElem?_append_right (by omega : (evList y).length ≤ q.1)]
          have hsub : q.1 = (evList y).length + k' := by omega
          rw [hsub, Nat.add_sub_cancel_left]
          exact hk'
        have hformq : SessYEvForm q.2 := htail q.2 (List.mem_of_getElem? hk')
        by_cases hcrp : p.2 = .crash
        · rw [hcrp] at hevp
          exact hb_crash_left_pg hlt hevp ⟨q.2, hevq⟩
        by_cases hcrq : q.2 = .crash
        · rw [hcrq] at hevq
          exact hb_crash_right_pg hlt ⟨p.2, hevp⟩ hevq
        · obtain ⟨hctxq, hofq⟩ := sessY_ctx0_ne hformq hcrq
          have hcondp := (hEvOf0.2.1 p hp).2
          rcases hcondp with ⟨hctxp, hofp⟩ | hcrp2
          · exact Hb.po ⟨hlt, p.2, q.2, hevp, hevq, by rw [hctxp, hctxq], hofp, hofq⟩
          · exact (hcrp hcrp2).elim
  have hpre : ∀ (c : Ctx) (j : Nat) (c₀ : Ctx) (hs : List Handle) (l : List (Nat × Ev)),
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event j =
        some (.preempt c₀ c hs) → ∀ p ∈ l, j < p.1 →
      (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
        (Execution.ofList (evList y ++ tail) dom0 none).event k = some .crash := by
    intro c j c₀ hs l hj
    exact (sessB_not_preempt (hformsZ _ (List.mem_of_getElem? hj)) rfl).elim
  have hpre2 : ∀ (c : Ctx) (j : Nat) (c₀ : Ctx) (hs : List Handle) (l : List (Nat × Ev)),
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event j =
        some (.preempt c₀ c hs) → ∀ p ∈ l, p.1 < j →
      ( ∀ q ∈ l, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
      (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch c cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨
        ∃ pc r v hh, p.2 = .glitch c pc r v hh :=
    fun c j c₀ hs l hj => (sessB_not_preempt (hformsZ _ (List.mem_of_getElem? hj)) rfl).elim
  have hCrashZ : ∀ i, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i =
        some .crash → h.crashes = true := by
    intro i hi
    have hi' : (evList y ++ tail)[i]? = some .crash := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some .crash := by
        rw [← hevZ i hi2]
        exact hi
      exact hCrashY i hiy
    · have hk : tail[i - (evList y).length]? = some .crash := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      exact (htailnc .crash (List.mem_of_getElem? hk) rfl).elim
  have hFaultZ : ∀ i l v, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i =
        some (.fault l v) → h.faults = true := by
    intro i l v hi
    have hi' : (evList y ++ tail)[i]? = some (.fault l v) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.fault l v) := by
        rw [← hevZ i hi2]
        exact hi
      exact hFaultY i l v hiy
    · have hk : tail[i - (evList y).length]? = some (.fault l v) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      exact (sessY_not_fault (htail _ (List.mem_of_getElem? hk)) rfl).elim
  have hFaultValZ : ∀ i l v, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i =
        some (.fault l v) → v < 2 ^ 64 := by
    intro i l v hi
    have hi' : (evList y ++ tail)[i]? = some (.fault l v) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.fault l v) := by
        rw [← hevZ i hi2]
        exact hi
      exact hFaultValY i l v hiy
    · have hk : tail[i - (evList y).length]? = some (.fault l v) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      exact (sessY_not_fault (htail _ (List.mem_of_getElem? hk)) rfl).elim
  have hNoiseZ : ∀ i cell w,
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i =
        some (.noise cell w) → h.outsideTouches cell = true := by
    intro i cell w hi
    have hi' : (evList y ++ tail)[i]? = some (.noise cell w) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.noise cell w) := by
        rw [← hevZ i hi2]
        exact hi
      exact hNoiseY i cell w hiy
    · have hk : tail[i - (evList y).length]? = some (.noise cell w) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      have hform := htail _ (List.mem_of_getElem? hk)
      rcases hform with hcase | ⟨vv, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell', w', hcase⟩ |
        ⟨m, hcase, -, -⟩ <;>
        simp only [reduceCtorEq] at hcase
  have hWbZ : ∀ i l, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i =
        some (.writeBack l) → h.crashes = true := by
    intro i l hi
    have hi' : (evList y ++ tail)[i]? = some (.writeBack l) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.writeBack l) := by
        rw [← hevZ i hi2]
        exact hi
      exact hWbY i l hiy
    · have hk : tail[i - (evList y).length]? = some (.writeBack l) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      have hform := htail _ (List.mem_of_getElem? hk)
      rcases hform with hcase | ⟨vv, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
        ⟨m, hcase, -, -⟩ <;>
        simp only [reduceCtorEq] at hcase
  have hDurZ : (Execution.ofList (evList y ++ tail) (M.initDom txt) none).durRegion =
      durableOfText txt := F.durableF.symm
  have hRecvZ : ∀ i c m,
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i =
        some (.recv c m) → m.label = labelOfText txt m.qid ∧ m.payload < 2 ^ 64 := by
    intro i c m hi
    have hi' : (evList y ++ tail)[i]? = some (.recv c m) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.recv c m) := by
        rw [← hevZ i hi2]
        exact hi
      exact hRecvY i c m hiy
    · have hk : tail[i - (evList y).length]? = some (.recv c m) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      have hform := htail _ (List.mem_of_getElem? hk)
      rcases hform with hcase | ⟨vv, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
        ⟨m', hcase, hlab, hpay⟩
      · simp only [reduceCtorEq] at hcase
      · simp only [reduceCtorEq] at hcase
      · simp only [reduceCtorEq] at hcase
      · simp only [reduceCtorEq] at hcase
      · simp only [Ev.recv.injEq] at hcase
        obtain ⟨-, rfl⟩ := hcase
        exact ⟨by rw [labelOfText_eq_qlabel, F.qlabelF] at hlab ⊢; exact hlab, hpay⟩
  have hExtendsZ : y.Extends (Execution.ofList (evList y ++ tail) (M.initDom txt) none) := by
    refine ⟨?_, hDom0.symm, fun i hi => hevZ i hi, fun i j hi hj => ?_⟩
    · rw [hsizeZ]
      exact Nat.le_add_right _ _
    · refine ⟨sess_po_append_iff hWF tail hi hj, ?_⟩
      show canonicalHandoff
          (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i j ↔
        y.handoff i j
      rw [hHoffY]
      exact sess_canonical_append_iff hWF tail hi hj
  have hNoBadZ : ∀ i, y.size ≤ i →
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i ≠ some .crash ∧
      (∀ l v, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i ≠
        some (.fault l v)) ∧
      ∀ c' pc r v hh, (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i ≠
        some (.glitch c' pc r v hh) := by
    intro i hi
    have htailmem : ∀ {e : Ev},
        (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event i = some e →
        e ∈ tail := by
      intro e hev
      have hlt : i < (evList y ++ tail).length := by
        have hz := ofList_wellFormed_any (evs := evList y ++ tail)
          (dom := M.initDom txt) (dur := none)
        have hdi := (hz.domain i).mp (by rw [hev]; exact Option.isSome_some)
        rwa [ofList_size] at hdi
      have hk : tail[i - (evList y).length]? = some e := by
        have h2 : (evList y ++ tail)[i]? = some e := hev
        rwa [List.getElem?_append_right (by rw [hlen]; exact hi)] at h2
      exact List.mem_of_getElem? hk
    refine ⟨fun hc => (htailnc _ (htailmem hc) rfl).elim, fun l v hc => ?_,
      fun c' pc r v hh hc => ?_⟩
    · exact sessY_not_fault (htail _ (htailmem hc)) rfl
    · have hform := htail _ (htailmem hc)
      rcases hform with hcase | ⟨vv, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
        ⟨m, hcase, -, -⟩ <;>
        simp only [reduceCtorEq] at hcase
  refine ⟨⟨⟨ofList_wellFormed_any, rfl, sessB_forms_runtime hformsZ,
      hFaultZ, hCrashZ, fun _ => sessB_forms_mca hformsZ, hNoiseZ, hWbZ, ?_, rfl⟩, hDurZ,
      hRecvZ,
      fun i hh e a d hi _ => (sessB_not_access (hformsZ _ (List.mem_of_getElem? hi)) rfl).elim,
      hFaultValZ,
      fun i c base size gen owner label kind purpose du ly hi =>
        (sessB_not_alloc (hformsZ _ (List.mem_of_getElem? hi)) rfl).elim⟩, hExtendsZ,
    hNoBadZ, hsizeZ⟩
  intro c
  by_cases hc0 : c = 0
  · subst hc0
    exact ⟨evs0 ++ idxList (evList y).length tail, hEvOfZ,
      fun _ => ⟨hth, fun hne => absurd rfl hne,
        fun j c₀ hs hj => hpre 0 j c₀ hs (evs0 ++ idxList (evList y).length tail) hj,
        fun j c₀ hs hj => hpre2 0 j c₀ hs (evs0 ++ idxList (evList y).length tail) hj⟩,
      fun ht => absurd ht (by rw [F.outsideF 0]; exact Bool.false_ne_true)⟩
  · refine ⟨crashPairs 0 (evList y ++ tail), sessB_eventsOf_ne hc0 hformsZ,
      fun _ => ⟨sessB_thread_crashPairs (pre := ([] : List Ev)) (evs := evList y ++ tail)
          hformsZ (TCtl.init (M.code txt) c) c, ?_,
        fun j c₀ hs hj => hpre c j c₀ hs (crashPairs 0 (evList y ++ tail)) hj,
        fun j c₀ hs hj => hpre2 c j c₀ hs (crashPairs 0 (evList y ++ tail)) hj⟩,
      fun ht => absurd ht (by rw [F.outsideF c]; exact Bool.false_ne_true)⟩
    intro _ p hp hne
    obtain ⟨-, hpBeq⟩ := List.mem_filter.mp hp
    exact (hne (match_crash_eq_true_pg.mp hpBeq)).elim

end Gabbro.Core.Goal.M1.Session
