module

public import Core.Trusted.Proofs.K3.B.PortableBSim
public import Core.Trusted.Proofs.K3.BP.DetB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Prefix infrastructure for appending events to an execution of `p0` over machine B
  (assignment K3-PG): the event list of an execution, agreement of program order, hand-overs
  and happens-before on a prefix, well-formedness, runtime and multi-copy atomicity of an
  execution from a list of classified events, and the crash thread of a context other than `0`.
-/

/-- The event list of an execution: its events below `size` in index order. -/
def evList (y : Execution) : List Ev := (List.range y.size).filterMap y.event

/-- A range filtered by an everywhere-defined option function has the range length. -/
theorem filterMap_range_length {n : Nat} {f : Nat → Option Ev}
    (hf : ∀ i, i < n → ∃ e, f i = some e) :
    ((List.range n).filterMap f).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append]
    have hih := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfn := hf n (Nat.lt_succ_self n)
    cases hfn' : f n with
    | none =>
      obtain ⟨e, he⟩ := hfn
      rw [hfn'] at he
      cases he
    | some e =>
      have hsing : ([n].filterMap f) = [e] := by
        simp only [List.filterMap_cons, List.filterMap_nil, hfn', Option.elim_some]
      rw [hsing, List.length_append, hih]
      simp only [List.length_singleton]

/-- The `i`-th entry of a range filtered by an everywhere-defined option function is the
    function's value at `i`. -/
theorem filterMap_range_getElem {f : Nat → Option Ev} :
    ∀ {n i : Nat}, (∀ j, j < n → ∃ e, f j = some e) → i < n →
      ∃ e, f i = some e ∧ ((List.range n).filterMap f)[i]? = some e := by
  intro n
  induction n with
  | zero =>
    intro i _ hi
    omega
  | succ n ih =>
    intro i hf hi
    have hlen : ((List.range n).filterMap f).length = n :=
      filterMap_range_length (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    rw [List.range_succ, List.filterMap_append]
    by_cases hin : i < n
    · obtain ⟨e, he, hi'⟩ := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) hin
      exact ⟨e, he, by rw [List.getElem?_append_left (by omega)]; exact hi'⟩
    · have hi'' : n = i := by omega
      subst hi''
      obtain ⟨e, he⟩ := hf n (Nat.lt_succ_self n)
      refine ⟨e, he, ?_⟩
      rw [List.getElem?_append_right (by omega)]
      have hsub : n - ((List.range n).filterMap f).length = 0 := by omega
      rw [hsub]
      simp only [List.filterMap_cons, List.filterMap_nil, he, Option.elim_some,
        List.getElem?_cons_zero]

/-- The `i`-th event of the event list of a well-formed execution is its event at `i`. -/
theorem getElem_evList {y : Execution} (hWF : y.WellFormed) {i : Nat} (hi : i < y.size) :
    ∃ e, y.event i = some e ∧ (evList y)[i]? = some e := by
  have hall : ∀ j, j < y.size → ∃ e, y.event j = some e := fun j hj => by
    have h := hWF.domain j
    cases he : y.event j with
    | none =>
      simp only [he, Option.isSome_none, Bool.false_eq_true, false_iff] at h
      exact absurd hj h
    | some e => exact ⟨e, rfl⟩
  exact filterMap_range_getElem hall hi

/-- The event list of a well-formed execution has its size. -/
theorem length_evList {y : Execution} (hWF : y.WellFormed) :
    (evList y).length = y.size := by
  apply filterMap_range_length
  intro i hi
  have h := hWF.domain i
  cases he : y.event i with
  | none =>
    simp only [he, Option.isSome_none, Bool.false_eq_true, false_iff] at h
    exact absurd hi h
  | some e => exact ⟨e, rfl⟩

/-- Every event of the event list of a well-formed execution is an event of the execution. -/
theorem mem_evList {y : Execution} (hWF : y.WellFormed) {e : Ev} (he : e ∈ evList y) :
    ∃ i, i < y.size ∧ y.event i = some e := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hil : i < (evList y).length := (List.getElem_of_getElem? hi).1
  rw [length_evList hWF] at hil
  obtain ⟨e', he', hi'⟩ := getElem_evList hWF hil
  have hEq : e' = e := Option.some.inj (hi'.symm.trans hi)
  exact ⟨i, hil, hEq ▸ he'⟩

/-- Appending events to the event list of an execution keeps its events on the prefix. -/
theorem ofList_append_event {y : Execution} (hWF : y.WellFormed) (tail : List Ev)
    {i : Nat} (hi : i < y.size) :
    (Execution.ofList (evList y ++ tail) (M0.initDom p0) none).event i = y.event i := by
  obtain ⟨e, he, hi'⟩ := getElem_evList hWF hi
  rw [he, ofList_event, List.getElem?_append_left (by
    rw [length_evList hWF]; exact hi)]
  exact hi'

/-- The size of an execution built by appending to the event list. -/
theorem ofList_append_size {y : Execution} (hWF : y.WellFormed) (tail : List Ev) :
    (Execution.ofList (evList y ++ tail) (M0.initDom p0) none).size =
      y.size + tail.length := by
  rw [ofList_size, List.length_append, length_evList hWF]

/-- Happens-before to a later crash in a list execution, by the canonical handoff. -/
theorem hb_crash_left_pg {L : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)} {a b : Nat}
    (hlt : a < b) (ha : L[a]? = some .crash) (hb : ∃ e, L[b]? = some e) :
    Hb (Execution.ofList L dom dur) a b :=
  Hb.sw (Or.inr (Or.inl ⟨hlt, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨ha, hb⟩)))))))⟩))

/-- Happens-before from a crash in a list execution, by the canonical handoff. -/
theorem hb_crash_right_pg {L : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)} {a b : Nat}
    (hlt : a < b) (ha : ∃ e, L[a]? = some e) (hb : L[b]? = some .crash) :
    Hb (Execution.ofList L dom dur) a b :=
  Hb.sw (Or.inr (Or.inl ⟨hlt, Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩)))⟩))

/-- Program order agrees on a prefix between an execution and its event-list append. -/
theorem po_append_iff {y : Execution} (hWF : y.WellFormed) (tail : List Ev)
    {i j : Nat} (hi : i < y.size) (hj : j < y.size) :
    (Execution.ofList (evList y ++ tail) (M0.initDom p0) none).po i j ↔ y.po i j := by
  constructor
  · intro hpo
    rw [ofList_po] at hpo
    obtain ⟨hlt, a, b, ha, hb, hctx, hfa, hfb⟩ := hpo
    have hlen : (evList y).length = y.size := length_evList hWF
    have hae : (evList y)[i]? = some a := by
      rw [← List.getElem?_append_left (l₂ := tail) (by omega : i < (evList y).length)]
      exact ha
    have hbe : (evList y)[j]? = some b := by
      rw [← List.getElem?_append_left (l₂ := tail) (by omega : j < (evList y).length)]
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
    · have hevi := ofList_append_event hWF tail hi
      rw [ofList_event] at hevi
      rw [hevi]
      exact ha
    · have hevj := ofList_append_event hWF tail hj
      rw [ofList_event] at hevj
      rw [hevj]
      exact hb

/-- The canonical hand-overs at two prefix indices depend only on the prefix events. -/
theorem canonical_append_iff {y : Execution} (hWF : y.WellFormed) (tail : List Ev)
    {i j : Nat} (hi : i < y.size) (hj : j < y.size) :
    canonicalHandoff (Execution.ofList (evList y ++ tail) (M0.initDom p0) none).event i j ↔
      canonicalHandoff y.event i j := by
  have hev : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) (M0.initDom p0) none).event k = y.event k :=
    fun k hk => ofList_append_event hWF tail hk
  unfold canonicalHandoff
  constructor
  · rintro ⟨hlt, h⟩
    refine ⟨hlt, ?_⟩
    rcases h with ⟨c, c', l, rank, h1, h2, h3⟩ | ⟨c, c', p, h1, h2⟩ | ⟨c, d, hh, a, shp, e, h1, h2, h3⟩ | ⟨⟨e, h1⟩, h2⟩ | ⟨c, d, hh, shp, e, h1, h2, h3⟩ | ⟨c, hh, d, sz, a, shf, c2, b, s, g, o, l, k, p, du, ly, h1, hai, hex, sha, h2, h5, h6⟩ | ⟨c, q, m, h1, h2, h3⟩ | ⟨h1, e, h2⟩ | ⟨c, c', l, h1, h2⟩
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
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hh, d, sz, a, shf, c2, b, s, g, o, l, k, p, du, ly, ?_, ?_, ?_, sha, ?_, ?_, ?_⟩)))))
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
    rcases h with ⟨c, c', l, rank, h1, h2, h3⟩ | ⟨c, c', p, h1, h2⟩ | ⟨c, d, hh, a, shp, e, h1, h2, h3⟩ | ⟨⟨e, h1⟩, h2⟩ | ⟨c, d, hh, shp, e, h1, h2, h3⟩ | ⟨c, hh, d, sz, a, shf, c2, b, s, g, o, l, k, p, du, ly, h1, hai, hex, sha, h2, h5, h6⟩ | ⟨c, q, m, h1, h2, h3⟩ | ⟨h1, e, h2⟩ | ⟨c, c', l, h1, h2⟩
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
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hh, d, sz, a, shf, c2, b, s, g, o, l, k, p, du, ly, ?_, ?_, ?_, sha, ?_, ?_, ?_⟩)))))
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

end Gabbro.Core.Goal
