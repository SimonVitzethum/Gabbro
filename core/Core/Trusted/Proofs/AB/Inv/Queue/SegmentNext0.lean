module

public import Core.Trusted.Proofs.AB.Inv.VisStep
public import Core.Trusted.Proofs.AB.Inv.SegmentNextA

/-
  A queued device write stands in the reading after its device write with no drain of its word or
  crash or reset since (`segment_next`), over one step of A (`segment_extend` is the appending step).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic



/-- The queued entry survives a step whose reading event neither drains its word nor names it. -/
theorem segment_next_key {s : State} {evs : List Ev} {entry : Ctx × Cap × Event}
    (hseg : ∀ entry, entry ∈ s.devPending →
      ∃ w, evs[w]? = some (.devWrite (toHandle entry.2.1) entry.2.2) ∧
        entry.2.2.kind.writes = true ∧
        ∀ k, w < k → k < evs.length → evs[k]? ≠ some (.drainDev entry.2.2.loc) ∧
          evs[k]? ≠ some .crash ∧ (∀ d, evs[k]? ≠ some (.resetDev d)) ∧
          ∀ h' e' v, evs[k]? ≠ some (.drainDevTo h' e' v) ∨
            ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) ∨
            identAlive (fun j => evs[j]?) entry.2.2.loc (toHandle entry.2.1) entry.2.2 w
              (k + 1) = true) :
    ∀ r' : Step,
    (∀ e' : Ev, readStep s evs r' = e' → e' ≠ .drainDev entry.2.2.loc ∧ e' ≠ .crash ∧
      (∀ d, e' ≠ .resetDev d) ∧
      ∀ h' e'' v, e' ≠ .drainDevTo h' e'' v ∨ ¬(h' = toHandle entry.2.1 ∧ e'' = entry.2.2)) →
    entry ∈ s.devPending →
    ∃ w, (evs ++ [readStep s evs r'])[w]? = some (.devWrite (toHandle entry.2.1) entry.2.2) ∧
      entry.2.2.kind.writes = true ∧
      ∀ k, w < k → k < (evs ++ [readStep s evs r']).length →
        (evs ++ [readStep s evs r'])[k]? ≠ some (.drainDev entry.2.2.loc) ∧
        (evs ++ [readStep s evs r'])[k]? ≠ some .crash ∧
        (∀ d, (evs ++ [readStep s evs r'])[k]? ≠ some (.resetDev d)) ∧
        ∀ h' e'' v, (evs ++ [readStep s evs r'])[k]? ≠ some (.drainDevTo h' e'' v) ∨
          ¬(h' = toHandle entry.2.1 ∧ e'' = entry.2.2) ∨
          identAlive (fun j => (evs ++ [readStep s evs r'])[j]?) entry.2.2.loc
            (toHandle entry.2.1) entry.2.2 w (k + 1) = true := by
  intro r' hr hmems
  obtain ⟨w, hw, hwr, hseg'⟩ := hseg entry hmems
  exact (segment_extend hw hseg' ⟨fun hh => (hr _ hh).1 rfl, fun hh => (hr _ hh).2.1 rfl,
    fun d hh => (hr _ hh).2.2.1 d rfl,
    fun h' e'' v' => ((hr _ rfl).2.2.2 h' e'' v').elim Or.inl (fun h => Or.inr (Or.inl h))⟩).elim
    (fun w' hw' => ⟨w', hw'.1, hwr, hw'.2⟩)

/-- A landed drain naming another entry, or the entry itself when an older identical entry
    stands queued, keeps the queued device write standing in the reading. -/
theorem segment_next_drainDevTo {s : State} {evs : List Ev} {entry : Ctx × Cap × Event}
    {c : Ctx} {via : Cap} {ev : Event} {v : Nat}
    (hv : VisInv (Step.apply s (.drainDevTo c via ev v))
      (evs ++ [readStep s evs (.drainDevTo c via ev v)]))
    (hseg : ∀ entry, entry ∈ s.devPending →
      ∃ w, evs[w]? = some (.devWrite (toHandle entry.2.1) entry.2.2) ∧
        entry.2.2.kind.writes = true ∧
        ∀ k, w < k → k < evs.length → evs[k]? ≠ some (.drainDev entry.2.2.loc) ∧
          evs[k]? ≠ some .crash ∧ (∀ d, evs[k]? ≠ some (.resetDev d)) ∧
          ∀ h' e' v, evs[k]? ≠ some (.drainDevTo h' e' v) ∨
            ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) ∨
            identAlive (fun j => evs[j]?) entry.2.2.loc (toHandle entry.2.1) entry.2.2 w
              (k + 1) = true)
    (hmem : entry ∈ (Step.apply s (.drainDevTo c via ev v)).devPending) :
    ∃ w, (evs ++ [readStep s evs (.drainDevTo c via ev v)])[w]? =
        some (.devWrite (toHandle entry.2.1) entry.2.2) ∧
      entry.2.2.kind.writes = true ∧
      ∀ k, w < k → k < (evs ++ [readStep s evs (.drainDevTo c via ev v)]).length →
        (evs ++ [readStep s evs (.drainDevTo c via ev v)])[k]? ≠ some (.drainDev entry.2.2.loc) ∧
        (evs ++ [readStep s evs (.drainDevTo c via ev v)])[k]? ≠ some .crash ∧
        (∀ d, (evs ++ [readStep s evs (.drainDevTo c via ev v)])[k]? ≠ some (.resetDev d)) ∧
        ∀ h' e' v2, (evs ++ [readStep s evs (.drainDevTo c via ev v)])[k]? ≠
          some (.drainDevTo h' e' v2) ∨
          ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) ∨
          identAlive (fun j => (evs ++ [readStep s evs (.drainDevTo c via ev v)])[j]?)
            entry.2.2.loc (toHandle entry.2.1) entry.2.2 w (k + 1) = true := by
  have htoinj : ∀ {a b : Cap}, toHandle a = toHandle b → a = b := by
    intro a b hh
    cases a
    cases b
    cases hh
    rfl
  simp only [Step.apply] at hmem
  by_cases hnm : entry.2.1 = via ∧ entry.2.2 = ev
  · have hqmem : (entry.2.1, entry.2.2) ∈
        queueOf (evs ++ [readStep s evs (.drainDevTo c via ev v)]) := by
      rw [← hv.queue]
      exact List.mem_map.mpr ⟨entry, hmem, rfl⟩
    simp only [readStep] at hqmem
    unfold queueOf at hqmem
    obtain ⟨w', hw'mem, hqw⟩ := List.mem_filterMap.mp hqmem
    have hw'lt : w' < evs.length + 1 := by
      have h1 := List.mem_range.mp (List.mem_reverse.mp hw'mem)
      rwa [length_snoc] at h1
    cases hev' : (evs ++ [Ev.drainDevTo (toHandle via) ev v])[w']? with
    | none =>
      rw [hev'] at hqw
      try dsimp only at hqw
      cases hqw
    | some y =>
      cases y with
      | devWrite h' e' =>
        rw [hev'] at hqw
        try dsimp only at hqw
        by_cases hcond : (e'.kind.writes &&
            ((List.range (evs ++ [Ev.drainDevTo (toHandle via) ev v]).length).all fun k =>
              !(decide (w' < k) &&
                consumesEntryAt (evs ++ [Ev.drainDevTo (toHandle via) ev v]) h' e' w' k))) = true
        · rw [if_pos hcond] at hqw
          have hqeq : (capOfHandle h', e') = (entry.2.1, entry.2.2) := Option.some.inj hqw
          have hq1 : capOfHandle h' = entry.2.1 := congrArg Prod.fst hqeq
          have hq2 : e' = entry.2.2 := congrArg Prod.snd hqeq
          have hh' : h' = toHandle entry.2.1 := by
            have h1 : toHandle (capOfHandle h') = toHandle entry.2.1 := congrArg toHandle hq1
            rw [toHandle_capOfHandle] at h1
            exact h1
          subst hh'
          subst hq2
          rw [Bool.and_eq_true] at hcond
          have hall := hcond.2
          refine ⟨w', hev', hcond.1, ?_⟩
          intro k hk1 hk2
          rw [length_snoc] at hk2
          have hallk : consumesEntryAt (evs ++ [Ev.drainDevTo (toHandle via) ev v])
              (toHandle entry.2.1) entry.2.2 w' k = false := by
            have hterm := List.all_eq_true.mp hall k
              (List.mem_range.mpr (by rw [length_snoc]; exact hk2))
            simp only [decide_eq_true hk1, Bool.true_and, Bool.not_eq_true'] at hterm
            exact hterm
          have halivek : identAlive (fun j => (evs ++ [Ev.drainDevTo (toHandle via) ev v])[j]?)
              entry.2.2.loc (toHandle entry.2.1) entry.2.2 w' (k + 1) = true := by
            unfold consumesEntryAt at hallk
            cases hb : identAlive (fun j => (evs ++ [Ev.drainDevTo (toHandle via) ev v])[j]?)
                entry.2.2.loc (toHandle entry.2.1) entry.2.2 w' (k + 1) with
            | false =>
              rw [hb] at hallk
              simp only [Bool.not_false, reduceCtorEq] at hallk
            | true => rfl
          have hfalse : ∀ {e0 : Ev}, (fun j => (evs ++ [Ev.drainDevTo (toHandle via) ev v])[j]?) k =
              some e0 → (e0 = .drainDev entry.2.2.loc ∨ e0 = .crash ∨ ∃ d, e0 = .resetDev d) →
              identAlive (fun j => (evs ++ [Ev.drainDevTo (toHandle via) ev v])[j]?)
                entry.2.2.loc (toHandle entry.2.1) entry.2.2 w' (k + 1) = false := by
            intro e0 hevk hbad
            unfold identAlive
            rw [identState_succ]
            rcases hbad with rfl | rfl | ⟨d, rfl⟩ <;>
              simp only [identStep, hevk, eq_self_iff_true, ite_true]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro hev
            have hbad : identAlive (fun j => (evs ++ [Ev.drainDevTo (toHandle via) ev v])[j]?)
                entry.2.2.loc (toHandle entry.2.1) entry.2.2 w' (k + 1) = false :=
              hfalse (e0 := .drainDev entry.2.2.loc) hev (Or.inl rfl)
            rw [hbad] at halivek
            cases halivek
          · intro hev
            have hbad : identAlive (fun j => (evs ++ [Ev.drainDevTo (toHandle via) ev v])[j]?)
                entry.2.2.loc (toHandle entry.2.1) entry.2.2 w' (k + 1) = false :=
              hfalse (e0 := .crash) hev (Or.inr (Or.inl rfl))
            rw [hbad] at halivek
            cases halivek
          · intro d hev
            have hbad : identAlive (fun j => (evs ++ [Ev.drainDevTo (toHandle via) ev v])[j]?)
                entry.2.2.loc (toHandle entry.2.1) entry.2.2 w' (k + 1) = false :=
              hfalse (e0 := .resetDev d) hev (Or.inr (Or.inr ⟨d, rfl⟩))
            rw [hbad] at halivek
            cases halivek
          · intro h'' e'' v''
            by_cases hnm2 : (h'' = toHandle entry.2.1 ∧ e'' = entry.2.2)
            · exact Or.inr (Or.inr halivek)
            · exact Or.inr (Or.inl hnm2)
        · rw [if_neg hcond] at hqw
          cases hqw
      | _ =>
        rw [hev'] at hqw
        try dsimp only at hqw
        cases hqw
  · have hmems : entry ∈ s.devPending := by
      have h1 : entry ∈ s.devPending.reverse.eraseP
          (fun p => decide (p.2.1 = via) && p.2.2.same ev) := List.mem_reverse.mp hmem
      have h2 : entry ∈ s.devPending.reverse := List.mem_of_mem_eraseP h1
      exact List.mem_reverse.mp h2
    obtain ⟨w, hw, hwr, hseg'⟩ := hseg entry hmems
    have hc1 : readStep s evs (.drainDevTo c via ev v) ≠ .drainDev entry.2.2.loc := by
      intro hh; simp only [readStep] at hh; cases hh
    have hc2 : readStep s evs (.drainDevTo c via ev v) ≠ .crash := by
      intro hh; simp only [readStep] at hh; cases hh
    have hc3 : ∀ d, readStep s evs (.drainDevTo c via ev v) ≠ .resetDev d := by
      intro d hh; simp only [readStep] at hh; cases hh
    have hc4 : ∀ h' e' v', readStep s evs (.drainDevTo c via ev v) ≠ .drainDevTo h' e' v' ∨
        ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) ∨
        identAlive (fun j => (evs ++ [readStep s evs (.drainDevTo c via ev v)])[j]?)
          entry.2.2.loc (toHandle entry.2.1) entry.2.2 w (evs.length + 1) = true := by
      intro h' e' v'
      by_cases hnm2 : (h' = toHandle entry.2.1 ∧ e' = entry.2.2)
      · refine Or.inl (fun hh => ?_)
        simp only [readStep] at hh
        injection hh with hh1 hh2 _
        exact hnm ⟨(htoinj (hh1.trans hnm2.1)).symm, hnm2.2.symm.trans hh2.symm⟩
      · exact Or.inr (Or.inl hnm2)
    obtain ⟨w', hw', hseg''⟩ := segment_extend hw hseg' ⟨hc1, hc2, hc3, hc4⟩
    exact ⟨w', hw', hwr, hseg''⟩

end Gabbro.Core.AB
