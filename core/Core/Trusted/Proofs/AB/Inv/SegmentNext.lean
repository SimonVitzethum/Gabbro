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


/-- A queued device write of `s` stands in the reading of one further step `r` after its device
    write with no drain of its word or crash or reset since, whenever it is still queued after `r`. -/
theorem segment_next {s : State} {evs : List Ev} {r : Step}
    (hseg : ∀ entry, entry ∈ s.devPending →
      ∃ w, evs[w]? = some (.devWrite (toHandle entry.2.1) entry.2.2) ∧
        entry.2.2.kind.writes = true ∧
        ∀ k, w < k → k < evs.length → evs[k]? ≠ some (.drainDev entry.2.2.loc) ∧
          evs[k]? ≠ some .crash ∧ (∀ d, evs[k]? ≠ some (.resetDev d)) ∧
          ∀ h' e' v, evs[k]? ≠ some (.drainDevTo h' e' v) ∨ ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2))
    (hdevw : ∀ c via ev, r = .devWrite c via ev → ev.kind = .write)
    (entry : Ctx × Cap × Event) (hmem : entry ∈ (r.apply s).devPending) :
    ∃ w, (evs ++ [readStep s evs r])[w]? = some (.devWrite (toHandle entry.2.1) entry.2.2) ∧
      entry.2.2.kind.writes = true ∧
      ∀ k, w < k → k < (evs ++ [readStep s evs r]).length →
        (evs ++ [readStep s evs r])[k]? ≠ some (.drainDev entry.2.2.loc) ∧
        (evs ++ [readStep s evs r])[k]? ≠ some .crash ∧
        (∀ d, (evs ++ [readStep s evs r])[k]? ≠ some (.resetDev d)) ∧
        ∀ h' e' v, (evs ++ [readStep s evs r])[k]? ≠ some (.drainDevTo h' e' v) ∨
          ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) := by
  have key : ∀ r' : Step,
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
            ¬(h' = toHandle entry.2.1 ∧ e'' = entry.2.2) := by
    intro r' hr hmems
    obtain ⟨w, hw, hwr, hseg'⟩ := hseg entry hmems
    exact (segment_extend hw hseg' ⟨fun hh => (hr _ hh).1 rfl, fun hh => (hr _ hh).2.1 rfl,
      fun d hh => (hr _ hh).2.2.1 d rfl,
      fun h' e'' v' => (hr _ rfl).2.2.2 h' e'' v'⟩).elim
      (fun w' hw' => ⟨w', hw'.1, hwr, hw'.2⟩)
  cases r with
  | devWrite c via ev =>
    simp only [Step.apply, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · refine ⟨evs.length, ?_, ?_, ?_⟩
      · show (evs ++ [readStep s evs (.devWrite c via ev)])[evs.length]? =
          some (.devWrite (toHandle via) ev)
        rw [get_snoc_eq]
        rfl
      · show ev.kind.writes = true
        rw [hdevw c via ev rfl]
        rfl
      · intro k hk1 hk2
        rw [length_snoc] at hk2
        exfalso
        omega
    · obtain ⟨w, hw, hwr, hseg'⟩ := hseg entry hmem
      have hc1 : readStep s evs (.devWrite c via ev) ≠ .drainDev entry.2.2.loc := by
        intro hh; simp only [readStep] at hh; cases hh
      have hc2 : readStep s evs (.devWrite c via ev) ≠ .crash := by
        intro hh; simp only [readStep] at hh; cases hh
      have hc3 : ∀ d, readStep s evs (.devWrite c via ev) ≠ .resetDev d := by
        intro d hh; simp only [readStep] at hh; cases hh
      have hc4 : ∀ h' e' v, readStep s evs (.devWrite c via ev) ≠ .drainDevTo h' e' v ∨
          ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) := by
        intro h' e' v'
        refine Or.inl (fun hh => ?_)
        simp only [readStep] at hh
        cases hh
      obtain ⟨w', hw', hseg''⟩ := segment_extend hw hseg' ⟨hc1, hc2, hc3, hc4⟩
      exact ⟨w', hw', hwr, hseg''⟩
  | drainDev l0 =>
    simp only [Step.apply, List.mem_filter] at hmem
    obtain ⟨w, hw, hwr, hseg'⟩ := hseg entry hmem.1
    have hloc : entry.2.2.loc ≠ l0 := decide_eq_true_iff.mp hmem.2
    have hc1 : readStep s evs (.drainDev l0) ≠ .drainDev entry.2.2.loc := by
      intro hh; simp only [readStep] at hh; exact hloc (Ev.drainDev.inj hh).symm
    have hc2 : readStep s evs (.drainDev l0) ≠ .crash := by
      intro hh; simp only [readStep] at hh; cases hh
    have hc3 : ∀ d, readStep s evs (.drainDev l0) ≠ .resetDev d := by
      intro d hh; simp only [readStep] at hh; cases hh
    have hc4 : ∀ h' e' v, readStep s evs (.drainDev l0) ≠ .drainDevTo h' e' v ∨
        ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) := by
      intro h' e' v'
      refine Or.inl (fun hh => ?_)
      simp only [readStep] at hh
      cases hh
    obtain ⟨w', hw', hseg''⟩ := segment_extend hw hseg' ⟨hc1, hc2, hc3, hc4⟩
    exact ⟨w', hw', hwr, hseg''⟩
  | drainDevTo c via ev v =>
    have htoinj : ∀ {a b : Cap}, toHandle a = toHandle b → a = b := by
      intro a b hh
      cases a
      cases b
      cases hh
      rfl
    simp only [Step.apply, List.mem_filter] at hmem
    obtain ⟨w, hw, hwr, hseg'⟩ := hseg entry hmem.1
    have hc1 : readStep s evs (.drainDevTo c via ev v) ≠ .drainDev entry.2.2.loc := by
      intro hh; simp only [readStep] at hh; cases hh
    have hc2 : readStep s evs (.drainDevTo c via ev v) ≠ .crash := by
      intro hh; simp only [readStep] at hh; cases hh
    have hc3 : ∀ d, readStep s evs (.drainDevTo c via ev v) ≠ .resetDev d := by
      intro d hh; simp only [readStep] at hh; cases hh
    have hc4 : ∀ h' e' v', readStep s evs (.drainDevTo c via ev v) ≠ .drainDevTo h' e' v' ∨
        ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) := by
      intro h' e' v'
      by_cases hh : h' = toHandle entry.2.1 ∧ e' = entry.2.2
      · refine Or.inl (fun heq => ?_)
        simp only [readStep] at heq
        injection heq with h1 h2 h3
        have hvia : entry.2.1 = via := htoinj (hh.1.symm.trans h1.symm)
        have heev : entry.2.2 = ev := hh.2.symm.trans h2.symm
        have hsame : ev.same ev = true := by
          cases ev <;> simp only [Event.same, Bool.and_eq_true, decide_eq_true_eq, and_self]
        have hb := hmem.2
        rw [decide_eq_true hvia, heev, hsame] at hb
        cases hb
      · exact Or.inr hh
    obtain ⟨w', hw', hseg''⟩ := segment_extend hw hseg' ⟨hc1, hc2, hc3, hc4⟩
    exact ⟨w', hw', hwr, hseg''⟩
  | crash =>
    simp only [Step.apply] at hmem
    cases hmem
  | resetDev d =>
    simp only [Step.apply] at hmem
    cases hmem
  | alloc a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    exact key (.alloc a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | free a1 a2 a3 a4 =>
    exact key (.free a1 a2 a3 a4) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | access a1 a2 a3 a4 a5 =>
    exact key (.access a1 a2 a3 a4 a5) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | send a1 a2 a3 a4 a5 =>
    exact key (.send a1 a2 a3 a4 a5) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | recv a1 a2 =>
    exact key (.recv a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | grant a1 a2 a3 a4 a5 =>
    exact key (.grant a1 a2 a3 a4 a5) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | quarantine a1 a2 a3 =>
    exact key (.quarantine a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | endCtx a1 a2 =>
    exact key (.endCtx a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | spawn a1 a2 a3 =>
    exact key (.spawn a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | join a1 a2 =>
    exact key (.join a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | switchDomain a1 a2 a3 =>
    exact key (.switchDomain a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | clockRead a1 a2 =>
    exact key (.clockRead a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | crypto a1 a2 a3 a4 a5 a6 =>
    exact key (.crypto a1 a2 a3 a4 a5 a6) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | wrap a1 a2 a3 =>
    exact key (.wrap a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | lockAcquire a1 a2 a3 =>
    exact key (.lockAcquire a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | lockRelease a1 a2 =>
    exact key (.lockRelease a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | ask a1 a2 =>
    exact key (.ask a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | ctEq a1 a2 a3 a4 =>
    exact key (.ctEq a1 a2 a3 a4) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | protect a1 a2 a3 =>
    exact key (.protect a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | fence a1 a2 =>
    exact key (.fence a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | revoke a1 a2 a3 =>
    exact key (.revoke a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | erase a1 a2 =>
    exact key (.erase a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | mark a1 a2 =>
    exact key (.mark a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | require a1 a2 =>
    exact key (.require a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | persist a1 a2 =>
    exact key (.persist a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | clause a1 a2 =>
    exact key (.clause a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | share a1 a2 a3 a4 =>
    exact key (.share a1 a2 a3 a4) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | fault a1 a2 =>
    exact key (.fault a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | lockWait a1 a2 =>
    exact key (.lockWait a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | tick a1 a2 a3 =>
    exact key (.tick a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply, State.charge] using hmem)
  | touch a1 a2 a3 =>
    exact key (.touch a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | spec a1 a2 a3 a4 a5 a6 a7 =>
    exact key (.spec a1 a2 a3 a4 a5 a6 a7) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply, State.charge] using hmem)
  | noise a1 a2 =>
    exact key (.noise a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | writeBack a1 =>
    exact key (.writeBack a1) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | glitch a1 a2 a3 a4 a5 =>
    exact key (.glitch a1 a2 a3 a4 a5) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | preempt a1 a2 a3 =>
    exact key (.preempt a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | allocFail a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    exact key (.allocFail a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | flushDev a1 a2 a3 =>
    exact key (.flushDev a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | undRead a1 =>
    exact key (.undRead a1) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | undWrite a1 a2 =>
    exact key (.undWrite a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | undReg a1 a2 a3 a4 a5 a6 =>
    exact key (.undReg a1 a2 a3 a4 a5 a6) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | copyOut a1 =>
    exact key (.copyOut a1) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | physObs a1 =>
    exact key (.physObs a1) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | restore a1 =>
    exact key (.restore a1) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | clockJump a1 a2 =>
    exact key (.clockJump a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | allocFresh a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    exact key (.allocFresh a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | crashWarm  =>
    exact key (.crashWarm) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | undRegRead a1 a2 a3 =>
    exact key (.undRegRead a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | aliasPage a1 a2 a3 =>
    exact key (.aliasPage a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | physObsCF a1 a2 a3 =>
    exact key (.physObsCF a1 a2 a3) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | hwFlip a1 a2 =>
    exact key (.hwFlip a1 a2) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | fork a1 =>
    exact key (.fork a1) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
  | glitchPc a1 a2 a3 a4 a5 a6 =>
    exact key (.glitchPc a1 a2 a3 a4 a5 a6) (fun e' heq => by
      subst heq; simp only [readStep]
      exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun d hh => by cases hh),
        (fun h' e'' v' => Or.inl (fun hh => by cases hh))⟩)
      (by simpa only [Step.apply] using hmem)
end Gabbro.Core.AB
