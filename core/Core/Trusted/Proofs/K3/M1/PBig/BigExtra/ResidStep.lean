module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ResidHist

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Event-boundary facts over runs at `p_big`: splitting a run at an event,
  the reachable invariant at every boundary, the reference state after an
  event prefix, and locating the event that emitted a given step of the
  emitted run.
-/

/-- An index below `n` reads the same entry of `l.take n` as of `l`. -/
theorem getElem?_take_of_ltR {α : Type} {l : List α} {n i : Nat} (h : i < n) :
    (l.take n)[i]? = l[i]? := by
  induction l generalizing n i with
  | nil => cases n <;> cases i <;> rfl
  | cons a l ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero i h).elim
    | succ n =>
      cases i with
      | zero => rfl
      | succ i => exact ih (by omega)

/-- Splitting a reaches-by run at an event. -/
theorem reachesBy_split {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {s : Sys} {es : List (Option Ev)} {u : Sys}
    (hr : ReachesBy step s es u) :
    ∀ {t : Nat}, t < es.length →
    ∃ (u_b u_m : Sys) (e : Option Ev), es[t]? = some e ∧
      ReachesBy step s (es.take t) u_b ∧ step u_b e u_m ∧
      ReachesBy step u_m (es.drop (t + 1)) u := by
  induction hr with
  | refl s =>
    intro t ht
    simp only [List.length_nil] at ht
    omega
  | cons e hstep hr' ih =>
    rename_i mid
    intro t ht
    cases t with
    | zero =>
      exact ⟨_, _, e, by simp only [List.getElem?_cons_zero], ReachesBy.refl s, hstep, hr'⟩
    | succ t' =>
      obtain ⟨u_b, u_m, e', he', h1, h2, h3⟩ := ih (t := t') (by
        simp only [List.length_cons] at ht
        omega)
      refine ⟨u_b, u_m, e', ?_, ?_, h2, ?_⟩
      · simp only [List.getElem?_cons_succ]
        exact he'
      · simp only [List.take_succ_cons]
        exact ReachesBy.cons e hstep h1
      · exact h3

/-- The reachable invariant holds at the end of a run. -/
theorem pBigInvR_reaches {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {s : CSys} {es : List (Option CEv)} {u : CSys} (hs : PBigInvR s)
    (hr : ReachesBy (M.step p_big h) s es u) : PBigInvR u := by
  induction hr with
  | refl s =>
    intro hs
    exact hs
  | cons e hstep hr' ih =>
    intro hs
    exact ih (cstep_pBigInvR hM hc hf hpw hs hstep).1

/-- The reference state after a run is the start reference state after the
    emitted steps. -/
theorem pBig_ref_after_emitted {M : CodeModel} {h : Hw}
    {s : CSys} {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_big h) s es u) :
    u.ref = s.ref.after (emitted CEv.emit es) := by
  induction hr with
  | refl s => rfl
  | cons e hstep hr' ih =>
    have h1 := pBig_ref_after_emit hstep
    rw [ih, h1, ← pBig_after_append]
    simp only [emitted, List.flatMap_cons]

/-- Locating the event that emitted a step of the emitted run. -/
theorem pBig_step_eventR {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {s : CSys} {es : List (Option CEv)} {u : CSys} (hs : PBigInvR s)
    (hr : ReachesBy (M.step p_big h) s es u) {k : Nat} {st : Step}
    (hk : (emitted CEv.emit es)[k]? = some st) :
    ∃ (t : Nat) (u_b u_m : CSys) (e : Option CEv) (off : Nat),
      es[t]? = some e ∧ ReachesBy (M.step p_big h) s (es.take t) u_b ∧
      PBigInvR u_b ∧ M.step p_big h u_b e u_m ∧
      (CEv.emit e)[off]? = some st ∧
      (emitted CEv.emit (es.take t)).length ≤ k ∧
      k < (emitted CEv.emit (es.take (t + 1))).length ∧
      k = (emitted CEv.emit (es.take t)).length + off := by
  induction hr with
  | refl s =>
    simp only [emitted, List.flatMap_nil, List.getElem?_nil] at hk
    cases hk
  | cons e hstep hr' ih =>
    have hmid := (cstep_pBigInvR hM hc hf hpw hs hstep).1
    by_cases hk1 : k < (CEv.emit e).length
    · refine ⟨0, s, mid, e, k, by simp only [List.getElem?_cons_zero], ReachesBy.refl s, hs,
        hstep, ?_, Nat.zero_le _, ?_, by simp⟩
      · have hk2 : (CEv.emit e ++ emitted CEv.emit _)[k]? = some st := by
          simpa only [emitted, List.flatMap_cons] using hk
        rwa [List.getElem?_append_left hk1] at hk2
      · have hlen : (emitted CEv.emit (List.take 1 (e :: _))).length =
            (CEv.emit e).length := by
          simp only [List.take_succ_cons, List.take_zero, emitted, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.length_append]
        omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = (CEv.emit e).length + k' := ⟨k - (CEv.emit e).length, by omega⟩
      have hk' : (emitted CEv.emit _)[k']? = some st := by
        have hk2 : (CEv.emit e ++ emitted CEv.emit _)[(CEv.emit e).length + k']? = some st := by
          simpa only [emitted, List.flatMap_cons] using hk
        rwa [List.getElem?_append_right (by omega)] at hk2
      obtain ⟨t, u_b, u_m, e', off, he', h1, h2, h3, h4, h5, h6, h7⟩ := ih hmid hk'
      refine ⟨t + 1, u_b, u_m, e', off, ?_, ?_, h2, h3, h4, ?_, ?_, ?_⟩
      · simp only [List.getElem?_cons_succ]
        exact he'
      · simp only [List.take_succ_cons]
        exact ReachesBy.cons e hstep h1
      · have hlen : (emitted CEv.emit (List.take (t + 1) (e :: _))).length =
            (CEv.emit e).length + (emitted CEv.emit (List.take t _)).length := by
          simp only [List.take_succ_cons, emitted, List.flatMap_cons, List.length_append]
        omega
      · have hlen : (emitted CEv.emit (List.take (t + 1 + 1) (e :: _))).length =
            (CEv.emit e).length + (emitted CEv.emit (List.take (t + 1) _)).length := by
          simp only [List.take_succ_cons, emitted, List.flatMap_cons, List.length_append]
        omega
      · have hlen : (emitted CEv.emit (List.take (t + 1) (e :: _))).length =
            (CEv.emit e).length + (emitted CEv.emit (List.take t _)).length := by
          simp only [List.take_succ_cons, emitted, List.flatMap_cons, List.length_append]
        omega

end Gabbro.Core.Goal.M1
