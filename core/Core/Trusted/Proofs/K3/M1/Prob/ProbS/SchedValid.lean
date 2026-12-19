module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.SchedStep

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Reached histories and validity of the schedule adversary for `p_ends` on S (assignment
  K3-W9): every reached history keeps the invariant, mentions only the schedule's own steps,
  and the schedule is a valid adversary.
-/

/-- An event of a trace of a history whose choices are all schedule steps is itself a
    schedule step form. -/
theorem traceOf_allowed {os : S.Os} {h : List S.SChoice}
    (hallowed : ∀ ch ∈ h, ch.1 = none ∨
      (∃ k rip, ch.1 = some (.exec k rip)) ∨
      (∃ k n args r ps, ch.1 = some (.call k n args r ps)) ∨
      ch.1 = some (.wait 0) ∨ (∃ n, ch.1 = some (.offer 0 n)))
    {i : Nat} {s : S.SState} {e : S.SEv} (hi : (S.traceOf os h)[i]? = some (s, e)) :
    (∃ k rip, e = .exec k rip) ∨ (∃ k n args r ps, e = .call k n args r ps) ∨
      e = .wait 0 ∨ (∃ n, e = .offer 0 n) := by
  have hmem : (s, e) ∈ S.traceOf os h := List.mem_iff_getElem?.2 ⟨i, hi⟩
  obtain ⟨j, hjrange, hj⟩ := List.mem_filterMap.mp hmem
  have hjlt : j < h.length := List.mem_range.mp hjrange
  have hch : h[j]? = some (h[j]'hjlt) := List.getElem?_eq_getElem hjlt
  have hmemch : h[j]'hjlt ∈ h := List.getElem_mem hjlt
  rw [hch] at hj
  simp only [Option.bind_some] at hj
  cases h1 : (h[j]'hjlt).1 with
  | none =>
      simp only [h1, Option.map_none] at hj
      cases hj
  | some e0 =>
      simp only [h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨-, rfl⟩ := hj
      rcases hallowed _ hmemch with h2 | h2 | h2 | h2 | h2
      · rw [h1] at h2
        cases h2
      · obtain ⟨k, rip, hk⟩ := h2
        rw [h1] at hk
        simp only [Option.some.injEq] at hk
        exact Or.inl ⟨k, rip, hk⟩
      · obtain ⟨k, n, args, r, ps, hk⟩ := h2
        rw [h1] at hk
        simp only [Option.some.injEq] at hk
        exact Or.inr (Or.inl ⟨k, n, args, r, ps, hk⟩)
      · rw [h1] at h2
        simp only [Option.some.injEq] at h2
        exact Or.inr (Or.inr (Or.inl h2))
      · obtain ⟨n, hk⟩ := h2
        rw [h1] at hk
        simp only [Option.some.injEq] at hk
        exact Or.inr (Or.inr (Or.inr ⟨n, hk⟩))

/-- Every history the schedule reaches for `p_ends` keeps the invariant and mentions only
    its own steps. -/
theorem sched_reached_ends {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) (privA : Nat) (hprivA : privA < 2 ^ 64) :
    ∀ {h : List S.SChoice},
      S.ReachedSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h →
      endsInv (S.lastS os h) ∧ ∀ ch ∈ h, ch.1 = none ∨
        (∃ k rip, ch.1 = some (.exec k rip)) ∨
        (∃ k n args r ps, ch.1 = some (.call k n args r ps)) ∨
        ch.1 = some (.wait 0) ∨ (∃ n, ch.1 = some (.offer 0 n)) := by
  intro h hreach
  induction hreach with
  | nil =>
      exact ⟨endsInv_start os, fun ch hch => by cases hch⟩
  | step d hd hreach ih =>
      rename_i h
      obtain ⟨ihinv, ihallowed⟩ := ih
      have hstep := sched_pick_step hE hf ht hos hhw privA hprivA ihinv d hd
      have hlast : S.lastS os (h ++ [S.pickSF (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 privA) h d]) =
          (S.pickSF (M.simage p_ends) os hw
            (schedPick (M.simage p_ends) os hw hos 999 privA) h d).2 := by
        simp only [S.lastS, List.getLast?_append, List.getLast?_singleton, Option.map_some,
          Option.getD_some] <;> rfl
      have hnext : endsInv (S.lastS os (h ++ [S.pickSF (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 privA) h d])) := by
        rw [hlast]
        rcases hstep with ⟨-, hstate⟩ | ⟨e, -, hstep', -⟩
        · rw [hstate]
          exact ihinv
        · exact endsInv_step hE hf ht hos0 hhw ihinv hstep'
      refine ⟨hnext, fun ch hch => ?_⟩
      rw [List.mem_append] at hch
      rcases hch with hch | hch
      · exact ihallowed ch hch
      · simp only [List.mem_singleton] at hch
        subst hch
        rcases hstep with ⟨h1, -⟩ | ⟨e, h1, -, hform⟩
        · exact Or.inl h1
        · rcases hform with ⟨k, rip, rfl⟩ | ⟨k, n, args, r, ps, rfl⟩ | rfl | ⟨n, rfl⟩
          · exact Or.inr (Or.inl ⟨k, rip, h1⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨k, n, args, r, ps, h1⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n, h1⟩)))

/-- The schedule is a valid adversary for `p_ends` on S. -/
theorem sched_valid_ends {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) (privA : Nat) (hprivA : privA < 2 ^ 64) :
    S.ValidSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) := by
  refine ⟨fun h hreach => ?_, fun h d hreach hd => ?_⟩
  · obtain ⟨-, hallowed⟩ := sched_reached_ends hE hf ht hos hos0 hhw privA hprivA hreach
    refine ⟨fun i s party a v hi => ?_, fun i s party a hi => ?_⟩
    · have hform := traceOf_allowed hallowed hi
      rcases hform with ⟨k, rip, h1⟩ | ⟨k, n, args, r, ps, h1⟩ | h1 | ⟨n, h1⟩ <;> cases h1
    · have hform := traceOf_allowed hallowed hi
      rcases hform with ⟨k, rip, h1⟩ | ⟨k, n, args, r, ps, h1⟩ | h1 | ⟨n, h1⟩ <;> cases h1
  · obtain ⟨hinv, -⟩ := sched_reached_ends hE hf ht hos hos0 hhw privA hprivA hreach
    have hstep := sched_pick_step hE hf ht hos hhw privA hprivA hinv d hd
    rcases hstep with hcase | ⟨e, h1, h2, -⟩
    · exact Or.inl hcase
    · exact Or.inr ⟨e, h1, h2⟩

end Gabbro.Core.Goal.M1
