module

public import Core.Trusted.Proofs.AB.Agree.Labels

/-
  A and B agree on order obligations and on the shrinking of rights: a point A finds marked was marked by an
  earlier step, whose mark is handed to the requirement in the reading; and a handle a context of A protects
  is one it holds, as B reads holding, with the rights shrinking.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A marked point of A was marked by an earlier step, with no crash since (a crash forgets every point). -/
theorem marked_from (s₀ : State) (hs₀ : s₀.marked = []) (run : Run) :
    ∀ n, n ≤ run.length → ∀ p, p ∈ (s₀.after (run.take n)).marked → ∃ j c, j < n ∧ run[j]? = some (.mark c p) ∧
      ∀ k, j < k → k < n → run[k]? ≠ some .crash := by
  intro n
  induction n with
  | zero =>
    intro _ p hp
    change p ∈ s₀.marked at hp
    rw [hs₀] at hp
    cases hp
  | succ n ih =>
    intro hn p hp
    rw [after_succ _ run (by omega)] at hp
    have hget : run[n]? = some run[n] := List.getElem?_eq_getElem (by omega)
    revert hp hget
    generalize run[n] = r
    intro hp hget
    cases r with
    | mark c q =>
      rcases List.mem_append.mp hp with h | h
      · obtain ⟨j, c', hj, hm, hnc⟩ := ih (by omega) p h
        refine ⟨j, c', by omega, hm, fun k h1 h2 hk => ?_⟩
        by_cases hkn : k = n
        · subst hkn
          rw [hget] at hk
          cases hk
        · exact hnc k h1 (by omega) hk
      · have : p = q := List.mem_singleton.mp h
        subst this
        exact ⟨n, c, by omega, hget, fun k h1 h2 => absurd h2 (by omega)⟩
    | crash =>
      change p ∈ ([] : List Nat) at hp
      cases hp
    | _ =>
      obtain ⟨j, c', hj, hm, hnc⟩ := ih (by omega) p hp
      refine ⟨j, c', by omega, hm, fun k h1 h2 hk => ?_⟩
      by_cases hkn : k = n
      · subst hkn
        rw [hget] at hk
        cases hk
      · exact hnc k h1 (by omega) hk

/-- Every requirement of the reading of a run that requires only marked points has a mark handed to it, with
    no crash between. -/
theorem agree_required {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (h : Gabbro.Core.Ref.Required (State.empty dom dR) run) : Gabbro.Core.Axiomatic.Required (readX dom dR run) := by
  intro i c p he
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have h' := allSteps_at h hk
  generalize hr : run[i] = r at hstep h'
  cases r with
  | require c' q =>
    cases hstep
    obtain ⟨j, cm, hj, hm, hnc⟩ := marked_from _ rfl run i (Nat.le_of_lt hk) p h'
    obtain ⟨hjl, hmj⟩ := List.getElem?_eq_some_iff.mp hm
    have hjm : (readRun (State.empty dom dR) [] run)[j]? = some (.mark cm p) := by
      rw [readRun_get _ run j hjl, hmj]
      rfl
    refine ⟨j, cm, hjm, Hb.sw (Or.inr (Or.inl ⟨hj, Or.inr (Or.inl ⟨cm, c, p, hjm, he⟩)⟩)), ?_⟩
    rintro ⟨k, hkc, h1, h2⟩
    have hjk := hR.hb j k h1
    have hki := hR.hb k i h2
    exact hnc k hjk hki ((crash_reading (dR := dR) (dom := dom)).mpr hkc)
  | _ => cases hstep

/-- Every protect of the reading of a run of A protects a handle its context holds there, shrinking its
    rights. -/
theorem agree_rightsShrink {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    RightsShrink (readX dom dR run) := by
  intro i c h r he
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have hs := allSteps_at hR.guar.memorySafe hk
  have hrs := allSteps_at hR.guar.rightsOnlyShrink hk
  have ho := allSteps_at hR.origin hk
  generalize hr : run[i] = st at hstep hs hrs ho
  cases st with
  | protect c' via rights =>
    cases hstep
    have hend : ((State.empty dom dR).after (run.take i)).ended c = false := by
      rcases ho with ⟨c0, _, hend, _, hc, _⟩ | ho | ⟨hT, _⟩
      · have : c = c0 := hc
        rw [this]
        exact hend
      · exact ho.elim
      · cases hT
    obtain ⟨g, hg, hgive, hnone⟩ := held_inv dom run dom i (Nat.le_of_lt hk) c via hs.1 hend
    exact ⟨toHandle via, holds_of_given hR.sw (Nat.le_refl i) he (Or.inl ⟨rfl, rfl⟩)
      (fun l _ h1 h2 _ => absurd h2 (by omega)) hg hgive hnone, rfl, rfl, hrs⟩
  | _ => cases hstep

end Gabbro.Core.AB
