module

public import Core.Trusted.Proofs.AB.Runtime.Lock
public import Core.Trusted.Proofs.AB.Read.Forward
public import Core.Trusted.Proofs.AB.Runtime.Reads

/-
  In the reading of a run of A every join has an end of the joined context: A joins only an ended context,
  and only the end of a context makes it ended.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A context that has ended after a prefix of a run ended in one of its steps, with no crash after it. -/
theorem ended_origin (dom : Ctx → Domain) (run : Run) (c : Ctx) :
    ∀ n, n ≤ run.length → ((State.empty dom dR).after (run.take n)).ended c = true →
      ∃ k, k < n ∧ run[k]? = some (.endCtx c) ∧ ∀ m, k < m → m < n → run[m]? ≠ some .crash := by
  intro n
  induction n with
  | zero =>
    intro _ h
    cases h
  | succ n ih =>
    intro hn h
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at h
    cases hr : run[n] with
    | endCtx c' =>
      by_cases hcc : c = c'
      · subst hcc
        exact ⟨n, by omega, by rw [List.getElem?_eq_getElem hnl, hr], fun m h1 h2 => absurd h2 (by omega)⟩
      · rw [hr] at h
        have h' : (if c = c' then true else ((State.empty dom dR).after (run.take n)).ended c) = true := h
        rw [if_neg hcc] at h'
        obtain ⟨k, hk, hrk, hnc⟩ := ih (by omega) h'
        refine ⟨k, by omega, hrk, fun m h1 h2 => ?_⟩
        rcases Nat.lt_or_ge m n with hm | hm
        · exact hnc m h1 hm
        · rw [show m = n by omega, List.getElem?_eq_getElem hnl, hr]
          intro he
          cases he
    | crash =>
      rw [hr] at h
      cases h
    | _ =>
      rw [hr] at h
      obtain ⟨k, hk, hrk, hnc⟩ := ih (by omega) h
      refine ⟨k, by omega, hrk, fun m h1 h2 => ?_⟩
      rcases Nat.lt_or_ge m n with hm | hm
      · exact hnc m h1 hm
      · rw [show m = n by omega, List.getElem?_eq_getElem hnl, hr]
        intro he
        cases he

/-- Every join of the reading of a code run has an end of the joined context before it, in the same start. -/
theorem reading_joinEnded {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ j c c', (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event j = some (.join c c') →
      ∃ e, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event e = some (.endCtx c') ∧ e < j ∧
        ∀ k, e < k → k < j →
          (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event k ≠ some .crash := by
  intro j c c' hj
  obtain ⟨hjl, hep⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hr := readStep_join hep.symm
  have ho := allSteps_at horig hjl
  rw [hr] at ho
  have hend : ((State.empty dom dR).after (run.take j)).ended c' = true := by
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hTk, _⟩
    · exact hp
    · exact (ho : False).elim
    · cases hTk
  obtain ⟨k, hkj, hrk, hnc⟩ := ended_origin dom run c' j (Nat.le_of_lt hjl) hend
  refine ⟨k, reading_at_step (s₀ := State.empty dom dR) hrk, hkj, fun m h1 h2 hm => ?_⟩
  obtain ⟨hml, hem⟩ := reading_at (hm : (readRun (State.empty dom dR) [] run)[m]? = _)
  exact hnc m h1 h2 (by rw [List.getElem?_eq_getElem hml, readStep_crash_inv hem.symm])

end Gabbro.Core.AB
