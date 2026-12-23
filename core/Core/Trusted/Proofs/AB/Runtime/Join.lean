module

public import Core.Trusted.Proofs.AB.Runtime.Lock
public import Core.Trusted.Proofs.AB.Read.Forward
public import Core.Trusted.Proofs.AB.Runtime.Reads

/-
  In the reading of a run of A every join has an end or a forced exit of the joined context: A joins only an
  ended context, and only the end of a context or its forced exit makes it ended.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A context that has ended after a prefix of a run ended in one of its steps or was forced out, with no crash
    after it. -/
theorem ended_origin (dom : Ctx → Domain) (run : Run) (c : Ctx)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ((State.empty dom dR).after (run.take n)).ended c = true →
      ∃ k shp, k < n ∧ (run[k]? = some (.endCtx c shp) ∨ ∃ c₀ shp, run[k]? = some (.preempt c₀ c shp)) ∧
        ∀ m, k < m → m < n → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm := by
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
    | endCtx c' shp =>
      by_cases hcc : c = c'
      · subst hcc
        exact ⟨n, shp, by omega, Or.inl (by rw [List.getElem?_eq_getElem hnl, hr]), fun m h1 h2 => absurd h2 (by omega)⟩
      · rw [hr] at h
        have h' : (if c = c' then true else ((State.empty dom dR).after (run.take n)).ended c) = true := h
        rw [if_neg hcc] at h'
        obtain ⟨k, _shp, hk, hrk, hnc⟩ := ih (by omega) h'
        refine ⟨k, _shp, by omega, hrk, fun m h1 h2 => ?_⟩
        rcases Nat.lt_or_ge m n with hm | hm
        · exact hnc m h1 hm
        · rw [show m = n by omega, List.getElem?_eq_getElem hnl, hr]
          constructor
          · intro he; cases he
          · intro he; cases he
    | preempt c₀ c' shp =>
      by_cases hcc : c = c'
      · subst hcc
        exact ⟨n, shp, by omega, Or.inr ⟨c₀, shp, by rw [List.getElem?_eq_getElem hnl, hr]⟩, fun m h1 h2 => absurd h2 (by omega)⟩
      · rw [hr] at h
        have h' : (if c = c' then true else ((State.empty dom dR).after (run.take n)).ended c) = true := h
        rw [if_neg hcc] at h'
        obtain ⟨k, _shp, hk, hrk, hnc⟩ := ih (by omega) h'
        refine ⟨k, _shp, by omega, hrk, fun m h1 h2 => ?_⟩
        rcases Nat.lt_or_ge m n with hm | hm
        · exact hnc m h1 hm
        · rw [show m = n by omega, List.getElem?_eq_getElem hnl, hr]
          constructor <;> intro he <;> cases he
    | crash =>
      rw [hr] at h
      cases h
    | crashWarm =>
      rw [hr] at h
      cases h
    | restore snap => exact absurd (hr ▸ List.getElem_mem hnl) (hres snap)
    | _ =>
      rw [hr] at h
      obtain ⟨k, _shp, hk, hrk, hnc⟩ := ih (by omega) h
      refine ⟨k, _shp, by omega, hrk, fun m h1 h2 => ?_⟩
      rcases Nat.lt_or_ge m n with hm | hm
      · exact hnc m h1 hm
      · rw [show m = n by omega, List.getElem?_eq_getElem hnl, hr]
        constructor <;> intro he <;> cases he

/-- Every join of the reading of a code run has an end or a forced exit of the joined context before it, in the
    same start. -/
theorem reading_joinEnded {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw))
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ j c c', (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j = some (.join c c') →
      ∃ e shp, ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event e = some (.endCtx c' shp) ∨
          ∃ c₀ hs shp, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event e = some (.preempt c₀ c' hs shp)) ∧
        e < j ∧
        ∀ k, e < k → k < j →
          (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event k ≠ some .crash ∧
            (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event k ≠ some .crashWarm := by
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
  obtain ⟨k, shp, hkj, hrk, hnc⟩ := ended_origin dom run c' hres j (Nat.le_of_lt hjl) hend
  refine ⟨k, shp, ?_, hkj, fun m h1 h2 => ?_⟩
  · rcases hrk with hrk | ⟨c₀, shp2, hrk⟩
    · exact Or.inl (reading_at_step (s₀ := State.empty dom dR) hrk)
    · exact Or.inr ⟨c₀, _, shp2, reading_at_step (s₀ := State.empty dom dR) hrk⟩
  refine ⟨fun hc => ?_, fun hw => ?_⟩
  · obtain ⟨hml, hem⟩ := reading_at (hc : (readRun (State.empty dom dR) [] run)[m]? = _)
    exact (hnc m h1 h2).1 (by rw [List.getElem?_eq_getElem hml, readStep_crash_inv hem.symm])
  · obtain ⟨hml, hem⟩ := reading_at (hw : (readRun (State.empty dom dR) [] run)[m]? = _)
    exact (hnc m h1 h2).2 (by rw [List.getElem?_eq_getElem hml, readStep_crashWarm_inv hem.symm])

end Gabbro.Core.AB
