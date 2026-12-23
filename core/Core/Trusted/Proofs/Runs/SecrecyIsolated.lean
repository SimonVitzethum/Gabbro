module

public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Axiomatic.SecrecySatisfiable
import Mathlib.Tactic.IntervalCases

/-
  The secrecy leg over B with isolated domains: the secret context `0` stands in domain `1`, the observer
  at level `0` in domain `0` (its level function is the identity, and every domain is time-partitioned).
  An answer of label `1` with payload `1` is followed by private ticks of lengths `40`, `30`, `26`; zeroed,
  by ticks of lengths `40`, `56`. The wall times at the enabled-context changes agree (`96` in both runs
  at the end), so its timed inputs, timed observations, shared timing cells, transient starts and
  enabled-context changes agree. The set is the ten prefixes of the two runs.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref



/-- The starting domains: the secret context `0` stands in domain `1`, every other context in domain `0`. -/
def isoDom : Ctx → Nat := fun c => if c = 0 then 1 else 0

/-- The zeroed run: the same answer zeroed, then ticks of lengths `40`, `56`, `0`: the same wall
    total `96` as the secret run. -/
def isoZeroEvs : List Ev := [.recv 0 ⟨0, 1, 0⟩, .tick 0 40 false, .tick 0 56 false, .tick 0 0 false]

/-- The prefix of length `j` of the secret run. -/
def isoSecExec (j : Nat) : Execution := (Execution.ofList secEvs isoDom).truncate j

/-- The prefix of length `j` of the zeroed run. -/
def isoZeroExec (j : Nat) : Execution := (Execution.ofList isoZeroEvs isoDom).truncate j

/-- The ten prefixes of the two runs. -/
def isoE : Execution → Prop := fun y =>
  y = isoSecExec 0 ∨ y = isoSecExec 1 ∨ y = isoSecExec 2 ∨ y = isoSecExec 3 ∨ y = isoSecExec 4 ∨ y = isoSecExec 5 ∨
  y = isoZeroExec 0 ∨ y = isoZeroExec 1 ∨ y = isoZeroExec 2 ∨ y = isoZeroExec 3

/-- A prefix extends to a longer prefix of the same run. -/
theorem isoSecExec_extends {j k : Nat} (h : j ≤ k) : (isoSecExec j).Extends (isoSecExec k) := by
  refine ⟨h, rfl, ?_, ?_⟩
  · intro i _
    rfl
  · intro i j' _ _
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- A prefix of the zeroed run extends likewise. -/
theorem isoZeroExec_extends {j k : Nat} (h : j ≤ k) : (isoZeroExec j).Extends (isoZeroExec k) := by
  refine ⟨h, rfl, ?_, ?_⟩
  · intro i _
    rfl
  · intro i j' _ _
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- The empty prefix is extended by every execution starting in domain `0`: no event is constrained. -/
theorem isoSecExec_zero_extends {y : Execution} (hy : y.domain0 = isoDom) : (isoSecExec 0).Extends y := by
  refine ⟨Nat.zero_le _, hy, ?_, ?_⟩
  · intro i hi
    exact (Nat.not_lt_zero i hi).elim
  · intro i j' hi _
    exact (Nat.not_lt_zero i hi).elim

/-- The empty zeroed prefix likewise. -/
theorem isoZeroExec_zero_extends {y : Execution} (hy : y.domain0 = isoDom) : (isoZeroExec 0).Extends y := by
  refine ⟨Nat.zero_le _, hy, ?_, ?_⟩
  · intro i hi
    exact (Nat.not_lt_zero i hi).elim
  · intro i j' hi _
    exact (Nat.not_lt_zero i hi).elim

/-- Over the ten prefixes, a secret prefix `j` (with `0 < j < 5`) can be extended by an action of context
    `0` (its next tick), and no other prefix or context can. -/
theorem enabledB_isoSecExec {j c : Nat} : EnabledB isoE (isoSecExec j) c ↔ (0 < j ∧ j < 5) ∧ c = 0 := by
  constructor
  · intro h
    obtain ⟨y, e, hy, hext, hsize, hev, hctx, hact⟩ := h
    simp only [isoE] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h1 : (0 : Nat) = j + 1 := hsize
      omega
    · exfalso
      have hj : j = 0 := by
        have h1 : (1 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (Ev.recv 0 ⟨0, 1, 1⟩) = some e at hev
      have he : e = .recv 0 ⟨0, 1, 1⟩ := (Option.some.inj hev).symm
      rw [he] at hact
      rcases hact with h1 | ⟨cell, w, h2⟩
      · cases h1
      · cases h2
    · have hj : j = 1 := by
        have h1 : (2 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (.tick 0 40 false) = some e at hev
      have he : e = .tick 0 40 false := (Option.some.inj hev).symm
      have hc : c = 0 := by
        rw [he] at hctx
        exact hctx.symm
      exact ⟨⟨by omega, by omega⟩, hc⟩
    · have hj : j = 2 := by
        have h1 : (3 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (.tick 0 30 false) = some e at hev
      have he : e = .tick 0 30 false := (Option.some.inj hev).symm
      have hc : c = 0 := by
        rw [he] at hctx
        exact hctx.symm
      exact ⟨⟨by omega, by omega⟩, hc⟩
    · have hj : j = 3 := by
        have h1 : (4 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (.tick 0 26 false) = some e at hev
      have he : e = .tick 0 26 false := (Option.some.inj hev).symm
      have hc : c = 0 := by
        rw [he] at hctx
        exact hctx.symm
      exact ⟨⟨by omega, by omega⟩, hc⟩
    · have hj : j = 4 := by
        have h1 : (5 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (.tick 0 0 false) = some e at hev
      have he : e = .tick 0 0 false := (Option.some.inj hev).symm
      have hc : c = 0 := by
        rw [he] at hctx
        exact hctx.symm
      exact ⟨⟨by omega, by omega⟩, hc⟩
    · exfalso
      have h1 : (0 : Nat) = j + 1 := hsize
      omega
    · exfalso
      have hj : j = 0 := by
        have h1 : (1 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (Ev.recv 0 ⟨0, 1, 0⟩) = some e at hev
      have he : e = .recv 0 ⟨0, 1, 0⟩ := (Option.some.inj hev).symm
      rw [he] at hact
      rcases hact with h1 | ⟨cell, w, h2⟩
      · cases h1
      · cases h2
    · exfalso
      have hj : j = 1 := by
        have h1 : (2 : Nat) = j + 1 := hsize
        omega
      subst hj
      have h0 := hext.2.2.1 0 (show (0 : Nat) < 1 by omega)
      change some (Ev.recv 0 ⟨0, 1, 0⟩) = some (.recv 0 ⟨0, 1, 1⟩) at h0
      have hm := Option.some.inj h0
      injection hm with _ hm
      injection hm with _ _ hp
      cases hp
    · exfalso
      have hj : j = 2 := by
        have h1 : (3 : Nat) = j + 1 := hsize
        omega
      subst hj
      have h0 := hext.2.2.1 0 (show (0 : Nat) < 2 by omega)
      change some (Ev.recv 0 ⟨0, 1, 0⟩) = some (.recv 0 ⟨0, 1, 1⟩) at h0
      have hm := Option.some.inj h0
      injection hm with _ hm
      injection hm with _ _ hp
      cases hp
  · intro h
    obtain ⟨⟨hj1, hj2⟩, rfl⟩ := h
    interval_cases j
    · exact ⟨isoSecExec 2, .tick 0 40 false, Or.inr (Or.inr (Or.inl rfl)), isoSecExec_extends (Nat.le_succ 1), rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨isoSecExec 3, .tick 0 30 false, Or.inr (Or.inr (Or.inr (Or.inl rfl))), isoSecExec_extends (Nat.le_succ 2), rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨isoSecExec 4, .tick 0 26 false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), isoSecExec_extends (Nat.le_succ 3), rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨isoSecExec 5, .tick 0 0 false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), isoSecExec_extends (Nat.le_succ 4), rfl, rfl, rfl, Or.inl rfl⟩

/-- Over the ten prefixes, a zeroed prefix `j` (with `0 < j < 3`) can be extended by an action of context
    `0`, and no other prefix or context can. -/
theorem enabledB_isoZeroExec {j c : Nat} : EnabledB isoE (isoZeroExec j) c ↔ (0 < j ∧ j < 3) ∧ c = 0 := by
  constructor
  · intro h
    obtain ⟨y, e, hy, hext, hsize, hev, hctx, hact⟩ := h
    simp only [isoE] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h1 : (0 : Nat) = j + 1 := hsize
      omega
    · exfalso
      have hj : j = 0 := by
        have h1 : (1 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (Ev.recv 0 ⟨0, 1, 1⟩) = some e at hev
      have he : e = .recv 0 ⟨0, 1, 1⟩ := (Option.some.inj hev).symm
      rw [he] at hact
      rcases hact with h1 | ⟨cell, w, h2⟩
      · cases h1
      · cases h2
    · exfalso
      have hj : j = 1 := by
        have h1 : (2 : Nat) = j + 1 := hsize
        omega
      subst hj
      have h0 := hext.2.2.1 0 (show (0 : Nat) < 1 by omega)
      change some (Ev.recv 0 ⟨0, 1, 1⟩) = some (.recv 0 ⟨0, 1, 0⟩) at h0
      have hm := Option.some.inj h0
      injection hm with _ hm
      injection hm with _ _ hp
      cases hp
    · exfalso
      have hj : j = 2 := by
        have h1 : (3 : Nat) = j + 1 := hsize
        omega
      subst hj
      have h0 := hext.2.2.1 0 (show (0 : Nat) < 2 by omega)
      change some (Ev.recv 0 ⟨0, 1, 1⟩) = some (.recv 0 ⟨0, 1, 0⟩) at h0
      have hm := Option.some.inj h0
      injection hm with _ hm
      injection hm with _ _ hp
      cases hp
    · exfalso
      have hj : j = 3 := by
        have h1 : (4 : Nat) = j + 1 := hsize
        omega
      subst hj
      have h0 := hext.2.2.1 0 (show (0 : Nat) < 3 by omega)
      change some (Ev.recv 0 ⟨0, 1, 1⟩) = some (.recv 0 ⟨0, 1, 0⟩) at h0
      have hm := Option.some.inj h0
      injection hm with _ hm
      injection hm with _ _ hp
      cases hp
    · exfalso
      have hj : j = 4 := by
        have h1 : (5 : Nat) = j + 1 := hsize
        omega
      subst hj
      have h0 := hext.2.2.1 0 (show (0 : Nat) < 4 by omega)
      change some (Ev.recv 0 ⟨0, 1, 1⟩) = some (.recv 0 ⟨0, 1, 0⟩) at h0
      have hm := Option.some.inj h0
      injection hm with _ hm
      injection hm with _ _ hp
      cases hp
    · exfalso
      have h1 : (0 : Nat) = j + 1 := hsize
      omega
    · exfalso
      have hj : j = 0 := by
        have h1 : (1 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (Ev.recv 0 ⟨0, 1, 0⟩) = some e at hev
      have he : e = .recv 0 ⟨0, 1, 0⟩ := (Option.some.inj hev).symm
      rw [he] at hact
      rcases hact with h1 | ⟨cell, w, h2⟩
      · cases h1
      · cases h2
    · have hj : j = 1 := by
        have h1 : (2 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (.tick 0 40 false) = some e at hev
      have he : e = .tick 0 40 false := (Option.some.inj hev).symm
      have hc : c = 0 := by
        rw [he] at hctx
        exact hctx.symm
      exact ⟨⟨by omega, by omega⟩, hc⟩
    · have hj : j = 2 := by
        have h1 : (3 : Nat) = j + 1 := hsize
        omega
      subst hj
      change some (.tick 0 56 false) = some e at hev
      have he : e = .tick 0 56 false := (Option.some.inj hev).symm
      have hc : c = 0 := by
        rw [he] at hctx
        exact hctx.symm
      exact ⟨⟨by omega, by omega⟩, hc⟩
  · intro h
    obtain ⟨⟨hj1, hj2⟩, rfl⟩ := h
    interval_cases j
    · exact ⟨isoZeroExec 2, .tick 0 40 false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), isoZeroExec_extends (Nat.le_succ 1), rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨isoZeroExec 3, .tick 0 56 false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))), isoZeroExec_extends (Nat.le_succ 2), rfl, rfl, rfl, Or.inl rfl⟩



/-- No timed input at level `0` in any prefix: the only answer has label `1`, and ticks are no inputs. -/
theorem isoE_lowInputs {y : Execution} (hy : isoE y) :
    y.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => true) 0 = [] := by
  simp only [isoE] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- No timed observation at level `0` in any prefix: answers and ticks are not observed. -/
theorem isoE_lowOutputs {y : Execution} (hy : isoE y) :
    y.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun d => d)
      (fun _ => true) 0 = [] := by
  simp only [isoE] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- No transient start, noise touch or register fault in any prefix. -/
theorem isoE_noiseList {y : Execution} (hy : isoE y) : y.noiseList = [] := by
  simp only [isoE] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The shared timing cells never change (none are shared): the empty prefix shows nothing, every other
    prefix the one unchanged state at time `0` (its first event is the answer, which takes no time). -/
theorem isoE_sharedSeen {y : Execution} (hy : isoE y) :
    y.sharedSeen (fun _ => false) secWall = if y.size = 0 then [] else [(fun _ => none, 0)] := by
  simp only [isoE] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · show changesB ((List.range (0 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · show changesB ((List.range (1 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · show changesB ((List.range (2 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · show changesB ((List.range (3 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · show changesB ((List.range (4 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · rfl
  · show changesB ((List.range (0 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · show changesB ((List.range (1 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl
  · show changesB ((List.range (2 + 1)).map _) = _
    rw [changesB_map_range_const (f := (fun _ => none)) _ (fun j => rfl)]
    rfl

/-- Membership of the secret prefixes in the ten. -/
theorem isoSecExec_mem (j : Nat) (hj : j ≤ 5) : isoE (isoSecExec j) := by
  interval_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- Membership of the zeroed prefixes in the ten. -/
theorem isoZeroExec_mem (j : Nat) (hj : j ≤ 3) : isoE (isoZeroExec j) := by
  interval_cases j
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))


end Gabbro.Core.Axiomatic
