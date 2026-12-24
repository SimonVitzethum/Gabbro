module

public import Core.Trusted.Proofs.AB.Runtime.McaBase
public import Core.Trusted.Proofs.AB.Runtime.Seen.ReadsAtIn
public import Core.Trusted.Proofs.AB.Read.Forward

/-
  The writes of parts of a word in the reading of a run of A form one line (`reading_partsInLine`): each goes into the
  update the whole word shows before it, so two of them never go into the same one, and what reads an update misses none
  made into it before.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- Every write of a part of a word in the reading goes into the update the whole word shows before it. -/
theorem access_base {dom : Ctx → Domain} {run : Run} {j : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hj : (readRun (State.empty dom dR) [] run)[j]? = some (.access h e a d)) :
    e.base = (if e.kind = .read ∨ e.part = {} then none else
      visibleUpdate ((State.empty dom dR).after (run.take j)).durRegion
        (readRun (State.empty dom dR) [] (run.take j)) e.loc) := by
  obtain ⟨_, he⟩ := reading_at hj
  obtain ⟨c, via, ev, authBy, hr, rfl⟩ := readStep_access_inv he.symm
  rfl

/-- What a write goes into comes before it. -/
theorem base_before {dom : Ctx → Domain} {run : Run} {j w : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hj : (readRun (State.empty dom dR) [] run)[j]? = some (.access h e a d)) (hb : e.base = some w) : w < j := by
  obtain ⟨hk, he⟩ := reading_at hj
  have := readStep_base_lt he.symm hb
  rwa [readRun_take_length _ _ (Nat.le_of_lt hk)] at this

/-- The accesses of the reading of a memory-safe run touch bytes hardware accesses at once. -/
theorem reading_part_ok {dom : Ctx → Domain} {run : Run} (hms : MemorySafe (State.empty dom dR) run) {j : Nat}
    {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hj : (readRun (State.empty dom dR) [] run)[j]? = some (.access h e a d)) : e.part.Ok := by
  obtain ⟨hk, he⟩ := reading_at hj
  obtain ⟨c, via, ev, authBy, hr, rfl⟩ := readStep_access_inv he.symm
  have h1 := allSteps_at hms hk
  rw [hr] at h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1⟩ := h1
  exact h1

/-- No event of the reading is a write the program does not declare. -/
theorem reading_noUnd {s : State} {run : Run} (huw : ∀ l v, .undWrite l v ∉ run) (l v i : Nat) :
    (readRun s [] run)[i]? ≠ some (Ev.undWrite l v) := by
  intro h
  obtain ⟨hk, he⟩ := reading_at h
  have hmem : run[i] ∈ run := List.getElem_mem hk
  cases hst : run[i] with
  | undWrite l' v' => exact huw l' v' (hst ▸ hmem)
  | _ => rw [hst] at he; cases he

/-- An update made into another is a write of the word, and comes after it. -/
theorem madeInto_after {x : Execution} {l w u : Nat}
    (hb : ∀ j h e a d v, x.event j = some (.access h e a d) → e.base = some v → v < j) (H : x.MadeInto l w u) :
    w < u ∧ ∃ h e a d, x.event u = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = l := by
  induction H with
  | here h1 h2 h3 h4 => exact ⟨hb _ _ _ _ _ _ h1 h4, _, _, _, _, h1, h2, h3⟩
  | next _ h1 h2 h3 h4 ih => exact ⟨Nat.lt_trans ih.1 (hb _ _ _ _ _ _ h1 h4), _, _, _, _, h1, h2, h3⟩

theorem reading_partsInLine {dom : Ctx → Domain} {run : Run} (hms : MemorySafe (State.empty dom dR) run)
    (hft : Faithful (State.empty dom dR) run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j)
    (hfresh : FreshGen (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)))
    (hres : ∀ snap : Snap, .restore snap ∉ run) (huw : ∀ l v, .undWrite l v ∉ run) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).PartsInLine := by
  have hdur : ∀ j, ((State.empty dom dR).after (run.take j)).durRegion = dR := fun j =>
    empty_after_durRegion _ _ _ fun snap h => hres snap (List.mem_of_mem_take h)
  refine ⟨fun j h e a d hj hw hp => ?_, ?_, fun j h e a d w u hj hr hmade huj => ?_⟩
  · obtain ⟨hk, he⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
    have hbase := access_base (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
    rw [if_neg (fun h => h.elim (fun h => by rw [h] at hw; cases hw) hp)] at hbase
    obtain ⟨hvis, hcov, -⟩ := vis_run dom run hms hft hres huw j (Nat.le_of_lt hk)
    refine ⟨((State.empty dom dR).after (run.take j)).word e.loc, ?_, ?_⟩
    · rw [hbase]
      exact readsAt_vis (hdur j) hvis
        (fun k hkj => (prefix_get hk k (by rw [readRun_take_length _ _ (Nat.le_of_lt hk)]; exact hkj)).symm)
        (readRun_take_length _ _ (Nat.le_of_lt hk))
        (reading_noUnd fun l v h => huw l v (List.mem_of_mem_take h)) hfwd hfresh hcov
        (Option.isSome_of_eq_some hj) (fun u h e a d hu => reading_part_ok hms hu) e.loc
    · obtain ⟨c, via, ev, authBy, hr, rfl⟩ := readStep_access_inv he.symm
      have h1 := allSteps_at hft hk
      rw [hr] at h1
      exact h1.2.2.2 hw
  · have key : ∀ i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂,
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event i =
          some (.access h₁ e₁ a₁ d₁) →
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j =
          some (.access h₂ e₂ a₂ d₂) →
        e₁.kind.writes = true → e₂.kind.writes = true → e₂.part ≠ {} → e₁.loc = e₂.loc → e₁.base = e₂.base → i < j →
          (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween i j := by
      intro i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ hi hj hw₁ hw₂ hp hl hb hij
      refine Classical.byContradiction fun hnc => ?_
      obtain ⟨w, hw, hle⟩ := shown_newest (p := {}) hj (Or.inl ⟨h₁, e₁, a₁, d₁, hi, hw₁, hl⟩)
        (fun h e a d he => (reading_part_ok hms he).meets_whole) hij hnc
      have hbase := access_base (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
      rw [if_neg (fun h => h.elim (fun h => by rw [h] at hw₂; cases hw₂) hp), hw] at hbase
      exact absurd (base_before hi (hb.trans hbase)) (Nat.not_lt_of_le hle)
    intro i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ hi hj hw₁ hw₂ hp₁ hp₂ hl hb
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exact Or.inr (Or.inl (key i j _ _ _ _ _ _ _ _ hi hj hw₁ hw₂ hp₂ hl hb hij))
    · exact Or.inl hij
    · exact Or.inr (Or.inr (key j i _ _ _ _ _ _ _ _ hj hi hw₂ hw₁ hp₁ hl.symm hb.symm hij))
  · obtain ⟨hk, _⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
    obtain ⟨-, hcov, -⟩ := vis_run dom run hms hft hres huw j (Nat.le_of_lt hk)
    obtain ⟨hwu, h', e', a', d', hu, hw', hl'⟩ := madeInto_after (fun _ _ _ _ _ _ h1 h2 => base_before h1 h2) hmade
    have unsure : ∀ p, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).Meets u p →
        (∀ w', visibleUpdate dR (readRun (State.empty dom dR) [] (run.take j)) e.loc p = some w' → w' < u) →
        ¬ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).SurelySurvives u e.loc j :=
      fun p hm hlt => shown_unsure
        (fun k hkj => (prefix_get hk k (by rw [readRun_take_length _ _ (Nat.le_of_lt hk)]; exact hkj)).symm)
        (readRun_take_length _ _ (Nat.le_of_lt hk)) hfwd hfresh hcov (Option.isSome_of_eq_some hj)
        (Or.inl (Or.inl ⟨h', e', a', d', hu, hw', hl'⟩)) hm hlt huj
    rcases hr with ⟨hr, hm⟩ | hr
    · refine unsure e.part hm fun w' h => ?_
      obtain ⟨_, hrf⟩ := access_rf (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
      rw [hr, hdur] at hrf
      split at hrf
      · cases hrf
      · exact Option.some.inj (hrf.trans h) ▸ hwu
    · refine unsure {} (fun h e a d he => (reading_part_ok hms he).meets_whole) fun w' h => ?_
      have hb := access_base (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
      rw [hr, hdur] at hb
      split at hb
      · cases hb
      · exact Option.some.inj (hb.trans h) ▸ hwu

end Gabbro.Core.AB
