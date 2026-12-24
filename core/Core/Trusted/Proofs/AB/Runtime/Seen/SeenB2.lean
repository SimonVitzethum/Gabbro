module

public import Core.Trusted.Proofs.AB.Runtime.Cover
public import Core.Trusted.Proofs.AB.Runtime.SeenA
public import Core.Trusted.Proofs.AB.Runtime.Seen.SeenB

/-
  The read axioms of B's runtime hold for the reading of a code run of A that keeps A's guarantees, crashes
  included. A read names the latest update of its word that every crash since kept, and returns its value
  (`reading_readsFrom`): that update may still hold at the read, and no update that certainly holds after it
  lies between (`reading_coherent`); a read that names none sees no update that certainly holds
  (`reading_fresh`); and a crash is ordered with every event (`reading_crashTotal`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}
variable {R evs : List Ev} {dom : Ctx → Nat}


/-- The read a run of A makes at `j` names the latest surviving update of its word. -/
theorem access_rf {dom' : Ctx → Domain} {run : Run} {j : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hj : (readRun (State.empty dom' dR) [] run)[j]? = some (.access h e a d)) :
    j < run.length ∧ e.rf = (if e.kind = .write then none else
      visibleUpdate ((State.empty dom' dR).after (run.take j)).durRegion (readRun (State.empty dom' dR) [] (run.take
          j)) e.loc e.part) := by
  obtain ⟨hk, he⟩ := reading_at hj
  obtain ⟨c, via, ev, authBy, hr, rfl⟩ := readStep_access_inv he.symm
  exact ⟨hk, rfl⟩

/-- No update that certainly holds lies between the update a read names and the read, and the update it names
    may still hold there. -/
theorem reading_coherent {dom' : Ctx → Domain} {run : Run} (hms : MemorySafe (State.empty dom' dR) run)
    (hft : Faithful (State.empty dom' dR) run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)) i j → i < j)
    (hfresh : FreshGen (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)))
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (huw : ∀ l v, .undWrite l v ∉ run) :
    ∀ j h e a d w, (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)).event j = some (.access h e a d) →
      e.rf = some w → (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)).Survives w e.loc j ∧
      ∀ u, (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)).Updates u e.loc →
        (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)).Meets u e.part →
        Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)) w u →
        Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)) u j →
        ¬ (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)).SurelySurvives u e.loc j := by
  intro j h e a d w hj hrf
  obtain ⟨hk, hrfe⟩ := access_rf hj
  have hpre := prefix_get (dR := dR) (dom' := dom') hk
  have hlen := readRun_take_length (State.empty dom' dR) run (Nat.le_of_lt hk)
  have hcov := (vis_run dom' run hms hft hres huw j (Nat.le_of_lt hk)).2.1
  rw [hrfe] at hrf
  split at hrf
  · cases hrf
  · rw [empty_after_durRegion _ _ _
      (fun snap h => hres snap (List.mem_of_mem_take h)), visibleUpdate_eq] at hrf
    obtain ⟨hwl, hP, hmax⟩ := lastWhere_some hrf
    rw [Bool.and_eq_true, Bool.and_eq_true] at hP
    obtain ⟨hP, -⟩ := hP
    have hkw : keepsIn dR (readRun (State.empty dom' dR) [] (run.take j)) w = false := by
      have h1 := hP.1
      unfold effIn at h1
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.2
    have hjR : ((readRun (State.empty dom' dR) [] run)[(readRun (State.empty dom' dR) [] (run.take j)).length]?).isSome = true := by
      have hj' : (readRun (State.empty dom' dR) [] run)[j]? = some (.access h e a d) := hj
      rw [hlen, hj']
      rfl
    refine ⟨survives_of_in hpre hfwd hlen.symm hP.2 hkw, fun u hu hmt hwu huj hsure => ?_⟩
    have hwu' := hfwd w u hwu
    have huj' := hfwd u j huj
    have hul : u < (readRun (State.empty dom' dR) [] (run.take j)).length := by rw [hlen]; exact huj'
    rw [← hlen] at hsure
    have hsv := survivesIn_of_surely hpre hfwd hfresh hcov hul hjR hsure
    have hup := updates_to_in hpre hfresh hcov hul hu
    have := hmax u hwu' hul
    rw [hup, hsv, hmt.inEvents (hpre u hul)] at this
    cases this

/-- A read that names no update sees none that certainly holds. -/
theorem reading_fresh {dom' : Ctx → Domain} {run : Run} (hms : MemorySafe (State.empty dom' dR) run)
    (hft : Faithful (State.empty dom' dR) run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)) i j → i < j)
    (hfresh : FreshGen (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)))
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (huw : ∀ l v, .undWrite l v ∉ run) :
    ∀ j h e a d, (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)).event j = some (.access h e a d) →
      e.kind ≠ .write → e.rf = none →
      ∀ u, (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)).Updates u e.loc →
        (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)).Meets u e.part →
        Hb (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)) u j →
        ¬ (Execution.ofList (readRun (State.empty dom' dR) [] run) dom dR (ua0 := ua)).SurelySurvives u e.loc j := by
  intro j h e a d hj hkw hrf u hu hmt huj hsure
  obtain ⟨hk, hrfe⟩ := access_rf hj
  have hpre := prefix_get (dR := dR) (dom' := dom') hk
  have hlen := readRun_take_length (State.empty dom' dR) run (Nat.le_of_lt hk)
  have hcov := (vis_run dom' run hms hft hres huw j (Nat.le_of_lt hk)).2.1
  rw [hrfe, if_neg hkw, empty_after_durRegion _ _ _
    (fun snap h => hres snap (List.mem_of_mem_take h)), visibleUpdate_eq] at hrf
  have hnone := lastWhere_none hrf
  have hjR : ((readRun (State.empty dom' dR) [] run)[(readRun (State.empty dom' dR) [] (run.take j)).length]?).isSome = true := by
    have hj' : (readRun (State.empty dom' dR) [] run)[j]? = some (.access h e a d) := hj
    rw [hlen, hj']
    rfl
  have huj' := hfwd u j huj
  have hul : u < (readRun (State.empty dom' dR) [] (run.take j)).length := by rw [hlen]; exact huj'
  rw [← hlen] at hsure
  have hsv := survivesIn_of_surely hpre hfwd hfresh hcov hul hjR hsure
  have hup := updates_to_in hpre hfresh hcov hul hu
  have := hnone u hul
  rw [hup, hsv, hmt.inEvents (hpre u hul)] at this
  cases this

/-- A crash of the reading is ordered with every other event. -/
theorem reading_crashTotal (R : List Ev) (dom : Ctx → Nat) :
    ∀ k i, (Execution.ofList R dom dR (ua0 := ua)).event k = some .crash → i < (Execution.ofList R dom dR (ua0 := ua)).size → i ≠ k →
      Hb (Execution.ofList R dom dR (ua0 := ua)) i k ∨ Hb (Execution.ofList R dom dR (ua0 := ua)) k i := by
  intro k i hk hi hik
  have hk' : R[k]? = some .crash := hk
  have hil : i < R.length := hi
  rcases Nat.lt_or_gt_of_ne hik with h | h
  · exact Or.inl (hb_to_crash h (isSome_of_lt hil) hk')
  · exact Or.inr (hb_from_crash h hk' (isSome_of_lt hil))

end Gabbro.Core.AB
