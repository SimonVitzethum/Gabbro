module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.OnB
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.System.Linked

/-
  The two linked programs on machine B: one sends on the link though its session allows no message.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.Axiomatic (Execution)

/-- An execution of the text whose first event is its message and that receives nothing. -/
theorem breach_execution (S : Solo linkHead breachText) :
    ∃ x : Execution, stage.execsB (refText linkHead breachText) (refHw (refText linkHead breachText) false) x ∧
      Axiomatic.sentQid x 0 0 = some 0 ∧ Axiomatic.isCrash (x.event 0) = false ∧
      ∀ i c m, x.event i ≠ some (.recv c m) := by
  have H := refHw_steady (refText linkHead breachText) false
  refine ⟨_, S.execution (S.goes H (u := beginAt linkHead) rfl rfl rfl rfl (.send 0 0 0 0 false none) (stepMild rfl)
    (.done _)) rfl, rfl, rfl, fun i c m h => ?_⟩
  match i, h with
  | 0, h | 1, h | 2, h => cases h
  | _ + 3, h => cases h

/-- The text need not run. -/
theorem still_execution (S : Solo linkHead breachText) :
    ∃ x : Execution, stage.execsB (refText linkHead breachText) (refHw (refText linkHead breachText) false) x ∧
      ∀ i, x.event i = none :=
  ⟨_, S.execution (.done (beginAt linkHead)) rfl, fun _ => rfl⟩

/-- **Two linked programs whose session breaks on machine B.** -/
theorem open_linkB : ∃ (ps : List String) (hs : Nat → Hw) (w : Wiring), (∃ p ∈ ps, ¬ stage.accepts p) ∧
    (∀ p ∈ ps, WellFormedText p ∧ Selects stage p) ∧ (∀ k, k < ps.length → stage.rowsHold (ps.getD k "") (hs k)) ∧
    (∀ k, k < ps.length → (hs k).faults = false) ∧ DualSessions (fun k => stage.decl (ps.getD k "")) ps.length w ∧
    ¬ Axiomatic.SystemKeptB (fun k => stage.execsB (ps.getD k "") (hs k)) (fun k => stage.code (ps.getD k ""))
      (fun k => stage.decl (ps.getD k "")) hs ps.length w := by
  have F := link_full
  have R := F.refused false
  refine ⟨pairOf (refText linkHead breachText), fun _ => refHw (refText linkHead breachText) false, oneLink,
    ⟨_, .head _, R.1⟩, pair_all ⟨R.2.1, R.2.2.1⟩, fun k hk => by rw [pair_get hk]; exact R.2.2.2.1, fun _ _ => rfl,
    link_dual F.solo, fun h => ?_⟩
  obtain ⟨x, hx, h1, h2, h3⟩ := breach_execution F.solo
  obtain ⟨y, hy, h4⟩ := still_execution F.solo
  have h5 := (h.1 (fun k => if k = 0 then x else y) (fun _ _ _ => false) ⟨fun k hk => ?_,
    fun _ _ _ h => absurd h Bool.false_ne_true, fun _ _ _ _ h => absurd h Bool.false_ne_true,
    fun _ _ _ _ _ _ h => absurd h Bool.false_ne_true, fun k i c m _ hr => ?_, fun _ i => i, fun _ _ _ _ hi _ => hi,
    fun _ _ _ _ h => absurd h Bool.false_ne_true⟩).1 _ (.head _) rfl rfl 7 [] (link_near F.solo) 0 (.head _) 0 0 1
    (.fresh (.inl rfl) (.inl rfl) fun i j h => ?_) fun m hm => ?_
  · rw [Axiomatic.endStretch, show (List.range 1).drop 0 = [0] from rfl, List.filterMap_cons] at h5
    have h6 : Axiomatic.endStep ⟨0, 1, 0, 0, 7, 1, 0, 8⟩ (fun k => if k = 0 then x else y) (fun _ _ _ => false) 0 0 =
        some (false, 0) := by
      show (match Axiomatic.sentQid x 0 0 with | some q => some (false, q) | none => _) = _
      rw [h1]
    rw [h6] at h5
    cases h5
  · match k, hk with
    | 0, _ => exact hx
    | 1, _ => exact hy
  · match k, hr with
    | 0, hr => exact absurd hr (h3 i c m)
    | _ + 1, hr => exact absurd ((h4 i).symm.trans hr) nofun
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h Bool.false_ne_true
  · cases Nat.lt_one_iff.mp hm
    refine ⟨fun _ => h2, fun i c _ ha => ?_⟩
    have ha := List.find?_some ha
    cases ha

end Gabbro.Core.Lang.M0a
