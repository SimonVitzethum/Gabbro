module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Chain
public import Core.Lang.M0a.Proofs.NonVacuous.Single.SpinB

/-
  A context that jumps to itself and is not declared endless has a fair chain of executions on B in which it never ends
  and waits for nobody: the leg on ends fails there (`finishes_brokenB`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic
open Gabbro.Core

/-- What a header declares, read from its lines. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- No row but the one that parts the timing cells speaks of who else touches a timing cell. -/
theorem holds_shared {h : Hw} {i : Nat} (h2 : i % 32 ≠ 2) (hh : (catalogue i).holds h) : (catalogue i).holds (sharedHw h) := by
  have hlt : i % 32 < 32 := Nat.mod_lt _ (by omega)
  unfold catalogue at hh ⊢
  generalize i % 32 = k at hlt h2 hh ⊢
  match k, hlt with
  | 2, _ => exact absurd rfl h2
  | 5, _ | 13, _ | 22, _ | 24, _ =>
    have hh : Row.holds (if i / 32 = 1 then _ else _) _ := hh
    show Row.holds (if i / 32 = 1 then _ else _) _
    by_cases ha : i / 32 = 1
    · rw [if_pos ha] at hh ⊢
      exact hh
    · rw [if_neg ha] at hh ⊢
      exact hh
  | 0, _ | 1, _ | 3, _ | 4, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 14, _ | 15, _ | 16, _
  | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 23, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _
  | 31, _ => exact hh
  | n + 32, h => omega

/-- **A context that jumps for ever never ends, and nobody declared that it may.** -/
theorem finishes_brokenB : ∃ p h, RefusedOn stage p h ∧
    ¬ FinishesB (InEnvelopeB (stage.decl p) (stage.execsB p h)) (stage.code p) h
      (fun c => (stage.decl p).outside c || deviceCtx p c) (deviceCtx p) (stage.decl p).endless := by
  have F := full_of (ds := oneHead) (ss := spinText) rfl
  have S := F.solo
  have C := F.crash false
  have hk : ((rowsIn oneHead).all fun i => i % 32 != 2) = true := rfl
  have H : Unmoved (sharedHw (refHw (refText oneHead spinText) false)) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have P : Spun (stage.code (refText oneHead spinText)) 0 26 := ⟨(S.instr 26).trans rfl, (S.entry 0).trans rfl⟩
  have ho : ((stage.decl (refText oneHead spinText)).outside 0 || deviceCtx (refText oneHead spinText) 0) = false := by
    rw [S.inside, S.device]
    rfl
  have hE : InEnvelopeB (stage.decl (refText oneHead spinText)) (stage.execsB (refText oneHead spinText)
      (sharedHw (refHw (refText oneHead spinText) false))) = stage.execsB (refText oneHead spinText)
      (sharedHw (refHw (refText oneHead spinText) false)) := by
    funext x
    refine propext ⟨And.left, fun h => ⟨h, fun k pt h => ?_⟩⟩
    cases (show (stage.decl (refText oneHead spinText)).faults = none by field S).symm.trans h
  obtain ⟨xs, h1, h2, h3, h4, h5⟩ := chain_of stage (S.executionOn (hw := sharedHw (refHw _ false)) rfl (.done _) rfl)
    (fun _ => rfl) (fun pc ins h => by
      rw [S.instr] at h
      unfold refInstr at h
      split at h
      · cases h
      · generalize pc - oneHead.length = n at h
        match n, h with
        | 0, h | 1, h | 2, h => cases h; rfl
        | _ + 3, h => cases h) rfl
  refine ⟨_, sharedHw (refHw _ false), ⟨F.pin.no, F.pin.well, ⟨F.steady, F.forced⟩,
    ⟨fun i hi => holds_shared (bne_iff_ne.mp (List.all_eq_true.mp hk i (F.pin.rows ▸ hi))) (C.1 i hi), C.2⟩, rfl⟩, fun h => ?_⟩
  rw [hE] at h
  obtain ⟨m, -, h6 | h6⟩ := h xs h2 h3 0 (fun m _ => by
      obtain ⟨e, h7, h8⟩ := h5 m
      rw [h7]
      exact chain_clean h8) 0 0 (Nat.le_refl 0) ho (by field S) (.inl rfl)
  · refine h6 fun i shp h => ?_
    rcases h with h | ⟨_, _, _, h⟩
    · exact (spin_stuck S rfl H (h2 m).1 (fun _ => false) i ⟨_, h, rfl, rfl, fun _ _ h => by
        rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h⟩).elim
    · cases h4 m i _ h
  · exact P.waits H _ (h6 m (Nat.le_refl m))

end Gabbro.Core.Lang.M0a
