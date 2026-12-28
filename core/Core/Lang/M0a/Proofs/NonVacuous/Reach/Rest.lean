module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Fit
public import Core.Lang.M0a.Proofs.Decls.Accepted
public import Core.Lang.M0a.Proofs.A.Guarantees
public import Core.Lang.M0a.Proofs.Goal.Static
public import Core.Trusted.Proofs.Code.FairRuns

/-
  Fair runs of accepted texts: machine A has one from every start, and on hardware that changes nothing of its own it is
  one the progress leg speaks of.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- Hardware that admits the rows of a text and changes nothing of its own. -/
structure CalmHw (h : Hw) : Prop where
  faults : h.faults = false
  cpuFaults : h.cpuFaults = false
  crashes : h.crashes = false
  fair : h.fair = true
  bound : 0 < h.fairBound
  dma : h.dmaCoherent = true
  fresh : h.freshRandom = true
  page : h.pageWords = 512
  stable : h.stableHw = true

/-- **Calm hardware admits the rows of every accepted text.** -/
theorem accepted_calm {p : String} (h : stage.accepts p) : ∃ hw, stage.rowsHold p hw ∧ CalmHw hw := by
  obtain ⟨h', hc⟩ := Hw.CryptoOk_erfuellbar
  exact ⟨_, rowsHold_good hc stage p (accepted_kept h), rfl, rfl, rfl, rfl, Nat.one_pos, rfl, rfl, rfl, rfl⟩

/-- **A fair run of an accepted text on which nothing happens but its own steps.** -/
theorem open_fairA : ∃ p h state label n c, stage.accepts p ∧ stage.rowsHold p h ∧ h.faults = false ∧
    h.cpuFaults = false ∧ h.crashes = false ∧ h.fair = true ∧ 0 < h.fairBound ∧ 19 ∈ stage.rowsOf p ∧
    (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧
      (∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) ∧
      (∀ c pc r v cap npc, label m ≠ some (.glitchPc c pc r v cap npc)) ∧
      label m ≠ some (.env .crash) ∧ label m ≠ some (.env .crashWarm)) ∧
    IsInfRun (stage.code p) (stage.decl p) h (stage.init p) state label ∧
    FairRun (stage.code p) (stage.decl p) h state label ∧ (state n).ref.started c = true ∧
    (stage.decl p).outside c = false ∧ deviceCtx p c = false ∧ (state n).ref.ended c = false := by
  have hp := Prog.asker_ok.1
  obtain ⟨h, hr, H⟩ := accepted_calm hp.accepts
  obtain ⟨state, label, h1, h2, h3⟩ := fairRun_exists (stage.code Prog.asker.text) (stage.decl Prog.asker.text) h
    (stage.init Prog.asker.text)
  refine ⟨_, h, state, label, 0, 0, hp.accepts, hr, H.faults, H.cpuFaults, H.crashes, H.fair, H.bound,
    goal_always stage (fun _ => rfl) _ hp.accepts 19 (.tail _ (.tail _ (.head _))), ⟨0, fun m _ => ?_⟩, h1, h2, ?_,
    hp.home_inside, ?_, ?_⟩
  · rcases h3 m with h4 | ⟨c, r, v, d, cell, w, rd, h4⟩ | ⟨l, h4⟩ <;> rw [h4] <;>
      exact ⟨nofun, nofun, nofun, nofun, nofun⟩
  · rw [h1.1]; rfl
  · unfold deviceCtx
    rw [hp.headed.devices]
    rfl
  · rw [h1.1]; rfl

end Gabbro.Core.Lang.M0a
