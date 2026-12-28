module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Choices
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Both
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Served
public import Core.Trusted.Proofs.Ideal.Later.Pays

/-
  A fair chain of executions of B of an accepted text (`open_fairB`): every context that can act is served in
  turn, and where none can act a timing cell the outside shares changes.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic
open Gabbro.Core

/-- The hardware whose timing cells the outside shares. -/
def sharedHw (h : Hw) : Hw := { h with outsideTouches := fun _ => true }

/-- No row of an accepted text speaks of who else touches a timing cell. -/
theorem accepted_shared {p : String} (ha : accepts p = true) :
    ∃ h, stage.rowsHold p (sharedHw h) ∧ CalmHw (sharedHw h) := by
  obtain ⟨h₀, hc₀⟩ := Hw.CryptoOk_erfuellbar
  have hk := accepted_kept ha
  have hr := rowsHold_good hc₀ stage p hk
  refine ⟨goodHw h₀ _ _ _, ⟨fun i hi => ?_, hr.2⟩, ⟨rfl, rfl, rfl, rfl, Nat.one_pos, rfl, rfl, rfl, rfl⟩⟩
  have hold := hr.1 i hi
  rcases accepted_row ha hi with h1 | h1 | rfl | rfl
  · simp only [rowsNamed, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hold
  · unfold catalogue at hold ⊢
    rw [h1] at hold ⊢
    exact hold
  · exact hold
  · exact hold

/-- Context `c` does the event, as `EnabledB` counts it. -/
def Doing (e : Axiomatic.Ev) (c : Ctx) : Prop := e.ctx = c ∧ (e.acts = true ∨ ∃ cell w, e = .touch c cell w)

/-- **Where the executions of B go on by noise, a fair chain of them starts at every one**, and it adds only what the
    contexts do, and noise. -/
theorem fair_chain {E : Execution → Prop} {x : Execution} (h0 : E x)
    (noise : ∀ x, E x → ∃ y, E y ∧ x.Extends y ∧ y.size = x.size + 1 ∧ y.event x.size = some (.noise 0 0)) :
    ∃ xs, xs 0 = x ∧ ChainB E xs ∧ FairChainB E xs ∧
      ∀ n, ∃ e, chainEvent xs n = some e ∧ (e = .noise 0 0 ∨ ∃ c, Doing e c) := by
  obtain ⟨st, lb, h1, h2, h3, h4⟩ := Served.fair_exists (S := {x // E x}) (num := fun c : Ctx => c)
    (step := fun x e y => x.1.Extends y.1 ∧ y.1.size = x.1.size + 1 ∧ y.1.event x.1.size = some e) (serves := Doing)
    (quiet := fun e => e = .noise 0 0) (fun _ _ h => h) (fun x => by
      obtain ⟨y, g1, g2, g3, g4⟩ := noise x.1 x.2
      exact ⟨_, ⟨y, g1⟩, ⟨g2, g3, g4⟩, rfl⟩) ⟨x, h0⟩
  refine ⟨fun n => (st n).1, congrArg _ h1, fun n => ⟨(st n).2, (h2 n).1, (h2 n).2.1⟩, ⟨fun _ _ _ _ _ _ h => (by
    cases h), fun c _ hc n => ?_⟩, fun n => ⟨lb n, (h2 n).2.2, h3 n⟩⟩
  obtain ⟨m, h5, h6, h7⟩ := h4 c (fun n => by
    obtain ⟨m, g1, y, e, g2, g3, g4, g5, g6⟩ := hc n
    exact ⟨m, g1, e, ⟨y, g2⟩, ⟨g3, g4, g5⟩, g6⟩) n
  exact ⟨m, lb m, h5, (h2 m).2.2, h6, h7⟩

/-- What such a chain adds is no fault and no crash. -/
theorem chain_clean {e : Axiomatic.Ev} (h : e = .noise 0 0 ∨ ∃ c, Doing e c) :
    (∀ l v, some e ≠ some (.fault l v)) ∧ (∀ c pc r v h, some e ≠ some (.glitch c pc r v h)) ∧
      (∀ c pc r v h npc, some e ≠ some (.glitchPc c pc r v h npc)) ∧ some e ≠ some .crash ∧
      some e ≠ some .crashWarm := by
  refine ⟨fun _ _ h1 => ?_, fun _ _ _ _ _ h1 => ?_, fun _ _ _ _ _ _ h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩ <;>
  · cases h1
    rcases h with h | ⟨_, -, h | ⟨_, _, h⟩⟩ <;> cases h

/-- **A fair chain of executions of B of an accepted text.** -/
theorem open_fairB : ∃ p h xs n c, stage.accepts p ∧ stage.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    h.crashes = false ∧ h.fair = true ∧ 0 < h.fairBound ∧ 19 ∈ stage.rowsOf p ∧ ChainB (stage.execsB p h) xs ∧
    FairChainB (stage.execsB p h) xs ∧ (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some (.fault l v)) ∧
      (∀ c pc r v h, chainEvent xs m ≠ some (.glitch c pc r v h)) ∧
      (∀ c pc r v h npc, chainEvent xs m ≠ some (.glitchPc c pc r v h npc)) ∧
      chainEvent xs m ≠ some .crash ∧ chainEvent xs m ≠ some .crashWarm) ∧
    (stage.decl p).outside c = false ∧ deviceCtx p c = false ∧ (xs n).StartedThisStart c ∧ (xs n).NotEnded c := by
  have hp := Prog.storer_ok.toOk
  obtain ⟨h, hr, H⟩ := accepted_shared hp.accepts
  have h0 := asked_execB hp.accepts hr H.dma (.refl _) fun o ho => absurd ho List.not_mem_nil
  obtain ⟨xs, h1, h2, h3, h4⟩ := fair_chain h0 fun x hx => CodeModel.execsB_noisy hx (cell := 0) rfl 0
  have h5 : ∀ i, (xs 0).event i = none := fun i => by rw [h1]; rfl
  refine ⟨_, sharedHw h, xs, 0, 0, hp.accepts, hr, H.faults, H.cpuFaults, H.crashes, H.fair, H.bound,
    goal_always stage (fun _ => rfl) _ hp.accepts 19 (.tail _ (.tail _ (.head _))), h2, h3, ⟨0, fun m _ => ?_⟩,
    hp.home_inside, ?_, .inl rfl, fun i shp h => ?_⟩
  · obtain ⟨e, h7, h8⟩ := h4 m
    rw [h7]
    exact chain_clean h8
  · unfold deviceCtx
    rw [hp.headed.devices]
    rfl
  · rcases h with h | ⟨_, _, _, h⟩ <;> cases (h5 i).symm.trans h

end Gabbro.Core.Lang.M0a
