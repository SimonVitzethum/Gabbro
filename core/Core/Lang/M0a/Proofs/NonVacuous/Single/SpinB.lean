module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.OnB
public import Core.Trusted.Proofs.AB.Several.Next.Late

/-
  A context whose first instruction jumps to itself, on B: whatever comes after its start, no event of it is one that
  others wait for (`Spun.silent`). So the legs on progress and on shares fail there (`progress_brokenB`,
  `share_brokenB`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic
open Gabbro.Core

local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- Context `c` of the code starts at a jump to itself. -/
structure Spun (code : Code) (c : Ctx) (a : Nat) : Prop where
  here : code.instr a = some (.jump a)
  entry : code.entry c = a

section spin

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {a : Nat} {t : TCtl} {evs : List (Nat × Axiomatic.Ev)}

theorem Spun.restarts (S : Spun code c a) (h : RestartTCtlOk code c t) : t.pc = a := by
  rcases h with h | rfl
  · exact h.1.trans S.entry
  · exact S.entry

/-- Nothing such a context does shows to others. -/
theorem Spun.thread (S : Spun code c a) (H : Unmoved hw) (h : Thread x code hw c t evs) (hp : t.pc = a)
    (o : Ctx → Bool) : ∀ p ∈ evs, p.2.synchronizes o = false := by
  induction h with
  | done => exact nofun
  | silent dm w h1 h2 h3 h4 h5 h6 h7 ih =>
    rw [hp, S.here] at h2
    cases h2
    cases h3
    exact ih rfl
  | emit dm w h1 h2 h3 h4 h5 h6 ih =>
    rw [hp, S.here] at h2
    cases h2
    cases h3
  | tick h1 h2 h3 ih | touch h1 h2 h3 ih | answer h3 ih =>
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact ih hp p h
  | spec dm h1 h2 h3 h4 h5 h6 ih =>
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact ih hp p h
  | stop dm h1 h2 | stopCrash dm h1 h2 | stopResetDev dm h1 h2 | stopCrashWarm dm h1 h2 =>
    rw [hp, S.here] at h2
    cases h2
  | crash h1 h2 ih | crashWarm h1 h2 ih =>
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact ih (S.restarts h1.1) p h
  | resetDev h2 ih =>
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact ih S.entry p h
  | glitch h1 | glitchPc h1 =>
    rw [H.registers, H.stable] at h1
    rcases h1 with h1 | h1 <;> cases h1
  | undSet h1 =>
    rw [H.declared] at h1
    cases h1

/-- Whatever the context has done, it is at its first instruction. -/
theorem Spun.stays (S : Spun code c a) (H : Unmoved hw) {u : TCtl} {rest : List (Nat × Axiomatic.Ev)}
    (h : Visits x code hw c t evs u rest) (hp : t.pc = a) : u.pc = a := by
  induction h with
  | here => exact hp
  | silent dm w h1 h2 h3 h4 h5 h6 ih =>
    rw [hp, S.here] at h2
    cases h2
    cases h3
    exact ih rfl
  | emit dm w h1 h2 h3 =>
    rw [hp, S.here] at h2
    cases h2
    cases h3
  | tick _ _ _ ih | touch _ _ _ ih | answer _ ih => exact ih hp
  | spec dm _ _ _ _ _ _ ih => exact ih hp
  | crash _ h1 _ ih => exact ih (S.restarts h1)
  | glitch h1 | glitchPc h1 =>
    rw [H.registers] at h1
    cases h1
  | stopCrash dm h1 h2 =>
    rw [hp, S.here] at h2
    cases h2

/-- The context waits for nobody. -/
theorem Spun.waits (S : Spun code c a) (H : Unmoved hw) (dev : Ctx → Bool) : ¬ x.WaitingB code hw dev c := by
  intro h
  cases h with
  | answer _ h1 h2 h3 h4 h5 | lock _ h1 h2 h3 h4 h5 | join _ h1 h2 h3 h4 h5 | poll _ h1 h2 h3 h4 h5
  | pollAsked _ h1 h2 h3 h4 h5 | preempt _ h1 h2 h3 h4 h5 =>
    rw [S.stays H h3 (S.restarts h2), S.here] at h5
    cases h5

end spin

/-- In no execution of the text context `0` goes on. -/
theorem spin_stuck {ds : List DeclLine} (S : Solo ds spinText) (hl : ds.length = 26) {h : Hw} (H : Unmoved h)
    {x : Execution} (hx : stage.execsB (refText ds spinText) h x) (o : Ctx → Bool) (i : Nat) :
    ¬ x.AdvancesIn o 0 i := by
  rintro ⟨e, h1, h2, h3, -⟩
  have P : Spun (stage.code (refText ds spinText)) 0 26 := ⟨(S.instr 26).trans (by rw [hl]; rfl), (S.entry 0).trans hl⟩
  obtain ⟨evs, h4, h5⟩ := ExecutionOfFrom.threads hx.1 0
  have h6 := P.thread H (h5 S.inside) P.entry o _ (h4.1 i e h1 (.inl ⟨h2, by cases e <;> first | rfl | cases h3⟩))
  rw [show (i, e).2 = e from rfl, h3] at h6
  cases h6

/-- The execution without an event. -/
theorem start_only {ds : List DeclLine} (S : Solo ds spinText) (hl : ds.length = 26) (hd : (stage.decl
    (refText ds spinText)).faults = none) {h : Hw} (hh : h = refHw (refText ds spinText) false) :
    ∃ x : Execution, InEnvelopeB (stage.decl (refText ds spinText)) (stage.execsB (refText ds spinText) h) x ∧
      (∀ i, x.event i = none) ∧ x.NotEnded 0 ∧ x.CurrentDomain 0 0 ∧
      ¬ x.WaitingB (stage.code (refText ds spinText)) h (deviceCtx (refText ds spinText)) 0 := by
  subst hh
  have P : Spun (stage.code (refText ds spinText)) 0 26 := ⟨(S.instr 26).trans (by rw [hl]; rfl), (S.entry 0).trans hl⟩
  have h0 : ∀ i, (readOf ds []).event i = none := fun i => rfl
  refine ⟨_, ⟨S.execution (.done _) rfl, fun k pt h => ?_⟩, h0, fun i shp h => ?_, .inr ⟨fun i h => ?_, ?_⟩,
    P.waits (refHw_unmoved _) _⟩
  · rw [hd] at h
    cases h
  · rcases h with h | ⟨_, _, _, h⟩ <;>
    · rw [h0] at h
      cases h
  · obtain ⟨_, h, -⟩ := h
    rw [h0] at h
    cases h
  · refine .inr ⟨rfl, fun i _ _ h => ?_, rfl⟩
    rw [h0] at h
    cases h

/-- **A context that jumps for ever makes no progress.** -/
theorem progress_brokenB : ∃ p h, RefusedOn stage p h ∧
    ¬ ProgressesB (InEnvelopeB (stage.decl p) (stage.execsB p h)) (stage.code p) h
      (fun c => (stage.decl p).outside c || deviceCtx p c) (deviceCtx p) := by
  have F := full_of (ds := oneHead) (ss := spinText) rfl
  have S := F.solo
  obtain ⟨x, h1, h2, h3, -, h4⟩ := start_only S rfl (by field S) rfl
  refine ⟨_, _, F.refused false, fun h => ?_⟩
  have ho : ((stage.decl (refText oneHead spinText)).outside 0 || deviceCtx (refText oneHead spinText) 0) = false := by
    rw [S.inside, S.device]
    rfl
  rcases h.1 x h1 0 ho (.inl rfl) x h1 ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨.rfl, .rfl⟩⟩
    (fun i _ => by rw [h2]; exact ⟨nofun, nofun⟩) h3 with h5 | ⟨z, h5, -, -, i, -, h6⟩
  · exact h4 h5
  · exact spin_stuck S rfl (refHw_unmoved _) h5.1 _ i h6

/-- **A context with a declared share that jumps for ever gets nothing done within it.** -/
theorem share_brokenB : ∃ p h, RefusedOn stage p h ∧
    ¬ SharesKeptB (InEnvelopeB (stage.decl p) (stage.execsB p h)) (stage.code p) h
      (fun c => (stage.decl p).outside c || deviceCtx p c) (deviceCtx p) (stage.decl p).share := by
  have F := full_of (ds := fullHead [.share 0 1]) (ss := spinText) rfl
  have S := F.solo
  obtain ⟨x, h1, h2, h3, h7, h4⟩ := start_only S rfl (by field S) rfl
  refine ⟨_, _, F.refused false, fun h => ?_⟩
  have ho : ((stage.decl (refText (fullHead [.share 0 1]) spinText)).outside 0 ||
      deviceCtx (refText (fullHead [.share 0 1]) spinText) 0) = false := by
    rw [S.inside, S.device]
    rfl
  rcases h.1 x h1 0 0 1 ho (by field S) Nat.one_pos (.inl rfl) x h1
    ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨.rfl, .rfl⟩⟩
    (fun i _ => by rw [h2]; exact ⟨nofun, nofun⟩) h3 h7 with h5 | ⟨z, h5, -, -, -, i, -, h6⟩
  · exact h4 h5
  · exact spin_stuck S rfl (refHw_unmoved _) h5.1 _ i h6

end Gabbro.Core.Lang.M0a
