module

public import Core.Trusted.Proofs.Ideal.Move.RunA

/-
  A run of A is a run of A under every wall clock (`path_any`): a clock that shows, at each step, the number the clock
  of the hardware or of an isolated domain shows there.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.IdealRun

variable {code : Code} {decl : Decl} {hw : Hw}

/-- The wall clock `w` shows, after the ticks `done` of context `c`, what `hw` lets `c` read there. -/
structure Shows (hw : Hw) (s : State) (c : Ctx) (tl : List (Ctx × Nat)) (w : List (Ctx × Nat) → Nat) : Prop where
  own : ∀ done, hw.isolated (s.dom c) = true → s.elapsed (s.dom c) + (done.map Prod.snd).sum = w (tl ++ done)
  wall : ∀ done, hw.isolated (s.dom c) = false → hw.wall (tl ++ done) = w (tl ++ done)

theorem exec_under {s : State} {c : Ctx} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step}
    {w : List (Ctx × Nat) → Nat} (hw' : Shows hw s c tl w) (h : Exec hw s c l d tl i r l') :
    Exec (hw.under w) s c l d tl i r l' := by
  cases h with
  | clock r v h1 =>
      refine .clock r v ⟨fun h2 => (by cases h2), fun _ => ?_⟩
      cases h2 : hw.isolated (s.dom c) with
      | true => exact (h1.1 h2).trans ((hw'.own [] h2).trans (congrArg w (List.append_nil tl)))
      | false =>
          have h3 := hw'.wall [] h2
          rw [List.append_nil] at h3
          exact (h1.2 h2).trans h3
  | _ => constructor <;> assumption

theorem transient_under {s : State} {c : Ctx} {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl}
    {x x' ds : Nat} {sc : List TChoice} {w : List (Ctx × Nat) → Nat} (hw' : Shows hw s c tl w)
    (h : Transient code hw s c tl done fw n l x x' ds sc) :
    Transient code (hw.under w) s c tl done fw n l x x' ds sc := by
  induction h with
  | stop => exact .stop
  | step h1 h2 h3 h4 h5 h6 _ ih =>
      have h7 := exec_under (hw := { hw with freeTold := false }) ⟨hw'.own, hw'.wall⟩ h6
      exact .step h1 h2 h3 h4 h5 h7 ih
  | @clock done fw n l x x' ds cr v sc h1 h2 h3 h4 _ ih =>
      refine .clock h1 h2 h3 ⟨fun h => (by cases h), fun _ => ?_⟩ ih
      cases h5 : hw.isolated (s.dom c) with
      | true => exact (h4.1 h5).trans (hw'.own done h5)
      | false => exact (h4.2 h5).trans (hw'.wall done h5)
  | stale i h1 h2 h3 _ ih => exact .stale i h1 h2 h3 ih
  | _ => constructor <;> assumption

/-- The clock that shows what `hw` lets context `c` read. -/
def shownBy (hw : Hw) (s : State) (c : Ctx) (tl : List (Ctx × Nat)) (t : List (Ctx × Nat)) : Nat :=
  if hw.isolated (s.dom c) = true then s.elapsed (s.dom c) + ((t.drop tl.length).map Prod.snd).sum else hw.wall t

theorem shownBy_shows (hw : Hw) (s : State) (c : Ctx) (tl : List (Ctx × Nat)) :
    Shows hw s c tl (shownBy hw s c tl) := by
  refine ⟨fun done h => ?_, fun done h => ?_⟩
  · unfold shownBy; rw [if_pos h, List.drop_left]
  · unfold shownBy; rw [if_neg (Bool.eq_false_iff.mp h)]

/-- A step of A is one under some wall clock. -/
theorem step_under {u v : CSys} {e : Option CEv} (h : CStep code decl hw u e v) :
    ∃ w, CStep code decl (hw.under w) u e v := by
  cases h with
  | @act c i r l h1 h2 h3 h4 h5 h6 =>
      exact ⟨_, .act (hw := hw.under _) h1 h2 h3 h4 h5 (exec_under (shownBy_shows hw u.ref c u.wallTimeline) h6)⟩
  | env h1 h2 => exact ⟨hw.wall, .env (hw := hw.under _) h1 h2⟩
  | @spec c pc n w ds sc h1 h2 h3 h4 h5 h6 h7 =>
      have hs := shownBy_shows hw (u.ref.withRegs decl u.ctl) c u.wallTimeline
      refine ⟨_, .spec (hw := hw.under _) h1 h2 h3 h4 h5 h6 (h7.imp (fun h => transient_under hs h) fun h => ⟨h.1, ?_⟩)⟩
      have h8 := h.2
      exact transient_under (hw := { hw with
        specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true
        }) ⟨hs.own, hs.wall⟩ h8
  | noise h1 => exact ⟨hw.wall, .noise (hw := hw.under _) h1⟩
  | glitch h1 h2 h3 h4 h5 => exact ⟨hw.wall, .glitch (hw := hw.under _) h1 h2 h3 h4 h5⟩
  | undSet h1 h2 h3 h4 h5 h6 h7 => exact ⟨hw.wall, .undSet (hw := hw.under _) h1 h2 h3 h4 h5 h6 h7⟩
  | restore h1 => exact ⟨hw.wall, .restore (hw := hw.under _) h1⟩
  | clockJump h1 => exact ⟨hw.wall, .clockJump (hw := hw.under _) h1⟩
  | undRegRead h1 h2 h3 => exact ⟨hw.wall, .undRegRead (hw := hw.under _) h1 h2 h3⟩
  | physObsCF h1 h2 h3 => exact ⟨hw.wall, .physObsCF (hw := hw.under _) h1 h2 h3⟩
  | glitchPc h1 h2 h3 h4 h5 h6 => exact ⟨hw.wall, .glitchPc (hw := hw.under _) h1 h2 h3 h4 h5 h6⟩

theorem path_map {M : Impl} {step' : M.State → Option M.Label → M.State → Prop}
    (h : ∀ s l t, M.step s l t → step' s l t) {s t : M.State} {tr : List (M.State × Option M.Label)}
    (hp : Path M s tr t) : Path { M with step := step' } s tr t := by
  induction hp with
  | nil s => apply Path.nil
  | cons h1 _ ih =>
      refine Path.cons ?_ ih
      exact h _ _ _ h1

/-- A run of A is one under every wall clock. -/
theorem path_any {u v : CSys} {tr : List (CSys × Option (CEv × Bool))} (hp : Path (implOf code decl hw) u tr v) :
    Path (implAny code decl hw) u tr v :=
  path_map (M := implOf code decl hw) (step' := (implAny code decl hw).step) (fun s l t h1 => by
    obtain ⟨e, hs, he⟩ := h1
    obtain ⟨w, hs⟩ := step_under hs
    exact ⟨e, w, hs, he⟩) hp

end Gabbro.Core.Goal
