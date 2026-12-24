module

public import Core.Trusted.Proofs.Solo.Change
public import Core.Lang.M0a.Proofs.Run.Rows

/-
  An execution of the text of a program in B, from any start and with crashes: context 0 runs the text, every other
  context is an outside party that reaches only memory of its own (`Ran.solo`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

/-- `x` is an execution of the text of `p` from the controls `t0` on hardware on which the rows of the text hold. -/
structure Ran (p : Prog) (hw : Hw) (t0 : Ctx → TCtl) (x : Execution) : Prop where
  run : ∃ img ua0, ExecutionOfFrom (elaborateText p.text) hw (Decl.ofText p.text).outside (Decl.ofText p.text).device
    (Decl.ofText p.text).clearance (domainsOfText p.text) t0 img ua0 x
  dur : x.durRegion = none
  msgs : ∀ i c m, x.event i = some (.recv c m) → m.label = 0 ∧ m.payload < 2 ^ 64
  words : ∀ i h e a d, x.event i = some (.access h e a d) → (Decl.ofText p.text).outside e.ctx = true → e.value < 2 ^ 64
  start : ∀ c, RestartTCtlOk (elaborateText p.text) c (t0 c)

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {p : Prog} {t0 : Ctx → TCtl}

/-- Events only hardware or an environment outside the rows of a text of the stage makes. -/
def Odd : Ev → Prop
  | .glitch .. | .glitchPc .. | .undSet .. | .resetDev _ | .crashWarm | .allocFresh .. => True
  | _ => False

/-- What a step of a text of the stage makes. -/
theorem go_main {i : Nat} {s s' : ThreadStage} {e : Ev} (hf : ∀ pc ins, code.instr pc = some ins → InstrForm ins)
    (hm : ∀ c m, e = .recv c m → m.label = 0 ∧ m.payload < 2 ^ 64) (h : ThreadGo x code hw 0 i s e s') :
    Main x e ∨ e = .crash ∨ Odd e := by
  cases h with
  | answer _ m => exact .inl (.recv m (hm _ _ rfl).1 (hm _ _ rfl).2)
  | crash => exact .inr (.inl rfl)
  | crashWarm | resetDev | glitch | glitchPc | undSet => exact .inr (.inr trivial)
  | tick | overTick => exact .inl (.tick _ _)
  | touch | overTouch => exact .inl (.touch _ _)
  | spec => exact .inl (.spec _ _ _ _ _ _)
  | stop => exact .inl (.stop _)
  | emit t t' ins e dm h1 h2 h3 h4 =>
    have hi := hf _ _ h2
    cases h3 with
    | free => exact .inl <| .free _ _ _
    | load r k off o ty w rf v lb h5 =>
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact .inl <| .load _ _ _ _ _ h5
    | store k off v o ty w au ai b old h5 h6 =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
      cases h5
      cases (if_pos (rfl : (1 : Width).bytes t.reg = {})).mp h6
      exact .inl <| .store _ _ _ _ _
    | send q pp l ch rel au ai h5 =>
      obtain ⟨rfl, rfl, rfl⟩ := hi
      cases h5
      exact .inl <| .send _ _
    | ask => exact .inl <| .ask _
    | assert => exact .inl <| .clause _
    | allocS k st sz l kd pu ly ex =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hi
      exact .inl <| .alloc _ _ _ _ _ _
    | allocSFail => exact .inl <| .fail _ _ _ _ _ _ _ _ _
    | _ => first | exact hi.elim | exact .inr (.inr trivial)

/-- No step of a text of the stage starts a context. -/
theorem go_no_spawn {i : Nat} {s s' : ThreadStage} {e : Ev} (hf : ∀ pc ins, code.instr pc = some ins → InstrForm ins)
    (h : ThreadGo x code hw c i s e s') {c₀ c' : Ctx} {d : Nat} : e ≠ .spawn c₀ c' d := by
  rintro rfl
  cases h with
  | emit t t' ins e dm h1 h2 h3 h4 =>
    have hi := hf _ _ h2
    cases h3
    exact hi

/-- Hardware that computes right and lets no undeclared party in changes no register of a context. -/
theorem thread_even {t : TCtl} {evs : List (Nat × Ev)} (h1 : hw.cpuFaults = false) (h2 : hw.stableHw = true)
    (h3 : hw.noUndeclaredAccess = true) (h : Thread x code hw c t evs) :
    ∀ q ∈ evs, (∀ c pc r v h, q.2 ≠ .glitch c pc r v h) ∧ (∀ c pc r v h n, q.2 ≠ .glitchPc c pc r v h n) ∧
      ∀ c pc r v h n, q.2 ≠ .undSet c pc r v h n := by
  have hg : ¬ (hw.cpuFaults = true ∨ hw.stableHw = false) := by
    rw [h1, h2]
    exact fun h => by rcases h with h | h <;> cases h
  have tail : ∀ {dm i t} {evs : List (Nat × Ev)}, Ended x hw c dm i t evs → ∀ q ∈ evs,
      (∀ c pc r v h, q.2 ≠ .glitch c pc r v h) ∧ (∀ c pc r v h n, q.2 ≠ .glitchPc c pc r v h n) ∧
        ∀ c pc r v h n, q.2 ≠ .undSet c pc r v h n := fun h q hq => by
    rcases h.1 q hq with ⟨m, h1⟩ | h1 | h1 <;> rw [h1] <;>
      exact ⟨fun _ _ _ _ _ h => by (cases h), fun _ _ _ _ _ _ h => by (cases h), fun _ _ _ _ _ _ h => by (cases h)⟩
  have head : ∀ {i e} {evs : List (Nat × Ev)}, ((∀ c pc r v h, e ≠ .glitch c pc r v h) ∧
      (∀ c pc r v h n, e ≠ .glitchPc c pc r v h n) ∧ ∀ c pc r v h n, e ≠ .undSet c pc r v h n) →
      (∀ q ∈ evs, (∀ c pc r v h, q.2 ≠ .glitch c pc r v h) ∧ (∀ c pc r v h n, q.2 ≠ .glitchPc c pc r v h n) ∧
        ∀ c pc r v h n, q.2 ≠ .undSet c pc r v h n) → ∀ q ∈ (i, e) :: evs, (∀ c pc r v h, q.2 ≠ .glitch c pc r v h) ∧
        (∀ c pc r v h n, q.2 ≠ .glitchPc c pc r v h n) ∧ ∀ c pc r v h n, q.2 ≠ .undSet c pc r v h n :=
    fun h h' q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h
      · exact h' q hq
  induction h with
  | done => exact fun q hq => by cases hq
  | silent _ _ _ _ _ _ _ _ _ ih => exact ih
  | emit _ _ _ _ h _ _ _ ih =>
    refine head ?_ ih
    cases h <;>
      exact ⟨fun _ _ _ _ _ h => by (cases h), fun _ _ _ _ _ _ h => by (cases h), fun _ _ _ _ _ _ h => by (cases h)⟩
  | tick _ _ _ ih | touch _ _ _ ih | spec _ _ _ _ _ _ _ ih | answer _ ih | crash _ _ ih | resetDev _ ih
  | crashWarm _ _ ih =>
    exact head ⟨fun _ _ _ _ _ h => by (cases h), fun _ _ _ _ _ _ h => by (cases h),
      fun _ _ _ _ _ _ h => by (cases h)⟩ ih
  | glitch h | glitchPc h => exact (hg h).elim
  | undSet h => rw [h3] at h; cases h
  | stop _ _ _ _ h =>
    exact head ⟨fun _ _ _ _ _ h => by (cases h), fun _ _ _ _ _ _ h => by (cases h),
      fun _ _ _ _ _ _ h => by (cases h)⟩ (tail h)
  | stopCrash _ _ _ _ h _ _ ih | stopCrashWarm _ _ _ _ h _ _ ih | stopResetDev _ _ _ _ h _ ih =>
    refine head ⟨fun _ _ _ _ _ h => by (cases h), fun _ _ _ _ _ _ h => by (cases h),
      fun _ _ _ _ _ _ h => by (cases h)⟩ fun q hq => ?_
    rcases List.mem_append.mp hq with hq | hq
    · exact tail h q hq
    · exact head ⟨fun _ _ _ _ _ h => by (cases h), fun _ _ _ _ _ _ h => by (cases h),
        fun _ _ _ _ _ _ h => by (cases h)⟩ ih q hq

end Gabbro.Core.Lang.M0a
