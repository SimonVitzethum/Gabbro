module

public import Core.Trusted.Goal.Legs2
public import Core.Trusted.Axiomatic.Thread.Exec
public import Core.Trusted.Axiomatic.Timing
public import Core.Trusted.Proofs.Code.IsolatedHw
public import Core.Trusted.Proofs.Code.ClockTicks
public import Core.Trusted.Proofs.Code.Time

/- The time of machine B: every clock read of an execution comes from an `Emits.clock` of its context's thread (an
   outside party emits none), so it is what the hardware's clock reads in that start of the ticks its context's clock
   goes by. The clock prefix leg follows for a domain the text declares isolated, and with row 28 readings go
   forward. -/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- A clock read in a context's thread is an `Emits.clock` of that thread: the pinned premise is
    the thread's own. Every other thread step emits a different event, and what follows the end of
    a context (`StopTail`) is a tick, a touch or an answer. -/
theorem thread_clockRead {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t : TCtl}
    {evs : List (Nat × Ev)} {i : Nat} {v : Nat} (h : Thread x code hw c t evs)
    (hm : (i, .clockRead c v) ∈ evs) :
    v = hw.clock (x.startNo i) (x.clockTicks hw.isolated c i) ∧ ∃ pc r, code.instr pc = some (.clock r) := by
  induction h with
  | done t => cases hm
  | silent dm w _ _ _ _ _ _ _ ih => exact ih hm
  | emit dm w _ hi hem _ _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases hhead
      cases hem with
      | clock r v0 hprem => exact ⟨hprem, _, r, hi⟩
    · exact ih hm
  | tick _ _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | touch _ _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | spec dm _ _ _ _ _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | stop dm _ _ _ hend =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · obtain ⟨hend1, -, -⟩ := hend
      rcases hend1 (i, .clockRead c v) hm with ⟨_, h1⟩ | h1 | h1 <;> cases h1
  | stopCrash dm _ _ _ hend _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · rw [List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨hend1, -, -⟩ := hend
        rcases hend1 (i, .clockRead c v) hm with ⟨_, h1⟩ | h1 | h1 <;> cases h1
      · rw [List.mem_cons] at hm
        rcases hm with hhead | hm
        · cases congrArg Prod.snd hhead
        · exact ih hm
  | answer _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | crash _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | glitch _ _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | undSet _ _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | stopResetDev dm _ _ _ hend _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · rw [List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨hend1, -, -⟩ := hend
        rcases hend1 (i, .clockRead c v) hm with ⟨_, h1⟩ | h1 | h1 <;> cases h1
      · rw [List.mem_cons] at hm
        rcases hm with hhead | hm
        · cases congrArg Prod.snd hhead
        · exact ih hm
  | resetDev _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | crashWarm _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | stopCrashWarm dm _ _ _ hend _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · rw [List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨hend1, -, -⟩ := hend
        rcases hend1 (i, .clockRead c v) hm with ⟨_, h1⟩ | h1 | h1 <;> cases h1
      · rw [List.mem_cons] at hm
        rcases hm with hhead | hm
        · cases congrArg Prod.snd hhead
        · exact ih hm
  | glitchPc _ _ _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm

/-- A run of the text of `p` on B, from some start. -/
def RunsB (M : Gabbro.Core.Goal.CodeModel) (p : String) (h : Hw) (x : Execution) : Prop :=
  ∃ t0 img ua0, ExecutionOfFrom (M.code p) h (M.decl p).outside (M.decl p).device (M.decl p).clearance (M.initDom p)
    t0 img ua0 x

theorem runsB_of_execsB {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw} {x : Execution} (hx : M.execsB p h x) :
    RunsB M p h x := ⟨_, _, _, hx.1⟩

theorem runsB_of_execsBFrom {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw} {x : Execution} {t0 : Ctx → TCtl}
    {img ua0 : Nat → Nat} (hx : M.execsBFrom p h t0 img ua0 x) : RunsB M p h x := ⟨_, _, _, hx.1⟩

/-- Every clock read of an execution of B is what the hardware's clock shows in its start of the ticks its context's
    clock goes by, and the code holds a clock instruction. -/
theorem execB_clockRead {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw} {x : Execution} (hx : RunsB M p h x)
    {i c v : Nat} (hev : x.event i = some (.clockRead c v)) :
    v = h.clock (x.startNo i) (x.clockTicks h.isolated c i) ∧ ∃ pc r, (M.code p).instr pc = some (.clock r) := by
  obtain ⟨_, _, _, hxE⟩ := hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hper, _⟩ := hxE
  obtain ⟨evs, ⟨hevOf, -, -⟩, hnonout, hout⟩ := hper c
  have hm : (i, .clockRead c v) ∈ evs := hevOf i (.clockRead c v) hev (Or.inl ⟨rfl, rfl⟩)
  cases houtc : (M.decl p).outside c with
  | false => exact thread_clockRead (hnonout houtc).1 hm
  | true =>
    rcases hout houtc (i, .clockRead c v) hm with
      (⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | h | h |
       ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h, _⟩ |
       ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h

/-- The clock prefix leg over B: a clock reading of a context whose deterministic domain the text declares isolated is
    the hardware's reading, in the start the read lies in, of that domain's own ticks since the last crash before it. -/
theorem clockPrefixB_of {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw} {E : Execution → Prop}
    (hE : ∀ x, E x → RunsB M p h x) (hrows : Gabbro.Core.Goal.CodeModel.rowsHold M p h) :
    Gabbro.Core.Axiomatic.ClockPrefix (fun d => DeclLine.isolated d ∈ declLines p) h.clock E := by
  intro x hx' i c v hev hiso
  have hx := hE x hx'
  have h1 := (execB_clockRead hx hev).1
  rw [clockTicks_eq, isolated_hw_of_rowsHold hrows _ hiso] at h1
  exact h1

/-- The clock prefix leg over the executions of the text from the start the model builds. -/
theorem clockPrefixB {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw}
    (hrows : Gabbro.Core.Goal.CodeModel.rowsHold M p h) :
    Gabbro.Core.Axiomatic.ClockPrefix (fun d => DeclLine.isolated d ∈ declLines p) h.clock (M.execsB p h) :=
  clockPrefixB_of (fun _ => runsB_of_execsB) hrows

/-- Readings go forward over B: with row 28 for a text that reads the clock, every reading is below `2 ^ 64`, and a
    later one of the same start is no smaller, in the common time and in a domain's own. -/
theorem clockForwardB_of {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw} {E : Execution → Prop}
    (hE : ∀ x, E x → RunsB M p h x)
    (hclk : (∃ pc r, (M.code p).instr pc = some (.clock r)) → 28 ∈ M.rowsOf p)
    (hrows : Gabbro.Core.Goal.CodeModel.rowsHold M p h) :
    Gabbro.Core.Axiomatic.ClockForward h.isolated E := by
  intro x hx' i c v hev
  have hx := hE x hx'
  obtain ⟨hv, hcl⟩ := execB_clockRead hx hev
  have h28 := hrows.1 28 (hclk hcl)
  refine ⟨?_, fun j c' v' hij hev' hno hd => ?_⟩
  · obtain ⟨n, _, h1⟩ := h28
    rw [hv]
    exact (h1 _).2.1 _
  · obtain ⟨hv', -⟩ := execB_clockRead hx hev'
    have hq : (fun (p : Ctx × Nat) k => !h.isolated (x.domainAtDet c' j) || x.domainAtDet p.1 k == x.domainAtDet c' j) =
        fun p k => !h.isolated (x.domainAtDet c i) || x.domainAtDet p.1 k == x.domainAtDet c i := by
      rcases hd with ⟨h1, h2⟩ | h1
      · rw [h1, h2]
        rfl
      · rw [h1]
    obtain ⟨⟨ext, he⟩, hs⟩ := ticksBy_grow
      (q := fun p k => !h.isolated (x.domainAtDet c i) || x.domainAtDet p.1 k == x.domainAtDet c i)
      (Nat.le_of_lt hij) fun k h1 h2 => by
        rcases Nat.eq_or_lt_of_le h1 with h3 | h3
        · subst h3
          exact crashAt_false (by rw [hev]; exact nofun) (by rw [hev]; exact nofun)
        · obtain ⟨h4, h5⟩ := hno k h3 h2
          exact crashAt_false h4 h5
    rw [hv, hv', hs, clockTicks_eq, clockTicks_eq, hq, he]
    exact clock_mono h28 _ _ _

/-- Readings go forward over the executions of the text from the start the model builds. -/
theorem clockForwardB {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw}
    (hclk : (∃ pc r, (M.code p).instr pc = some (.clock r)) → 28 ∈ M.rowsOf p)
    (hrows : Gabbro.Core.Goal.CodeModel.rowsHold M p h) :
    Gabbro.Core.Axiomatic.ClockForward h.isolated (M.execsB p h) :=
  clockForwardB_of (fun _ => runsB_of_execsB) hclk hrows

/-- Both clock legs over the executions of the text from every admissible start. -/
theorem clocksB_from {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw}
    (hclk : (∃ pc r, (M.code p).instr pc = some (.clock r)) → 28 ∈ M.rowsOf p)
    (hrows : Gabbro.Core.Goal.CodeModel.rowsHold M p h) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat) :
    Gabbro.Core.Axiomatic.ClockPrefix (fun d => DeclLine.isolated d ∈ declLines p) h.clock
        (M.execsBFrom p h t0 img ua0) ∧
      Gabbro.Core.Axiomatic.ClockForward h.isolated (M.execsBFrom p h t0 img ua0) :=
  ⟨clockPrefixB_of (fun _ => runsB_of_execsBFrom) hrows, clockForwardB_of (fun _ => runsB_of_execsBFrom) hclk hrows⟩

end Gabbro.Core.Ref
