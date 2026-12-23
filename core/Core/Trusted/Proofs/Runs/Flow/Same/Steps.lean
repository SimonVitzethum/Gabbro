module

public import Core.Trusted.Proofs.Runs.Flow.TransientB

/-
  A context of B read one event at a time: `ThreadGo` is what one event does to the stage the context is at, and
  `ThreadRan` an instruction without an event before it. Every thread of B is a chain of them (`Thread.steps`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Where a context stands between two of its events: it runs from a control, or it has ended and owes the tick and the
    touch of its stop. -/
inductive ThreadStage where
  | run (t : TCtl)
  | over (cell d : Nat) (tk : Touch)

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx}

/-- An instruction without an event runs from `t` where `m` is the next event of the context. -/
def ThreadRan (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (m : Nat) (t t₁ : TCtl) : Prop :=
  t.owed = none ∧ ∃ ins t' dm, code.instr t.pc = some ins ∧ Silent x hw.hash c m (t.atJoin code.joinAt) ins t' ∧
    x.DomainAt c m dm ∧ t₁ = { t' with owed := some ⟨ins, t.view x m ins, t.touchOf x m t' ins, hw.timingCell dm,
      x.uarchAt m (hw.timingCell dm), false⟩ }

/-- What one event does to the stage of a context. -/
inductive ThreadGo (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (i : Nat) :
    ThreadStage → Ev → ThreadStage → Prop where
  | answer (s : ThreadStage) (m : Message) : ThreadGo x code hw c i s (.recv c m) s
  | crash (s : ThreadStage) (t' : TCtl) : x.RestartsAt code c i t' → ThreadGo x code hw c i s .crash (.run t')
  | crashWarm (s : ThreadStage) (t' : TCtl) : x.RestartsAt code c i t' → ThreadGo x code hw c i s .crashWarm (.run t')
  | resetDev (s : ThreadStage) : ThreadGo x code hw c i s (.resetDev c) (.run (TCtl.init code c))
  | emit (t t' : TCtl) (ins : Instr) (e : Ev) (dm : Nat) : t.owed = none → code.instr t.pc = some ins →
      Emits x hw (fun ins' => hw.dur ins' (x.uarchAt i (hw.timingCell dm)) (t.view x i ins')) c i (t.atJoin code.joinAt)
        ins e t' → x.DomainAt c i dm →
      ThreadGo x code hw c i (.run t) e (.run { t' with owed := some ⟨ins, t.view x i ins, t.touchOf x i t' ins,
        hw.timingCell dm, x.uarchAt i (hw.timingCell dm), false⟩ })
  | tick (t : TCtl) (p : Pending) : t.owed = some p → p.ticked = false →
      ThreadGo x code hw c i (.run t) (.tick c (hw.dur p.ins p.w p.view) p.ins.readsArrival)
        (.run { t with owed := some { p with ticked := true } })
  | touch (t : TCtl) (p : Pending) : t.owed = some p → p.ticked = true →
      ThreadGo x code hw c i (.run t) (.touch c p.cell (hw.touch (x.uarchAt i p.cell) p.ins p.touch))
        (.run { t with owed := none })
  | spec (t : TCtl) (pc n w ds : Nat) (sc : List TChoice) (dm : Nat) : t.owed = none → x.DomainAt c i dm → pc = t.pc →
      (TransientB x code hw c i [] [] n { t with pc := pc } (x.uarchAt i (hw.timingCell dm)) w ds sc ∨
        hw.stableHw = false) →
      ThreadGo x code hw c i (.run t) (.spec c pc n (hw.timingCell dm) w sc ds) (.run t)
  | stop (t : TCtl) (dm : Nat) : t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm →
      ThreadGo x code hw c i (.run t) (.endCtx c (t.atJoin code.joinAt).ctlLab)
        (.over (hw.timingCell dm) (hw.dur .stop (x.uarchAt i (hw.timingCell dm)) (t.view x i .stop))
          (t.touchOf x i t.cleared .stop))
  | glitch (t : TCtl) (r : Reg) (v : Nat) (h : Handle) : t.owed = none →
      ThreadGo x code hw c i (.run t) (.glitch c t.pc r v h)
        (.run { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q })
  | glitchPc (t : TCtl) (r : Reg) (v : Nat) (h : Handle) (npc : Nat) : t.owed = none →
      ThreadGo x code hw c i (.run t) (.glitchPc c t.pc r v h npc)
        (.run { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q, pc := npc })
  | undSet (t : TCtl) (r : Reg) (v : Nat) (h : Handle) (npc : Nat) : t.owed = none →
      ThreadGo x code hw c i (.run t) (.undSet c t.pc r v h npc)
        (.run { t.put r v (1 <<< 64) with cap := fun q => if q = r then h else t.cap q, pc := npc })
  | overTick (cell d : Nat) (tk : Touch) : ThreadGo x code hw c i (.over cell d tk) (.tick c d false) (.over cell d tk)
  | overTouch (cell d : Nat) (tk : Touch) : ThreadGo x code hw c i (.over cell d tk)
      (.touch c cell (hw.touch (x.uarchAt i cell) .stop tk)) (.over cell d tk)

/-- A context from a stage over its events. -/
inductive ThreadSteps (x : Execution) (code : Code) (hw : Hw) (c : Ctx) : ThreadStage → List (Nat × Ev) → Prop where
  | done (s : ThreadStage) : ThreadSteps x code hw c s []
  | ran (t t₁ : TCtl) (evs : List (Nat × Ev)) : ThreadRan x code hw c (nextIndex x evs) t t₁ → x.LateAt evs →
      ThreadSteps x code hw c (.run t₁) evs → ThreadSteps x code hw c (.run t) evs
  | go (s s' : ThreadStage) (i : Nat) (e : Ev) (evs : List (Nat × Ev)) : ThreadGo x code hw c i s e s' →
      ThreadSteps x code hw c s' evs → ThreadSteps x code hw c s ((i, e) :: evs)

/-- What follows the end of a context before it restarts, one event at a time. -/
theorem ThreadSteps.over {cell d : Nat} {tk : Touch} {evs rest : List (Nat × Ev)}
    (h : ∀ p ∈ evs, (∃ m, p.2 = .recv c m) ∨ p.2 = .tick c d false ∨
      p.2 = .touch c cell (hw.touch (x.uarchAt p.1 cell) .stop tk))
    (hr : ThreadSteps x code hw c (.over cell d tk) rest) :
    ThreadSteps x code hw c (.over cell d tk) (evs ++ rest) := by
  induction evs with
  | nil => exact hr
  | cons p evs ih =>
    refine .go _ _ p.1 p.2 _ ?_ (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
    rcases h p List.mem_cons_self with ⟨m, h1⟩ | h1 | h1 <;> rw [h1]
    · exact .answer _ m
    · exact .overTick _ _ _
    · exact .overTouch _ _ _

/-- A thread is read one event at a time. -/
theorem Thread.steps {t : TCtl} {evs : List (Nat × Ev)} (h : Thread x code hw c t evs) :
    ThreadSteps x code hw c (.run t) evs := by
  induction h with
  | done t => exact .done _
  | silent dm w h1 h2 h3 h4 h5 h6 _ ih =>
    subst h5
    exact .ran _ _ _ ⟨h1, _, _, dm, h2, h3, h4, rfl⟩ h6 ih
  | emit dm w h1 h2 h3 h4 h5 _ ih =>
    subst h5
    exact .go _ _ _ _ _ (.emit _ _ _ _ dm h1 h2 h3 h4) ih
  | tick h1 h2 _ ih => exact .go _ _ _ _ _ (.tick _ _ h1 h2) ih
  | touch h1 h2 _ ih => exact .go _ _ _ _ _ (.touch _ _ h1 h2) ih
  | spec dm h1 h2 h3 _ h4 _ ih => exact .go _ _ _ _ _ (.spec _ _ _ _ _ _ dm h1 h2 h3 (h4.imp_right fun h => h.1)) ih
  | stop dm h1 h2 h3 h4 =>
    refine .go _ _ _ _ _ (.stop _ dm h1 h2 h3) ?_
    have := ThreadSteps.over (code := code) (rest := []) h4.1 (.done _)
    rwa [List.append_nil] at this
  | stopCrash dm h1 h2 h3 h4 h5 _ ih =>
    exact .go _ _ _ _ _ (.stop _ dm h1 h2 h3) (.over h4.1 (.go _ _ _ _ _ (.crash _ _ h5) ih))
  | answer _ ih => exact .go _ _ _ _ _ (.answer _ _) ih
  | crash h1 _ ih => exact .go _ _ _ _ _ (.crash _ _ h1) ih
  | glitch _ h1 _ ih => exact .go _ _ _ _ _ (.glitch _ _ _ _ h1) ih
  | undSet _ h1 _ ih => exact .go _ _ _ _ _ (.undSet _ _ _ _ _ h1) ih
  | stopResetDev dm h1 h2 h3 h4 _ ih =>
    exact .go _ _ _ _ _ (.stop _ dm h1 h2 h3) (.over h4.1 (.go _ _ _ _ _ (.resetDev _) ih))
  | resetDev _ ih => exact .go _ _ _ _ _ (.resetDev _) ih
  | crashWarm h1 _ ih => exact .go _ _ _ _ _ (.crashWarm _ _ h1) ih
  | stopCrashWarm dm h1 h2 h3 h4 h5 _ ih =>
    exact .go _ _ _ _ _ (.stop _ dm h1 h2 h3) (.over h4.1 (.go _ _ _ _ _ (.crashWarm _ _ h5) ih))
  | glitchPc _ h1 _ _ ih => exact .go _ _ _ _ _ (.glitchPc _ _ _ _ _ h1) ih

/-- The event is an answer. -/
def Ev.isAnswer (e : Ev) : Prop := ∃ c m, e = .recv c m

/-- Before an event that is no answer only answers come and at most one instruction without an event, which says after
    how many of them it runs. -/
theorem ThreadSteps.strip {s : ThreadStage} {as rest : List (Nat × Ev)} {j : Nat} {h : Ev} (hh : ¬ h.isAnswer)
    (ha : ∀ p ∈ as, p.2.isAnswer) (H : ThreadSteps x code hw c s (as ++ (j, h) :: rest)) :
    (∃ s', ThreadGo x code hw c j s h s' ∧ ThreadSteps x code hw c s' rest) ∨
      ∃ t t₁ a₁ a₂ s', s = .run t ∧ as = a₁ ++ a₂ ∧ ThreadRan x code hw c (nextIndex x (a₂ ++ (j, h) :: rest)) t t₁ ∧
        x.LateAt (a₂ ++ (j, h) :: rest) ∧ ThreadGo x code hw c j (.run t₁) h s' ∧ ThreadSteps x code hw c s' rest := by
  generalize hl : as ++ (j, h) :: rest = l at H
  induction H generalizing as with
  | done => cases as <;> cases hl
  | ran t t₁ evs h1 h2 _ ih =>
    subst hl
    rcases ih ha rfl with ⟨s', h3, h4⟩ | ⟨u, u₁, _, _, _, h3, -, h4, -⟩
    · exact Or.inr ⟨t, t₁, [], as, s', rfl, rfl, h1, h2, h3, h4⟩
    · cases h3
      obtain ⟨-, _, _, _, -, -, -, rfl⟩ := h1
      cases h4.1
  | go s s' i e evs h1 h2 ih =>
    cases as with
    | nil => cases hl; exact Or.inl ⟨s', h1, h2⟩
    | cons p as =>
      cases hl
      have hs : s' = s := by
        obtain ⟨c', m, h3⟩ := ha _ List.mem_cons_self
        dsimp only at h3
        subst h3
        cases h1 with
        | answer => rfl
        | emit _ _ _ _ _ _ _ h => cases h
      subst hs
      rcases ih (fun q hq => ha q (List.mem_cons_of_mem _ hq)) rfl with h3 | ⟨t, t₁, a₁, a₂, s'', h3, h4, h5⟩
      · exact Or.inl h3
      · exact Or.inr ⟨t, t₁, _ :: a₁, a₂, s'', h3, congrArg (_ :: ·) h4, h5⟩

end Gabbro.Core.Axiomatic
