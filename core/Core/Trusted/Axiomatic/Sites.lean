module

public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Runs.Forms

/-
  The controls a context comes to in an execution of B, and the effects of its events against the sites of
  the program text, as over machine A (`EffectsFaithful`). `Visits` follows the rules of `Thread` from a
  control through a prefix of the context's events to a later control from which the context still follows
  the code through the rest. Over B, every reached instruction of a started context of the program that runs
  no device stands at an address of the sites of its effects: every event it emits that has an effect comes
  from an address mapped to a site naming that effect, and an instruction at a mapped address is neither
  silent nor the end of its context and emits only events with an effect its site names.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Context `c`, following the code as `Thread` does from control `t` through a prefix of the indexed events
    `evs`, comes to control `u`, from which it follows the code through the rest `rest`: an instruction runs from
    the control with the branches that join there closed (`TCtl.atJoin`), and a restart goes on from any control
    `Thread` may restart from (`RestartTCtlOk`), so every step of a thread is one of its visits but those only
    hardware without a row takes: an undeclared register write (row 24), a partial reset and a warm restart (30). -/
inductive Visits (x : Execution) (code : Code) (hw : Hw) (c : Ctx) :
    TCtl → List (Nat × Ev) → TCtl → List (Nat × Ev) → Prop where
  /-- The context is at `t`. -/
  | here {t : TCtl} {evs : List (Nat × Ev)} :
      Thread x code hw c t evs → Visits x code hw c t evs t evs
  /-- An instruction without an event, then on. -/
  | silent {t t' u : TCtl} {ins : Instr} {evs rest : List (Nat × Ev)} (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins → Silent x hw.hash c (nextIndex x evs) (t.atJoin code.joinAt) ins t' →
      x.DomainAt c (nextIndex x evs) dm →
      x.uarchAt (nextIndex x evs) (hw.timingCell dm) = w →
      Visits x code hw c { t' with owed := some ⟨ins, t.view x (nextIndex x evs) ins, t.touchOf x (nextIndex x evs) t'
        ins, hw.timingCell dm, w, false⟩ }
        evs u rest →
      Visits x code hw c t evs u rest
  /-- An instruction with an event, then on. -/
  | emit {t t' u : TCtl} {ins : Instr} {i : Nat} {e : Ev} {evs rest : List (Nat × Ev)} (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins →
      Emits x hw (fun ins' => hw.dur ins' w (t.view x i ins')) c i (t.atJoin code.joinAt) ins e t' → x.DomainAt c i dm →
      x.uarchAt i (hw.timingCell dm) = w →
      Visits x code hw c { t' with owed := some ⟨ins, t.view x i ins, t.touchOf x i t' ins, hw.timingCell dm, w, false⟩
        }
        evs u rest →
      Visits x code hw c t ((i, e) :: evs) u rest
  /-- The tick of the last instruction, then on. -/
  | tick {t u : TCtl} {p : Pending} {i : Nat} {evs rest : List (Nat × Ev)} :
      t.owed = some p → p.ticked = false →
      Visits x code hw c { t with owed := some { p with ticked := true } } evs u rest →
      Visits x code hw c t ((i, .tick c (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs) u rest
  /-- The touch of the last instruction, then on. -/
  | touch {t u : TCtl} {p : Pending} {i : Nat} {evs rest : List (Nat × Ev)} :
      t.owed = some p → p.ticked = true → Visits x code hw c { t with owed := none } evs u rest →
      Visits x code hw c t ((i, .touch c p.cell (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs) u rest
  /-- A transient run, then on. -/
  | spec {t u : TCtl} {i pc n w ds : Nat} {sc : List TChoice} {evs rest : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → x.DomainAt c i dm → pc = t.pc → n ≤ hw.specWindow →
      TransientB x code hw c i [] [] n { t with pc := pc } (x.uarchAt i (hw.timingCell dm)) w ds sc →
      Visits x code hw c t evs u rest →
      Visits x code hw c t ((i, .spec c pc n (hw.timingCell dm) w sc ds) :: evs) u rest
  /-- An answer arrives, then on. -/
  | answer {t u : TCtl} {i : Nat} {m : Message} {evs rest : List (Nat × Ev)} :
      Visits x code hw c t evs u rest → Visits x code hw c t ((i, .recv c m) :: evs) u rest
  /-- A crash or a warm restart, then on from the entry. -/
  | crash {t t0 u : TCtl} {i : Nat} {e : Ev} {evs rest : List (Nat × Ev)} :
      e = .crash ∨ e = .crashWarm → RestartTCtlOk code c t0 → Visits x code hw c t0 evs u rest →
      Visits x code hw c t ((i, e) :: evs) u rest
  /-- A register changes by itself, then on. -/
  | glitch {t u : TCtl} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {evs rest : List (Nat × Ev)} :
      hw.cpuFaults = true → t.owed = none →
      Visits x code hw c { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q } evs u rest →
      Visits x code hw c t ((i, .glitch c t.pc r v h) :: evs) u rest
  | glitchPc {t u : TCtl} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {npc : Nat} {evs rest : List (Nat × Ev)} :
      hw.cpuFaults = true → t.owed = none → npc < 2 ^ 64 →
      Visits x code hw c { t.put r v (t.lab r) with
        cap := fun q => if q = r then h else t.cap q, pc := npc } evs u rest →
      Visits x code hw c t ((i, .glitchPc c t.pc r v h npc) :: evs) u rest
  /-- The context stops, the tick and touch of its stop and answers follow, then a crash or a warm restart,
      then on from the entry (as `Thread.stopCrash`). -/
  | stopCrash {t t0 u : TCtl} {i k : Nat} {e : Ev} {evs rest rest' : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → Ended x hw c dm i t evs →
      e = .crash ∨ e = .crashWarm → RestartTCtlOk code c t0 → Visits x code hw c t0 rest u rest' →
      Visits x code hw c t ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ (k, e) :: rest)) u rest'

/-- The effect class of an event of B, if it has one, as `Step.effect` of the step it reads. -/
def Ev.effect : Ev → Option Effect
  | .alloc .. => some .alloc
  | .allocFresh .. => some .alloc
  | .allocFail .. => some .alloc
  | .free .. => some .free
  | .grant .. => some .grant
  | .share .. => some .share
  | .quarantine .. => some .quarantine
  | .revoke .. => some .revoke
  | .protect .. => some .protect
  | .erase .. => some .erase
  | .persist .. => some .persist
  | .wrap .. => some .wrap
  | .crypto .. => some .crypto
  | .spawn .. => some .spawn
  | .spawnFail .. => some .spawn
  | .join .. => some .join
  | .lockAcquire .. => some .lock
  | .lockWait .. => some .lock
  | .lockRelease .. => some .unlock
  | .send .. => some .send
  | .ask .. => some .ask
  | .switchDomain .. => some .switchDomain
  | .clockRead .. => some .clock
  | .clause .. => some .clause
  | .mark .. => some .mark
  | .require .. => some .require
  | .preempt .. => some .preempt
  | _ => none

/-- Context `c` runs in `x`: it is context `0`, or it was spawned. -/
def Execution.Runs (x : Execution) (c : Ctx) : Prop :=
  c = 0 ∨ ∃ s c₀ d, x.event s = some (.spawn c₀ c d)

/-- The effects of the executions `E` of the code follow the sites of the text, as over machine A: every site is mapped
    to an address, and to one only, and wherever a started context of the program that runs no device comes, in an
    execution in `E`, to an instruction, every event the instruction emits there that has an effect comes from an
    address mapped to a site naming that effect, and at a mapped address the instruction is neither silent nor the end
    of the context, and every event it emits there has an effect its site names. -/
def EffectsFaithfulB (E : Execution → Prop) (code : Code) (hw : Hw) (outside : Ctx → Bool)
    (sites : List (List Effect))
    (siteOf : Nat → Option Nat) (isDevice : Ctx → Bool) : Prop :=
  (∀ s, s < sites.length → ∃ pc, siteOf pc = some s) ∧
  (∀ pc pc' s, siteOf pc = some s → siteOf pc' = some s → pc = pc') ∧
  ∀ x, E x → ∀ c evs u rest ins, outside c = false → isDevice c = false → x.Runs c → x.EventsOf c evs →
    ∀ t0, RestartTCtlOk code c t0 → Visits x code hw c t0 evs u rest → u.owed = none →
    code.instr u.pc = some ins →
    (∀ w i e t' ef, Emits x hw (fun ins' => hw.dur ins' w (u.view x i ins')) c i (u.atJoin code.joinAt) ins e t' →
      e.effect = some ef → ∃ s es, siteOf u.pc = some s ∧ sites[s]? = some es ∧ ef ∈ es) ∧
    (∀ s es, siteOf u.pc = some s → sites[s]? = some es →
      ins ≠ .stop ∧ (∀ t', ¬ Silent x hw.hash c (nextIndex x rest) (u.atJoin code.joinAt) ins t') ∧
      ∀ w i e t', Emits x hw (fun ins' => hw.dur ins' w (u.view x i ins')) c i (u.atJoin code.joinAt) ins e t' →
        ∃ ef, e.effect = some ef ∧ ef ∈ es)

/-- Site `s` is reached in some execution in `E` by a context of the program that runs no device: the context
    executes the instruction there (as A's `SiteReached` takes an act there), not only comes to it. -/
def SiteReachedB (E : Execution → Prop) (code : Code) (hw : Hw) (outside : Ctx → Bool) (siteOf : Nat → Option Nat)
    (isDevice : Ctx → Bool) (s : Nat) : Prop :=
  ∃ x c evs u i e rest ins w t', E x ∧ outside c = false ∧ isDevice c = false ∧ x.Runs c ∧ x.EventsOf c evs ∧
    Visits x code hw c (TCtl.init code c) evs u ((i, e) :: rest) ∧ siteOf u.pc = some s ∧ u.owed = none ∧
    code.instr u.pc = some ins ∧
    Emits x hw (fun ins' => hw.dur ins' w (u.view x i ins')) c i (u.atJoin code.joinAt) ins e t'

end Gabbro.Core.Axiomatic
