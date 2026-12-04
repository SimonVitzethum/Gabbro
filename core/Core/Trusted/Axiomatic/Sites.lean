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
    `evs`, comes to control `u`, from which it follows the code through the rest `rest`. -/
inductive Visits (x : Execution) (code : Code) (dur : Instr → Nat → View → Nat) (hashf : Nat → Nat → Nat)
    (glitches : Bool) (c : Ctx) : TCtl → List (Nat × Ev) → TCtl → List (Nat × Ev) → Prop where
  /-- The context is at `t`. -/
  | here {t : TCtl} {evs : List (Nat × Ev)} :
      Thread x code dur hashf glitches c t evs → Visits x code dur hashf glitches c t evs t evs
  /-- An instruction without an event, then on. -/
  | silent {t t' u : TCtl} {ins : Instr} {evs rest : List (Nat × Ev)} (w : Nat) :
      t.owed = none → code.instr t.pc = some ins → Silent x hashf c (nextIndex x evs) t ins t' →
      Visits x code dur hashf glitches c { t' with owed := some (dur ins w ⟨t.pc, t.reg, t.touchAddr ins⟩) } evs
        u rest →
      Visits x code dur hashf glitches c t evs u rest
  /-- An instruction with an event, then on. -/
  | emit {t t' u : TCtl} {ins : Instr} {i : Nat} {e : Ev} {evs rest : List (Nat × Ev)} (w : Nat) :
      t.owed = none → code.instr t.pc = some ins →
      Emits x (fun ins' => dur ins' w ⟨t.pc, t.reg, t.touchAddr ins'⟩) c i t ins e t' →
      Visits x code dur hashf glitches c { t' with owed := some (dur ins w ⟨t.pc, t.reg, t.touchAddr ins⟩) } evs
        u rest →
      Visits x code dur hashf glitches c t ((i, e) :: evs) u rest
  /-- The tick of the last instruction, then on. -/
  | tick {t u : TCtl} {i d : Nat} {evs rest : List (Nat × Ev)} :
      t.owed = some d → Visits x code dur hashf glitches c { t with owed := none } evs u rest →
      Visits x code dur hashf glitches c t ((i, .tick c d) :: evs) u rest
  /-- An answer arrives, then on. -/
  | answer {t u : TCtl} {i : Nat} {m : Message} {evs rest : List (Nat × Ev)} :
      Visits x code dur hashf glitches c t evs u rest →
      Visits x code dur hashf glitches c t ((i, .recv c m) :: evs) u rest
  /-- A fault of the memory, then on. -/
  | fault {t u : TCtl} {i l v : Nat} {evs rest : List (Nat × Ev)} :
      Visits x code dur hashf glitches c t evs u rest →
      Visits x code dur hashf glitches c t ((i, .fault l v) :: evs) u rest
  /-- A crash, then on from the entry. -/
  | crash {t u : TCtl} {i : Nat} {evs rest : List (Nat × Ev)} :
      Visits x code dur hashf glitches c (TCtl.init code c) evs u rest →
      Visits x code dur hashf glitches c t ((i, .crash) :: evs) u rest
  /-- A register changes by itself, then on. -/
  | glitch {t u : TCtl} {r : Reg} {v : Nat} {h : Handle} {evs rest : List (Nat × Ev)} :
      glitches = true →
      Visits x code dur hashf glitches c
        { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q } evs u rest →
      Visits x code dur hashf glitches c t evs u rest

/-- The effect class of an event of B, if it has one, as `Step.effect` of the step it reads. -/
def Ev.effect : Ev → Option Effect
  | .alloc .. => some .alloc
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
  | .join .. => some .join
  | .lockAcquire .. => some .lock
  | .lockWait .. => some .lock
  | .lockRelease .. => some .unlock
  | .send .. => some .send
  | .ask .. => some .ask
  | .switchDomain .. => some .switchDomain
  | .clockRead .. => some .clock
  | _ => none

/-- Context `c` runs in `x`: it is context `0`, or it was spawned. -/
def Execution.Runs (x : Execution) (c : Ctx) : Prop :=
  c = 0 ∨ ∃ s c₀ d, x.event s = some (.spawn c₀ c d)

/-- The effects of the executions `E` of the code follow the sites of the text, as over machine A: every site
    is mapped to an address, and wherever a started context of the program that runs no device comes, in an
    execution in `E`, to an instruction, every event the instruction emits there that has an effect comes from
    an address mapped to a site naming that effect, and at a mapped address the instruction is neither silent
    nor the end of the context, and every event it emits there has an effect its site names. -/
def EffectsFaithfulB (E : Execution → Prop) (code : Code) (dur : Instr → Nat → View → Nat)
    (hashf : Nat → Nat → Nat) (glitches : Bool) (outside : Ctx → Bool) (sites : List (List Effect))
    (siteOf : Nat → Option Nat) (isDevice : Ctx → Bool) : Prop :=
  (∀ s, s < sites.length → ∃ pc, siteOf pc = some s) ∧
  ∀ x, E x → ∀ c evs u rest ins, outside c = false → isDevice c = false → x.Runs c → x.EventsOf c evs →
    Visits x code dur hashf glitches c (TCtl.init code c) evs u rest → u.owed = none →
    code.instr u.pc = some ins →
    (∀ w i e t' ef, Emits x (fun ins' => dur ins' w ⟨u.pc, u.reg, u.touchAddr ins'⟩) c i u ins e t' →
      e.effect = some ef → ∃ s es, siteOf u.pc = some s ∧ sites[s]? = some es ∧ ef ∈ es) ∧
    (∀ s es, siteOf u.pc = some s → sites[s]? = some es →
      ins ≠ .stop ∧ (∀ t', ¬ Silent x hashf c (nextIndex x rest) u ins t') ∧
      ∀ w i e t', Emits x (fun ins' => dur ins' w ⟨u.pc, u.reg, u.touchAddr ins'⟩) c i u ins e t' →
        ∃ ef, e.effect = some ef ∧ ef ∈ es)

end Gabbro.Core.Axiomatic
