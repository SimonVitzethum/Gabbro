module

public import Core.Trusted.Model.Check

/-
  Acceptance of the model machine. A program is accepted when its run, executed step by step, finishes
  within a fuel bound computed from its length and keeps every rule on the way: in every state exactly
  one context can act (every other one has ended or waits), its instruction neither fails nor runs past
  the end, the reference step it names passes every decided guarantee, and in a persistence domain every
  word equals its durable image and no second context was ever started, so that a crash is admitted
  (a crash orders only after the events of context `0`). Because exactly one context can act and the
  answers of the outside are the program's input stream, this run is the only run of the program, up to
  crashes that change nothing. Acceptance is a proposition about a Boolean computation, so it is
  decidable (`Accepted.decidable`); that an accepted program never makes an error step and never gets
  stuck is proved in `Trusted/Proofs/Model/Progress`.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

/-- What a context can do in a state: nothing (not started or ended), wait, fail, or act with an event
    leading to a successor state. -/
inductive View where
  | idle
  | waits
  | bad
  | acts (e : Option Ev) (t : Sys)

/-- What context `c` of program `p` can do in state `s`. -/
def ctxView (p : Program) (s : Sys) (c : Ctx) : View :=
  match s.ctxs c with
  | none => .idle
  | some cs =>
      if cs.done = true then .idle else
      match p.code[cs.pc]? with
      | none => .bad
      | some (.op o) =>
          match opOutcome s c cs (p.inputs s.taken) o with
          | .go r ctxs next =>
              .acts (some (.visible r))
                { ref := Step.apply s.ref r, ctxs := ctxs, next := next, halted := false,
                  taken := s.taken + o.inputs }
          | .fail => .bad
          | .wait => .waits
      | some i =>
          match stepLocal cs i with
          | some cs' => .acts none { s with ctxs := upd s.ctxs c (some cs') }
          | none => .waits

/-- The views of the started contexts `0, …, s.next - 1`. -/
def views (p : Program) (s : Sys) : List (Ctx × View) :=
  (List.range s.next).map fun c => (c, ctxView p s c)

/-- The contexts that act, with their event and successor. -/
def actors : List (Ctx × View) → List (Ctx × Option Ev × Sys)
  | [] => []
  | (c, .acts e t) :: rest => (c, e, t) :: actors rest
  | _ :: rest => actors rest

/-- Some context fails or runs past the end. -/
def anyBad (vs : List (Ctx × View)) : Bool :=
  vs.any fun v => match v.2 with | .bad => true | _ => false

/-- Every context has ended or was never started: nobody waits. -/
def allIdle (vs : List (Ctx × View)) : Bool :=
  vs.all fun v => match v.2 with | .idle => true | _ => false

/-- The rules acceptance adds where machines A and B would still differ, so that the run read as events
    of B is consistent: a grant stays with the acting context and cites no answer (B has no synchronisation
    from a grant to another receiver); a lock is acquired only when free and at most once; an allocation is not empty, takes a
    fresh base and overlaps no earlier allocation; no access or send cites an answer and an access is an event of
    its own context; a join waits for an ended context; a barrier group has one member; a jump goes to a target
    its own context declared; a domain switch leaves no secret cell of the domain; a take-back and a
    device phase change go through a public cell and a usable handle, a wrap writes into a cell of the acting
    context, a spawned context keeps the domain it starts in
    and was not started before. -/
def admittedStep (k : Book) (s : State) : Step → Bool
  | .grant c d _ a => decide (c = d) && a.isNone
  | .lockAcquire _ l _ => decide (s.locks l = none) && decide (l ∉ k.lockNames)
  | .alloc _ base size .. => decide (0 < size) && decide (base ∉ k.allocs) && k.allocs.all fun b => optAllB (s.cells b) fun cell =>
      decide (b + cell.size ≤ base ∨ base + size ≤ b)
  | .access c _ ev a _ => a.isNone && decide (ev.ctx = c)
  | .join _ c' => s.ended c'
  | .send _ _ _ _ a => a.isNone
  | .barrier c g => decide (s.groupMembers g = [c])
  | .arrive c g => decide (s.groupMembers g = [c])
  | .jump c t => decide ((c, t) ∈ k.declares)
  | .switchDomain c _ => k.allocs.all fun b => optAllB (s.cells b) fun cell =>
      decide (cell.owner = s.dom c → cell.label = 0)
  | .takeBack c via => usableB s c via && optAllB (s.cells via.loc) fun cell => decide (cell.label = 0)
  | .devicePhase c dev _ => (s.held c).any fun cap => usableB s c cap && decide (cap.loc = dev ∧ cap.write = true)
  | .wrap c _ dest => (s.held c).any fun cap => usableB s c cap && decide (cap.loc = dest)
  | .spawn _ c' d => decide (d = s.dom c') && decide (c' ∉ k.started)
  | _ => true

/-- The rules of `admittedStep`; every step but a crash is made by a started context that has not ended,
    and a crash comes only while context `0` is the only context ever started. -/
def admitted (k : Book) (s : State) (r : Step) : Bool :=
  (match r with
    | .crash => decide (k.started = [0])
    | _ => decide (r.ctx ∈ k.started) && !s.ended r.ctx) && admittedStep k s r

/-- The guarantees of the step an event names hold, as decided on the records `k`, and the step keeps the
    rules of `admitted`. -/
def eventOk (p : Program) (k : Book) (s : Sys) : Option Ev → Bool
  | some (.visible r) => guardB k p.ctDuration p.budget s.ref r && admitted k s.ref r
  | some .error => false
  | none => true

/-- The records after an event. -/
def Book.after (k : Book) : Option Ev → Book
  | some (.visible r) => k.update r
  | _ => k

/-- The run of `p` from `s` with records `k` and fuel `n` keeps every rule and ends with every context
    ended; a state in which nobody acts while somebody waits is a deadlock and rejected. -/
def runOk (p : Program) : Nat → Sys → Book → Bool
  | 0, _, _ => false
  | n + 1, s, k =>
      !s.halted &&
      (!p.persistent || (guardB k p.ctDuration p.budget s.ref .crash && admitted k s.ref .crash)) &&
      !anyBad (views p s) &&
      match actors (views p s) with
      | [] => allIdle (views p s)
      | [(_, e, t)] => eventOk p k s e && runOk p n t (k.after e)
      | _ => false

/-- The fuel of a program: enough for every context of a program without backward jumps. -/
def Program.fuel (p : Program) : Nat := (p.code.length + 1) * 2 ^ (p.code.length + 1)

/-- A program is accepted when its run keeps every rule within its fuel. -/
def Accepted (p : Program) : Prop := runOk p p.fuel (Sys.init p) Book.empty = true

/-- Acceptance is decidable: it is the value of a Boolean computation. -/
instance Accepted.decidable (p : Program) : Decidable (Accepted p) :=
  inferInstanceAs (Decidable (runOk p p.fuel (Sys.init p) Book.empty = true))

end Gabbro.Core.Model
