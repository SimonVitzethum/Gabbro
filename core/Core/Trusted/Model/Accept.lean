module

public import Core.Trusted.Model.Check

/-
  Acceptance of the model machine. A program is accepted when its run, executed step by step, finishes
  within a fuel bound computed from its length and keeps every rule on the way: in every state exactly
  one context can act (every other one has ended or waits), its instruction neither fails nor runs past
  the end, the reference step it names passes every decided guarantee, and in a persistence domain every
  word equals its durable image, so that a crash is admitted. Because exactly one context can act and the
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

/-- A grant hands a handle to the acting context itself. Handing it to another context would need a
    synchronisation from the grant to the receiver that machine B does not have; until a grant carries one,
    acceptance admits only these. -/
def grantSelf : Step → Bool
  | .grant c d _ _ => decide (c = d)
  | _ => true

/-- The guarantees of the step an event names hold, as decided on the records `k`, and a grant stays with
    the acting context. -/
def eventOk (p : Program) (k : Book) (s : Sys) : Option Ev → Bool
  | some (.visible r) => guardB k p.ctDuration p.budget s.ref r && grantSelf r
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
      (!p.persistent || guardB k p.ctDuration p.budget s.ref .crash) &&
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
