module

public import Core.Trusted.Realization
public import Core.Trusted.Axiomatic

/-
  How a run of machine A is read as an execution of machine B. Each step of a reference run becomes one
  event of B. What B records explicitly and A keeps in its state is taken from the state of A before the
  step: the generation and owner of a new cell, the value of a nonce, and the event indices of the write a
  read reads from and of the answer an effect cites. Every context starts in the domain the start state
  gives it. Nothing here decides or checks anything and nothing is specific to a machine.
-/

@[expose] public section

namespace Gabbro.Core.Reading

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A handle of A as a handle of B. -/
def toHandle (cap : Cap) : Handle := ⟨cap.loc, cap.gen, cap.write, cap.rights⟩

/-- A cell kind of A as a cell kind of B. -/
def toKind : Kind → CellKind
  | .data => .data
  | .key => .key
  | .nonce => .nonce

/-- A message of A as a message of B. -/
def toMessage (m : Msg) : Message := ⟨m.qid, m.label, m.payload⟩

/-- What the reading remembers of the run so far: the state of A, the event indices of the accesses in
    order, and the event index, receiver and content of every received answer. -/
structure Reader where
  state : State
  accesses : List Nat
  answers : List (Nat × Ctx × Msg)

/-- The event index of the latest receipt of the answer `a` by the context `c`. -/
def Reader.answerIndex (rd : Reader) (c : Ctx) (a : Msg) : Option Nat :=
  (rd.answers.filter fun x => decide (x.2.1 = c ∧ x.2.2 = a)).getLast?.map Prod.fst

/-- The event of B that the step `r` of A stands for, read with the memory `rd` of the run so far. -/
def Reader.event (rd : Reader) : Step → Ev
  | .alloc c base size label kind purpose dur layout exec =>
      .alloc c base size ((rd.state.cells base).elim 0 fun cell => cell.gen + 1) (rd.state.dom c) label
        (toKind kind) purpose dur
  | .free c via dur => .free c (toHandle via) dur
  | .access c via ev authBy dur =>
      .access (toHandle via) { ev with rf := ev.rf.bind fun k => rd.accesses[k]? }
        (authBy.bind (rd.answerIndex c)) dur
  | .send c m channel released authBy =>
      .send c (toMessage m) channel released (authBy.bind (rd.answerIndex c))
  | .recv c m => .recv c (toMessage m)
  | .grant c d cap authBy => .grant c d (toHandle cap) (authBy.bind (rd.answerIndex c))
  | .quarantine c via => .quarantine c (toHandle via)
  | .endCtx c => .endCtx c
  | .spawn c c' d => .spawn c c' d
  | .join c c' => .join c c'
  | .switchDomain c d => .switchDomain c d
  | .clockRead c o => .clockRead c o
  | .crypto c key nonce purpose algoFrom dur =>
      .crypto c (toHandle key) (nonce.map fun n => (n, rd.state.word n)) purpose
        (algoFrom.bind (rd.answerIndex c)) dur
  | .wrap c key dest => .wrap c (toHandle key) dest
  | .lockAcquire c l rank => .lockAcquire c l rank
  | .lockRelease c l => .lockRelease c l
  | .ask c qid => .ask c qid
  | .ctEq c a b dur => .ctEq c a b dur
  | .protect c via rights => .protect c (toHandle via) rights
  | .fence c order => .fence c order
  | .revoke c via => .revoke c (toHandle via)
  | .erase c via => .erase c (toHandle via)
  | .mark c p => .mark c p
  | .require c p => .require c p
  | .persist c via => .persist c (toHandle via)
  | .crash => .crash
  | .clause c id holds => .clause c id holds
  | .bound c kind used limit => .bound c kind used limit

/-- The memory of the reading after the step `r`, which became the event with index `i`. -/
def Reader.next (rd : Reader) (i : Nat) (r : Step) : Reader where
  state := Step.apply rd.state r
  accesses := match r with
    | .access .. => rd.accesses ++ [i]
    | _ => rd.accesses
  answers := match r with
    | .recv c m => rd.answers ++ [(i, c, m)]
    | _ => rd.answers

/-- The events of a reference run from index `i` on, read with the memory `rd`. -/
def readEvents : Reader → Nat → Run → List Ev
  | _, _, [] => []
  | rd, i, r :: rest => rd.event r :: readEvents (rd.next i r) (i + 1) rest

/-- The execution of B that a reference run from the state `init` is read as. -/
def readB (init : State) (run : Run) : Execution :=
  Execution.ofList (readEvents ⟨init, [], []⟩ 0 run) init.dom

end Gabbro.Core.Reading
