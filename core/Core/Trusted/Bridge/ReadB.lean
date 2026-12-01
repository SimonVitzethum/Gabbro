module

public import Core.Trusted.Model.Accept
public import Core.Trusted.Axiomatic

/-
  Bridge B: how a run of the model machine is read as an execution of machine B, and the statement that
  this reading is consistent. A run emits a reference run (`Ref.Run`); each of its steps becomes one event
  of B. What B records explicitly and `Ref` keeps in its state is taken from the reference state before
  the step: the generation and owner of a new cell, the value of a nonce, the round of a barrier, and the
  event indices of the write a read reads from and of the answer an effect cites. A spawned context starts
  in the domain its spawn names. Nothing here decides or checks anything.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A handle of `Ref` as a handle of B. -/
def toHandle (cap : Cap) : Handle := ⟨cap.loc, cap.gen, cap.write, cap.rights⟩

/-- A cell kind of `Ref` as a cell kind of B. -/
def toKind : Kind → CellKind
  | .data => .data
  | .key => .key
  | .nonce => .nonce
  | .device => .device

/-- A message of `Ref` as a message of B. -/
def toMessage (m : Msg) : Message := ⟨m.qid, m.label, m.payload⟩

/-- What the reading remembers of the run so far: the reference state, the event indices of the
    accesses in order, and the event index of every received answer. -/
structure Reader where
  state : State
  accesses : List Nat
  answers : List (Nat × Msg)

/-- The event index of the latest receipt of the answer `a`. -/
def Reader.answerIndex (rd : Reader) (a : Msg) : Option Nat :=
  (rd.answers.filter fun x => decide (x.2 = a)).getLast?.map Prod.fst

/-- The event of B that the step `r` of `Ref` stands for, read with the memory `rd` of the run so far. -/
def Reader.event (rd : Reader) : Step → Ev
  | .alloc c base size label kind purpose dur =>
      .alloc c base size ((rd.state.cells base).elim 0 fun cell => cell.gen + 1) (rd.state.dom c) label
        (toKind kind) purpose dur
  | .free c via dur => .free c (toHandle via) dur
  | .access _ via ev authBy dur =>
      .access (toHandle via) { ev with rf := ev.rf.bind fun k => rd.accesses[k]? }
        (authBy.bind rd.answerIndex) dur
  | .send c m channel released authBy => .send c (toMessage m) channel released (authBy.bind rd.answerIndex)
  | .recv c m => .recv c (toMessage m)
  | .grant c d cap authBy => .grant c d (toHandle cap) (authBy.bind rd.answerIndex)
  | .quarantine c via => .quarantine c (toHandle via)
  | .endCtx c => .endCtx c
  | .spawn c c' d => .spawn c c' d
  | .join c c' => .join c c'
  | .switchDomain c d => .switchDomain c d
  | .clockRead c o => .clockRead c o
  | .crypto c key nonce purpose algoFrom dur =>
      .crypto c (toHandle key) (nonce.map fun n => (n, rd.state.word n)) purpose (algoFrom.bind rd.answerIndex) dur
  | .wrap c key dest => .wrap c (toHandle key) dest
  | .lockAcquire c l rank => .lockAcquire c l rank
  | .lockRelease c l => .lockRelease c l
  | .ask c qid => .ask c qid
  | .devicePhase c dev phase => .devicePhase c dev phase
  | .suspend c => .suspend c
  | .resume c core => .resume c core
  | .stopCore c core => .stopCore c core
  | .persist c via => .persist c (toHandle via)
  | .crash => .crash
  | .ctEq c a b dur => .ctEq c a b dur
  | .barrier c g => .barrier c g (rd.state.passed g c)
  | .protect c via rights => .protect c (toHandle via) rights
  | .declare c s => .declare c s
  | .jump c s => .jump c s
  | .fence c order => .fence c order
  | .revoke c via => .revoke c (toHandle via)
  | .erase c via => .erase c (toHandle via)
  | .takeBack c via => .takeBack c (toHandle via)
  | .arrive c g => .arrive c g (rd.state.arrived g c)

/-- The memory of the reading after the step `r`, which became the event with index `i`. -/
def Reader.next (rd : Reader) (i : Nat) (r : Step) : Reader where
  state := Step.apply rd.state r
  accesses := match r with
    | .access .. => rd.accesses ++ [i]
    | _ => rd.accesses
  answers := match r with
    | .recv _ m => rd.answers ++ [(i, m)]
    | _ => rd.answers

/-- The events of a reference run from index `i` on, read with the memory `rd`. -/
def readEvents : Reader → Nat → Run → List Ev
  | _, _, [] => []
  | rd, i, r :: rest => rd.event r :: readEvents (rd.next i r) (i + 1) rest

/-- The domain a context starts in: the domain its spawn names, or `dom0` for a context nobody spawned. -/
def startDomain (dom0 : Domain) (run : Run) (c : Ctx) : Domain :=
  match run.find? (fun r => match r with | .spawn _ c' _ => decide (c' = c) | _ => false) with
  | some (.spawn _ _ d) => d
  | _ => dom0

/-- The execution of B that a reference run of program `p` is read as. -/
def readB (p : Model.Program) (run : Run) : Execution :=
  Execution.ofList (readEvents ⟨(Model.Sys.init p).ref, [], []⟩ 0 run) (startDomain p.dom0 run) p.groups

/-- Bridge B: every finite run of an accepted program, read as events, is a consistent execution of B with
    the program's declared comparison duration and budgets. -/
def BridgeB : Prop :=
  ∀ p, Model.Accepted p → ∀ {es u}, ReachesBy (Model.MStep p) (Model.Sys.init p) es u →
    Consistent (readB p (emitted Model.emit es)) p.ctDuration p.budget

end Gabbro.Core.Bridge
