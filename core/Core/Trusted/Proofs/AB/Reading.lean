module

public import Core.Trusted.Code
public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Axiomatic.OfEvents

/-
  The reading of a run of machine A as a run of machine B, and the statement that B does not admit too
  little: every crash-free run of A that keeps A's guarantees, read event by event, is an execution of B of
  the same code. The reading is not trusted; it exists only for this statement. A step becomes the event of
  the same kind; an allocation gets the generation and the owner A gives it; a read names the B index of the
  write A names; an effect authorised by an answer names the B index of the newest receipt of that answer by
  its context; a nonce is read with its value.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A handle of A as a handle of B. -/
def toHandle (cap : Cap) : Handle := ⟨cap.loc, cap.gen, cap.write, cap.rights⟩

/-- A message of A as a message of B. -/
def toMessage (m : Msg) : Message := ⟨m.qid, m.label, m.payload⟩

/-- The kind of a cell of A as a kind of B. -/
def toCellKind : Kind → CellKind
  | .data => .data
  | .key => .key
  | .nonce => .nonce

/-- The B index of the newest receipt of the message `m` by context `c` among the events read so far. -/
def answerIndex (evs : List Ev) (c : Ctx) (m : Msg) : Option Nat :=
  (List.range evs.length).reverse.find? fun k => match evs[k]? with
    | some (.recv c' m') => decide (c' = c) && decide (m' = toMessage m)
    | _ => false

/-- Whether an event of B is an access. -/
def isAccess : Ev → Bool
  | .access .. => true
  | _ => false

/-- Whether the event at index `j` of the events read so far is an access. -/
def accessAt (evs : List Ev) (j : Nat) : Bool := (evs[j]?.map isAccess).getD false

/-- The B indices of the access events among the events read so far, in order. -/
def accessIndices (evs : List Ev) : List Nat := (List.range evs.length).filter (accessAt evs)

/-- The B index of the `k`-th access event among the events read so far. -/
def accessIndex (evs : List Ev) (k : Nat) : Option Nat := (accessIndices evs)[k]?

/-- One step of A, in the state `s` before it and after the events `evs`, as an event of B. -/
def readStep (s : State) (evs : List Ev) : Step → Ev
  | .alloc c base size label kind purpose dur _ _ =>
      .alloc c base size ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c) label (toCellKind kind) purpose dur
  | .free c via dur => .free c (toHandle via) dur
  | .access c via ev authBy dur =>
      .access (toHandle via) { ev with rf := ev.rf.bind (accessIndex evs) } (authBy.bind (answerIndex evs c)) dur
  | .send c m channel released authBy =>
      .send c (toMessage m) channel released (authBy.bind (answerIndex evs c))
  | .recv c m => .recv c (toMessage m)
  | .grant c d cap authBy => .grant c d (toHandle cap) (authBy.bind (answerIndex evs c))
  | .quarantine c via => .quarantine c (toHandle via)
  | .endCtx c => .endCtx c
  | .spawn c c' d => .spawn c c' d
  | .join c c' => .join c c'
  | .switchDomain c d => .switchDomain c d
  | .clockRead c o => .clockRead c o
  | .crypto c key nonce purpose algoFrom dur =>
      .crypto c (toHandle key) (nonce.map fun n => (n, s.word n)) purpose (algoFrom.bind (answerIndex evs c)) dur
  | .wrap c key dest => .wrap c (toHandle key) dest
  | .lockAcquire c l rank => .lockAcquire c l rank
  | .lockRelease c l => .lockRelease c l
  | .ask c q => .ask c q
  | .ctEq c a b dur => .ctEq c a.loc b.loc dur
  | .protect c via rights => .protect c (toHandle via) rights
  | .fence c o => .fence c o
  | .revoke c via => .revoke c (toHandle via)
  | .erase c via => .erase c (toHandle via)
  | .mark c p => .mark c p
  | .require c p => .require c p
  | .persist c via => .persist c (toHandle via)
  | .crash => .crash
  | .clause c holds => .clause c holds
  | .share c d cap => .share c d (toHandle cap)

/-- A run of A from state `s`, read after the events `evs`. -/
def readRun : State → List Ev → Run → List Ev
  | _, evs, [] => evs
  | s, evs, r :: rs => readRun (r.apply s) (evs ++ [readStep s evs r]) rs

/-- Every crash-free run of A that keeps A's guarantees, read as events, is an execution of B of the same
    code under the same hardware choice: B admits at least what A runs. -/
def ARunsAreBExecutionsAussage : Prop :=
  ∀ (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (es : List (Option CEv)) (u : CSys),
    ReachesBy (CStep code decl hw) (codeInit code dom) es u →
    (∀ r ∈ emitted CEv.emit es, r ≠ .crash) →
    RunGuarantees decl (State.empty dom) (emitted CEv.emit es) →
    ExecutionOf code hw.dur hw.hash decl.outside hw.confined dom
      (Execution.ofList (readRun (State.empty dom) [] (emitted CEv.emit es)) dom)

end Gabbro.Core.AB
