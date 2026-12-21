module

public import Core.Trusted.Code
public import Core.Trusted.Runs.CodeTransient
public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Axiomatic.Thread.Exec
public import Core.Trusted.Axiomatic.OfEvents

/-
  The reading of a run of machine A as a run of machine B, and the statement that B does not admit too little: every run
  of A that keeps A's guarantees, crashes included, read event by event, is an execution of B of the same code. The
  reading is part of the trusted base: the goal names it. A step becomes the event of the same kind; an allocation gets
  the generation and the owner A gives it; a read names the latest update of its word that still holds (every crash
  since kept it); an effect authorised by an answer names the B index of the newest receipt of that answer by its
  context; a nonce is read with its value.
 -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A handle of A as a handle of B. -/
def toHandle (cap : Cap) : Handle := ⟨cap.loc, cap.gen, cap.write⟩

/-- A message of A as a message of B. -/
def toMessage (m : Msg) : Message := ⟨m.qid, m.label, m.payload⟩

/-- The kind of a cell of A as a kind of B: an executable data cell is code. -/
def toCellKind (k : Kind) (exec : Bool) : CellKind :=
  (match k with
  | .data => CellKind.data
  | .key => .key
  | .nonce => .nonce).withExec exec

/-- The B index of the newest receipt of the message `m` by context `c` among the events read so far;
    for the phantom answer (payload `2 ^ 64`, which no receipt bears) the index just past the events
    read so far, which `AuthIdx` accepts at any index past the citing event (see there), so the reading
    of a phantom-citing step is an event of B, as the phantom itself is in A. -/
def answerIndex (evs : List Ev) (c : Ctx) (m : Msg) : Option Nat :=
  let found : Option Nat := (List.range evs.length).reverse.find? fun k => match evs[k]? with
    | some (.recv c' m') => decide (c' = c) && decide (m' = toMessage m)
    | _ => false
  match found with
  | some k => some k
  | none => if m.payload = 2 ^ 64 then some (evs.length + 1) else none

/-- One step of A, in the state `s` before it and after the events `evs`, as an event of B. -/
def readStep (s : State) (evs : List Ev) : Step → Ev
  | .fault l v => .fault l v
  | .writeBack l => .writeBack l
  | .lockWait c l => .lockWait c l
  | .alloc c base size label kind purpose dur layout exec shp =>
      .alloc c base size ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c) label (toCellKind kind exec) purpose
        dur
        layout shp
  | .allocFresh c base size label kind purpose dur layout exec shp content =>
      .allocFresh c base size ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c) label
        (toCellKind kind exec) purpose
        dur
        layout shp content
  | .clockJump c d => .clockJump c d
  | .resetDev d => .resetDev d
  | .allocFail c size label kind purpose dur layout exec owner shp =>
      .allocFail c size label (toCellKind kind exec) purpose dur layout exec owner shp
  | .free c via dur shp => .free c (toHandle via) dur shp
  | .access c via ev authBy dur =>
      .access (toHandle via) { ev with rf := if ev.kind = .write then none else visibleUpdate s.durRegion evs ev.loc }
        (authBy.bind (answerIndex evs c)) dur
  | .send c m channel released authBy =>
      .send c (toMessage m) channel released (authBy.bind (answerIndex evs c))
  | .recv c m => .recv c (toMessage m)
  | .grant c d cap authBy shp => .grant c d (toHandle cap) (authBy.bind (answerIndex evs c)) shp
  | .quarantine c via shp => .quarantine c (toHandle via) shp
  | .endCtx c shp => .endCtx c shp
  | .spawn c c' d => .spawn c c' d
  | .join c c' => .join c c'
  | .switchDomain c d shp => .switchDomain c d shp
  | .clockRead c o => .clockRead c o
  | .crypto c key nonce purpose algoFrom dur =>
      .crypto c (toHandle key) (nonce.map fun n => (n, s.word n)) purpose (algoFrom.bind (answerIndex evs c)) dur
        (nonce.bind fun n => visibleUpdate s.durRegion evs n)
  | .wrap c key dest => .wrap c (toHandle key) dest
  | .lockAcquire c l rank => .lockAcquire c l rank
  | .lockRelease c l => .lockRelease c l
  | .ask c q => .ask c q
  | .ctEq c a b dur => .ctEq c (toHandle a) (toHandle b) dur (visibleUpdate s.durRegion evs a.loc)
      (visibleUpdate s.durRegion evs b.loc)
  | .protect c via shp => .protect c (toHandle via) shp
  | .fence c o => .fence c o
  | .revoke c via shp => .revoke c (toHandle via) shp
  | .erase c via => .erase c (toHandle via)
  | .mark c p => .mark c p
  | .require c p => .require c p
  | .persist c via => .persist c (toHandle via)
  | .crash => .crash
  | .crashWarm => .crashWarm
  | .clause c holds => .clause c holds
  | .share c d cap shp => .share c d (toHandle cap) shp
  | .tick c d rd => .tick c d rd
  | .touch c cell w => .touch c cell w
  | .spec c pc n cell w sc ds => .spec c pc n cell w sc ds
  | .noise cell w => .noise cell w
  | .glitch c pc r v cap => .glitch c pc r v (toHandle cap)
  | .preempt c c' shp => .preempt c c' ((s.held c').map toHandle) shp
  | .devWrite c via ev => .devWrite (toHandle via) ev
  | .drainDev l => .drainDev l
  | .drainDevTo c via ev v => .drainDevTo (toHandle via) ev v
  | .flushDev c loc gen => .flushDev c loc gen
  | .undRead l => .undRead l (s.word l)
  | .undWrite l v => .undWrite l v
  | .undReg c pc r v cap npc => .undSet c pc r v (toHandle cap) npc
  | .copyOut l => .copyOut l (s.word l)
  | .physObs l => .physObs l (s.word l)
  | .restore _ => .restore
  | .undRegRead c r v => .undRegRead c r v
  | .aliasPage virt phys size => .aliasPage virt phys size
  | .physObsCF c pc nxt => .physObsCF c pc nxt
  | .hwFlip k v => .hwFlip k v
  | .fork _ => .fork
  | .glitchPc c pc r v cap npc => .glitchPc c pc r v (toHandle cap) npc

/-- A run of A from state `s`, read after the events `evs`. -/
def readRun : State → List Ev → Run → List Ev
  | _, evs, [] => evs
  | s, evs, r :: rs => readRun (r.apply s) (evs ++ [readStep s evs r]) rs

/-- Every run of A that keeps A's guarantees, crashes included, read as events, is an execution of B of the
    same code under the same hardware choice and the same durable region: B admits at least what A runs. -/
def ARunsAreBExecutionsAussage : Prop :=
  ∀ (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (dur : Option (Nat × Nat))
    (es : List (Option CEv)) (u : CSys),
    ReachesBy (CStep code decl hw) (codeInit code dom dur) es u →
    RunGuarantees decl (State.empty dom dur) (emitted CEv.emit es) hw →
    hw.dmaCoherent = true →
    ExecutionOf code hw decl.outside decl.device decl.clearance dom
      (Execution.ofList (readRun (State.empty dom dur) [] (emitted CEv.emit es)) dom dur)

end Gabbro.Core.AB
