module

public import Core.Trusted.Code
public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Axiomatic.OfEvents

/-
  The reading of a run of machine A as a run of machine B, and the statement that B does not admit too
  little: every run of A that keeps A's guarantees, crashes included, read event by event, is an execution of
  B of the same code. The reading is part of the trusted base: the goal names it. A step becomes the event
  of the same kind; an allocation gets the generation and the owner A gives it; a read names the latest
  update of its word that still holds (every crash since kept it); an effect authorised by an answer names the B index of the newest receipt of that answer by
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

/-- The kind of a cell of A as a kind of B: an executable data cell is code. -/
def toCellKind (k : Kind) (exec : Bool) : CellKind :=
  (match k with
  | .data => CellKind.data
  | .key => .key
  | .nonce => .nonce).withExec exec

/-- The B index of the newest receipt of the message `m` by context `c` among the events read so far. -/
def answerIndex (evs : List Ev) (c : Ctx) (m : Msg) : Option Nat :=
  (List.range evs.length).reverse.find? fun k => match evs[k]? with
    | some (.recv c' m') => decide (c' = c) && decide (m' = toMessage m)
    | _ => false

/-- The size of the cell an event allocates, if it allocates the cell of the handle `h`. -/
def allocSize (h : Handle) : Ev → Option Nat
  | .alloc _ base size gen _ _ _ _ _ _ => if base = h.base ∧ gen = h.gen then some size else none
  | _ => none

/-- The size of the cell of the handle `h`, from the allocation among the events read so far that created it. -/
def cellSizeIn (evs : List Ev) (h : Handle) : Option Nat := evs.findSome? (allocSize h)

/-- The cell of the handle `h` covers the word `l`, as the events read so far created it. -/
def coversIn (evs : List Ev) (h : Handle) (l : Loc) : Bool :=
  match cellSizeIn evs h with
  | some size => decide (h.base ≤ l) && decide (l < h.base + size)
  | none => false

/-- The event `e` sets the word `l` to zero: an allocation or an erasure of a cell that covers it. -/
def zeroesIn (evs : List Ev) (l : Loc) : Option Ev → Bool
  | some (.alloc _ base size _ _ _ _ _ _ _) => decide (base ≤ l) && decide (l < base + size)
  | some (.erase _ h) => coversIn evs h l
  | _ => false

/-- The event `e` is a fault of the word `l`. -/
def faultsIn (l : Loc) : Option Ev → Bool
  | some (.fault l' _) => decide (l' = l)
  | _ => false

/-- The event `e` sets the word `l` and its durable contents at once: a zeroing or a fault. -/
def setsIn (evs : List Ev) (l : Loc) (e : Option Ev) : Bool := zeroesIn evs l e || faultsIn l e

/-- The event `e` updates the word `l`: it writes `l`, or sets it with its durable contents. -/
def updatesIn (evs : List Ev) (l : Loc) : Option Ev → Bool
  | some (.access _ e _ _) => e.kind.writes && decide (e.loc = l)
  | e => setsIn evs l e

/-- The event `e` makes the word `l` durable: a persist of a cell that covers it. -/
def persistsIn (evs : List Ev) (l : Loc) : Option Ev → Bool
  | some (.persist _ h) => coversIn evs h l
  | some (.writeBack l') => decide (l' = l)
  | _ => false

/-- Whether the event `e` is a crash. -/
def isCrash : Option Ev → Bool
  | some .crash => true
  | _ => false

/-- The update at `u` of the word `l` still holds after the events read so far: it set the word to zero,
    or every crash after it comes after a persist of the word after it. -/
def survivesIn (evs : List Ev) (l : Loc) (u : Nat) : Bool :=
  setsIn evs l evs[u]? ||
    (List.range evs.length).all fun k => !(decide (u < k) && isCrash evs[k]?) ||
      (List.range k).any fun p => decide (u < p) && persistsIn evs l evs[p]?

/-- The event creates a cell at `b`. -/
def allocAt (b : Nat) : Option Ev → Bool
  | some (.alloc _ base ..) => decide (base = b)
  | _ => false

/-- The extent of the cell the event creates, if it creates one. -/
def allocExtent : Option Ev → Option Nat
  | some (.alloc _ _ size ..) => some size
  | _ => none

/-- What the contents of the cell the event creates may pass on to: its label, its owner and its kind, if it
    creates one. -/
def allocKey : Option Ev → Option (Nat × Nat × CellKind)
  | some (.alloc _ _ _ _ owner label kind ..) => some (label, owner, kind)
  | _ => none

/-- The label, owner and kind A records for a cell, as B reads them. -/
def cellKey (cell : Cell) : Nat × Nat × CellKind := (cell.label, cell.owner, toCellKind cell.kind cell.exec)

/-- The label, owner and kind of the last cell created at `b` among the first `u` events, if any. -/
def lastKeyAt (evs : List Ev) (b u : Nat) : Option (Nat × Nat × CellKind) :=
  ((List.range u).reverse.find? fun a => allocAt b evs[a]?).bind fun a => allocKey evs[a]?

/-- The contents of a cell with the first label, owner and kind may pass to a cell with the second: the label
    flows, and owner and kind are the same (as A's `Cell.keepsFor`). -/
def keyFlowsInto : Option (Nat × Nat × CellKind) → Option (Nat × Nat × CellKind) → Bool
  | some a, some b => decide (Flows a.1 b.1) && decide (a.2 = b.2)
  | _, _ => false

/-- The event at `u` creates the cell of the durable region `dur` again and keeps its contents, as A does
    (`State.keeps`): it creates the region, and the last cell created at its base before it has the same owner
    and kind and a label that flows into its label. -/
def keepsIn (dur : Option (Nat × Nat)) (evs : List Ev) (u : Nat) : Bool :=
  match dur with
  | some (b, n) => allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
      keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?)
  | none => false

/-- The B index of the update a read of the word `l` reads from after the events read so far: the latest
    update of `l` that still holds, skipping a creation of the durable cell that keeps its contents (under the
    durable region `dur`); none when there is none and the word holds zero. -/
def visibleUpdate (dur : Option (Nat × Nat)) (evs : List Ev) (l : Loc) : Option Nat :=
  (List.range evs.length).reverse.find? fun u =>
    updatesIn evs l evs[u]? && !keepsIn dur evs u && survivesIn evs l u

/-- One step of A, in the state `s` before it and after the events `evs`, as an event of B. -/
def readStep (s : State) (evs : List Ev) : Step → Ev
  | .fault l v => .fault l v
  | .writeBack l => .writeBack l
  | .lockWait c l => .lockWait c l
  | .alloc c base size label kind purpose dur layout exec =>
      .alloc c base size ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c) label (toCellKind kind exec) purpose dur
        layout
  | .free c via dur => .free c (toHandle via) dur
  | .access c via ev authBy dur =>
      .access (toHandle via) { ev with rf := if ev.kind = .write then none else visibleUpdate s.durRegion evs ev.loc }
        (authBy.bind (answerIndex evs c)) dur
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
        (nonce.bind fun n => visibleUpdate s.durRegion evs n)
  | .wrap c key dest => .wrap c (toHandle key) dest
  | .lockAcquire c l rank => .lockAcquire c l rank
  | .lockRelease c l => .lockRelease c l
  | .ask c q => .ask c q
  | .ctEq c a b dur => .ctEq c (toHandle a) (toHandle b) dur (visibleUpdate s.durRegion evs a.loc)
      (visibleUpdate s.durRegion evs b.loc)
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
  | .tick c d => .tick c d
  | .touch c cell w => .touch c cell w
  | .spec c pc n cell w => .spec c pc n cell w
  | .noise cell w => .noise cell w
  | .glitch c pc r v cap => .glitch c pc r v (toHandle cap)
  | .preempt c c' => .preempt c c' ((s.held c').map toHandle)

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
    RunGuarantees decl (State.empty dom dur) (emitted CEv.emit es) →
    ExecutionOf code hw decl.outside decl.device dom
      (Execution.ofList (readRun (State.empty dom dur) [] (emitted CEv.emit es)) dom dur)

end Gabbro.Core.AB
