module
public import Core.Trusted.Axiomatic.Thread.Base

/- What the steps of B read from an execution, continued from `Thread.Base`: the newest update a word
  still holds, the bypass list a load may sample, and the runtime conditions on an execution. -/

@[expose] public section
namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref
/-- The event creates a cell at `b`. -/
def allocAt (b : Nat) : Option Ev → Bool
  | some (.alloc _ base ..) => decide (base = b)
  | some (.allocFresh _ base ..) => decide (base = b)
  | _ => false
/-- The extent of the cell the event creates, if it creates one. -/
def allocExtent : Option Ev → Option Nat
  | some (.alloc _ _ size ..) => some size
  | some (.allocFresh _ _ size ..) => some size
  | _ => none
/-- What the contents of the cell the event creates may pass on to: its label, its owner and its kind, if it
    creates one. -/
def allocKey : Option Ev → Option (Nat × Nat × CellKind)
  | some (.alloc _ _ _ _ owner label kind ..) => some (label, owner, kind)
  | some (.allocFresh _ _ _ _ owner label kind ..) => some (label, owner, kind)
  | _ => none
/-- The label, owner and kind of the last cell created at `b` among the first `u` events, if any. -/
def lastKeyAt (evs : List Ev) (b u : Nat) : Option (Nat × Nat × CellKind) :=
  ((List.range u).reverse.find? fun a => allocAt b evs[a]?).bind fun a => allocKey evs[a]?
/-- The contents of a cell with the first label, owner and kind may pass to a cell with the second: the label
    flows, and owner and kind are the same (as A's `Cell.keepsFor`); without a first cell, what an earlier start left
    passes (as in A's `State.keeps`). -/
def keyFlowsInto : Option (Nat × Nat × CellKind) → Option (Nat × Nat × CellKind) → Bool
  | some a, some b => decide (Flows a.1 b.1) && decide (a.2 = b.2) && decide (a.2.2 = b.2.2)
  | none, some _ => true
  | _, none => false
/-- The event at `u` creates the cell of the durable region `dur` and keeps its contents, as A does
    (`State.keeps`): it creates the region, and the last cell created at its base before it, if any, has the
    same owner and kind and a label that flows into its label. -/
def keepsIn (dur : Option (Nat × Nat)) (evs : List Ev) (u : Nat) : Bool :=
  match dur with
  | some (b, n) => allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
      keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?)
  | none => false
/-- The event at `k` has consumed the queued device write `(h, e)` posted at `w` by `k`:
    the identical-entry queue simulation (`identAlive`) no longer holds it after `k`. -/
def consumesEntryAt (evs : List Ev) (h : Handle) (e : Event) (w k : Nat) : Bool :=
  !identAlive (fun j => evs[j]?) e.loc h e w (k + 1)
/-- The drain at `u` of `l` is the drain of the newest queued device write at `l` before it that
    no earlier drain ending it and no crash between it and the drain has consumed or forgotten
    (A's queue: a coalescing drain takes the newest pending write at its word and drops every
    pending write there, a landed drain drops only the named entry, and a crash empties the
    queue), or the drain of the one pending device write a `drainDevTo` names (any pending entry
    at its word, posted writes landing in any order). -/
def drainedAt (evs : List Ev) (l : Nat) (u : Nat) : Bool :=
  match evs[u]? with
  | some (.drainDev l') => decide (l' = l) && (List.range u).any fun w => match evs[w]? with
      | some (.devWrite h' e) => e.kind.writes && decide (e.loc = l) &&
          ((List.range u).all fun w' => match evs[w']? with
            | some (.devWrite h2 e2) => !(decide (w < w') && e2.kind.writes && decide (e2.loc = l) &&
                !((List.range u).any fun k => decide (w' < k) && consumesEntryAt evs h2 e2 w' k))
            | _ => true) &&
          ((List.range u).all fun k => !(decide (w < k) && consumesEntryAt evs h' e w k))
      | _ => false
  | some (.drainDevTo h e _) => e.kind.writes && decide (e.loc = l) &&
      (List.range u).any fun w => match evs[w]? with
      | some (Ev.devWrite h' e') => decide (h' = h) && e'.same e && e'.kind.writes &&
          decide (e'.loc = l) &&
          ((List.range u).all fun k => !(decide (w < k) && consumesEntryAt evs h e w k))
      | _ => false
  | _ => false
/-- The event is no access, or its bytes meet the bytes `p`. -/
def meetsIn (p : Bytes) : Option Ev → Bool
  | some (.access _ e _ _) => e.part.meets p
  | _ => true
/-- The B index of the update a read of the bytes `p` of the word `l` reads from after the events read so far: the
    latest update of one of them that still holds, skipping a creation of the durable cell that keeps its contents
    (under the durable region `dur`); none when there is none and the word holds zero. A queued device write counts
    only once drained. -/
def visibleUpdate (dur : Option (Nat × Nat)) (evs : List Ev) (l : Nat) (p : Bytes := {}) : Option Nat :=
  (List.range evs.length).reverse.find? fun u =>
    (updatesIn evs l u || drainedAt evs l u) && !keepsIn dur evs u && survivesIn evs l u &&
      meetsIn p evs[u]?
/-- The first `n` events of an execution, in order. -/
def Execution.upTo (x : Execution) (n : Nat) : List Ev := (List.range n).filterMap x.event
/-- The entries for the bypass after event `i`, from those before it (`L`): a write adds one for its word, an
    allocation that zeroes its cell and an erasure add one for each word of the cell, each with the context that
    made it, the word, the index of the update and whether a fence of that context came since; a fence marks the
    entries of its context; a crash keeps them (a restart flushes no buffer of the core). -/
def Execution.bypassStep (x : Execution) (i : Nat) (L : List (Ctx × Nat × Nat × Bool)) :
    List (Ctx × Nat × Nat × Bool) :=
  match x.event i with
  | some (.access _ e _ _) => if e.kind.writes then (e.ctx, e.loc, i, false) :: L else L
  | some (.alloc c base size _ _ _ _ _ _ _ _) =>
    if keepsIn x.durRegion (x.upTo (i + 1)) i then L else (List.range size).map (fun k => (c, base + k, i, false)) ++ L
  | some (.allocFresh c base size _ _ _ _ _ _ _ _ _) =>
    if keepsIn x.durRegion (x.upTo (i + 1)) i then L else (List.range size).map (fun k => (c, base + k, i, false)) ++ L
  | some (.erase c h) => ((List.range ((cellSizeIn (x.upTo i) h).getD 0)).map fun k => (c, h.base + k, i, false)) ++ L
  | some (.fence c _) => L.map fun p => if p.1 = c then (p.1, p.2.1, p.2.2.1, true) else p
  | some (.drainDev l) =>
      ((List.range i).reverse.find? fun u => match x.event u with
        | some (.devWrite hh e) => e.kind.writes && decide (e.loc = l) &&
            ((List.range i).all fun k => !(decide (u < k) &&
              !identAlive x.event l hh e u (k + 1)))
        | _ => false).elim L fun u =>
        match x.event u with
        | some (.devWrite _ e) => (e.ctx, l, i, false) :: L
        | _ => L
  | some (.drainDevTo _ e _) => (e.ctx, e.loc, i, false) :: L
  | _ => L
/-- The words held before an update that a load running past newer stores may still see after the first `i`
    events, newest first, as A keeps them (`State.bypass`): the context that updated the word, the word, the
    index of the update and whether a fence of that context came since. -/
def Execution.bypassAt (x : Execution) : Nat → List (Ctx × Nat × Nat × Bool)
  | 0 => []
  | i + 1 => x.bypassStep i (x.bypassAt i)
/-- The event reads every word from the newest update of it that still holds after the events `pre` (as a
    transient run of A reads memory as it is): the read of an access, both words of a comparison, the nonce of
    a cryptographic operation. -/
def Ev.RfVisible (dur : Option (Nat × Nat)) (pre : List Ev) : Ev → Prop
  | .access _ ev _ _ => (ev.kind ≠ .write → ev.rf = visibleUpdate dur pre ev.loc ev.part) ∧
      (ev.kind.writes = true → ev.part ≠ {} → ev.base = visibleUpdate dur pre ev.loc)
  | .ctEq _ a b _ fa fb _ => fa = visibleUpdate dur pre a.base ∧ fb = visibleUpdate dur pre b.base
  | .crypto _ _ nonce _ _ _ nf => nf = nonce.bind fun p => visibleUpdate dur pre p.1
  | _ => True
/-- No answer reaches context `c` at `n`. -/
def AtTick (x : Execution) (c : Ctx) (n : Nat) : Prop := ∀ m, x.event n ≠ some (.recv c m)
/-- An instruction step of context `c` that produces no event but its tick; `n` is the index of the
    context's next event: that tick, as always in a run of A, or an answer that reaches the context before it (or the
    size of the run). An instruction that reads what arrived (`Instr.readsArrival`) reads at its tick: no answer comes
    between (`AtTick`), or the events would not show whether it took the answer, in no order a run of A has. -/
inductive Silent (x : Execution) (hashf : Nat → Nat → Nat) (c : Ctx) (n : Nat) (t : TCtl) : Instr → TCtl → Prop where
  | const (r : Reg) (v : Nat) : Silent x hashf c n t (.const r v) (t.put r v t.ctlLab).next
  | arith (o : ArithOp) (r a b : Reg) : Silent x hashf c n t (.arith o r a b) (t.put r (o.eval (t.reg a) (t.reg b))
    (joinLabel (joinLabel (t.lab a) (t.lab b)) t.ctlLab)).next
  | jump (k : Nat) : Silent x hashf c n t (.jump k) { t with pc := k }
  | branchTaken (r : Reg) (k : Nat) : t.reg r ≠ 0 → Silent x hashf c n t (.branch r k) (t.branched r k)
  | branchNext (r : Reg) (k : Nat) : t.reg r = 0 → Silent x hashf c n t (.branch r k) (t.branched r (t.pc + 1))
  | take (m q : Reg) (j : Nat) (msg : Message) :
      x.event j = some (.recv c msg) → msg.qid = t.reg q → Hb x j n → ¬ x.CrashBetween j n →
      (∀ j' msg', x.event j' = some (.recv c msg') → msg'.qid = t.reg q → Hb x j' n → ¬ x.CrashBetween j' n →
        j' = j ∨ Hb x j' j) → ¬ x.OpenAsk n c (t.reg q) → AtTick x c n →
      Silent x hashf c n t (.take m q) { t with
        msg := fun r => if r = m then some (j, msg) else t.msg r,
        msgLab := fun r => if r = m then joinLabel (t.lab q) t.ctlLab else t.msgLab r,
        pc := t.pc + 1 }
  | takeNone (m q : Reg) :
      (x.OpenAsk n c (t.reg q) ∨ ∀ j msg, x.event j = some (.recv c msg) → msg.qid = t.reg q → Hb x j n →
        x.CrashBetween j n) → AtTick x c n →
      Silent x hashf c n t (.take m q) { t with
        msg := fun r => if r = m then none else t.msg r,
        msgLab := fun r => if r = m then joinLabel (t.lab q) t.ctlLab else t.msgLab r,
        pc := t.pc + 1 }
  | hash (r a b : Reg) :
      Silent x hashf c n t (.hash r a b) (t.put r (hashf (t.reg a) (t.reg b)) (joinLabel (joinLabel (t.lab a) (t.lab b))
        t.ctlLab)).next
  | msgPresent (r m : Reg) :
      Silent x hashf c n t (.msgPresent r m) (t.put r (if (t.msg m).isSome then 1 else 0) (joinLabel (t.msgLab m)
        t.ctlLab)).next
  | msgPayload (r m : Reg) :
      Silent x hashf c n t (.msgPayload r m) (t.put r ((t.msg m).elim 0 fun p => p.2.payload) (joinLabel (joinLabel
        ((t.msg m).elim 0 fun p => p.2.label) (t.msgLab m)) t.ctlLab)).next
  | pick (k i : Reg) : AtTick x c n →
      Silent x hashf c n t (.pick k i)
        { t with cap := fun r => if r = k then ((x.heldList c n)[t.reg i]?).getD noHandle else t.cap r, capLab := fun r
          => if r = k then joinLabel (joinLabel (t.lab i) t.ctlLab) (x.shapeAt n) else t.capLab r, pc := t.pc + 1 }
  | flushTiming : Silent x hashf c n t .flushTiming t.next
/-- The index of the next event of a list, or the size of the run when there is none. -/
def nextIndex (x : Execution) : List (Nat × Ev) → Nat
  | [] => x.size
  | (i, _) :: _ => i
/-- The choice `ch` of a transient run of context `c` at event `i` fits where the run stands, as A's
    `TChoice.Fits`, with the bypass B reads off its events. -/
def _root_.Gabbro.Core.Ref.TChoice.FitsB (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (i : Nat) (fw : List (Nat ×
  Nat)) (t : TCtl) :
    TChoice → Prop
  | .step => ∃ ins, code.instr t.pc = some ins ∧ ins.transient hw.specBarrier hw.specFollowsCode = true ∧
      ins.passable = false
  | .stale idx => ∃ r k off order ty width c' l' j f, code.instr t.pc = some (.load r k off order ty width) ∧
      (x.bypassAt i)[idx]? = some (c', l', j, f) ∧
        ((c' = c ∧ l' = t.addr k off ∧ hw.storeBypass = true ∧ (f = true → hw.specBarrier = false)) ∨ hw.bufferSampling
          = true)
  | .redirect pc' => (hw.specFollowsCode = true ∧ hw.rsbSafe = true ∧ hw.bhiSafe = true) →
      (∃ r tg, code.instr t.pc = some (.branch r tg) ∧ (pc' = tg ∨ pc' = t.pc + 1)) ∨
        ∃ tg, code.instr t.pc = some (.jump tg) ∧ pc' = t.pc + 1
  | .forward idx => ∃ r k off order ty width a' v, code.instr t.pc = some (.load r k off order ty width) ∧
      fw[idx]? = some (a', v) ∧ (a' = t.addr k off ∨ hw.storeBypass = true)
  | .pass => ∃ ins, code.instr t.pc = some ins ∧ (ins.passable = true ∨ ∃ d, ins = .switchDomain d)
  | .alloc _ => (∃ k size label kind purpose layout exec,
      code.instr t.pc = some (.alloc k size label kind purpose layout exec)) ∨
      (∃ k st size label kind purpose layout exec,
        code.instr t.pc = some (.allocS k st size label kind purpose layout exec)) ∨
      ∃ k st pages label use, code.instr t.pc = some (.allocP k st pages label use)
  | .current _ => (∃ r k off order ty width, code.instr t.pc = some (.load r k off order ty width)) ∧
      (hw.bufferSampling = true ∨ hw.specFollowsCode = false)
  | .regSample _ _ => (∃ r k off order ty width, code.instr t.pc = some (.load r k off order ty width)) ∧
      (hw.bufferSampling = true ∨ hw.specFollowsCode = false)
  | .divStale _ _ => (∃ r a b, code.instr t.pc = some (.arith .div r a b) ∨
      code.instr t.pc = some (.arith .mod r a b)) ∧
      (hw.bufferSampling = true ∨ hw.specFollowsCode = false ∨ hw.divStaleSafe = false)
/-- What may follow the end (event `i`) of a context in domain `dm` from control `t` before a crash: the tick and the
    touch of its stop, once each, and answers that still arrive. Stop runs at `i`: its time and what it reads are
    those there, as of every instruction (`Pending`); its touch changes what it finds. The touch is the ended leg's: it
    reads the control the context ends with cleared (`TCtl.cleared`, as A's `stop` hands over
    `l.cleared`), so what follows the end sees no register of the ended thread. -/
def StopTail (x : Execution) (hw : Hw) (c : Ctx) (dm i : Nat) (t : TCtl) (evs : List (Nat × Ev)) : Prop :=
  (∀ p ∈ evs, (∃ m, p.2 = .recv c m) ∨
    p.2 = .tick c (hw.dur .stop (x.uarchAt i (hw.timingCell dm)) (t.view x i .stop)) false ∨
    p.2 = .touch c (hw.timingCell dm) (hw.touch (x.uarchAt p.1 (hw.timingCell dm)) .stop
      (t.touchOf x i t.cleared .stop))) ∧
  (∀ p ∈ evs, ∀ q ∈ evs, (∃ d r, p.2 = .tick c d r) → (∃ d r, q.2 = .tick c d r) → p.1 = q.1) ∧
  (∀ p ∈ evs, ∀ q ∈ evs, (∃ a b, p.2 = .touch c a b) → (∃ a b, q.2 = .touch c a b) → p.1 = q.1)
/-- The ended leg over B's controls: what may follow the end (event `i`) of context `c` from control
    `t` is `StopTail` from `t`, whose touch reads `t.cleared` — the ended thread's registers
    are empty to everything after its end (a preempted thread runs no more either, but
    keeps its control, and `undRegRead`'s row gate alone protects it). -/
def Ended (x : Execution) (hw : Hw) (c : Ctx) (dm i : Nat) (t : TCtl) (evs : List (Nat × Ev)) : Prop :=
  StopTail x hw c dm i t evs
/-- `evs` lists the events of context `c` and the crashes with their indices, in happens-before order. -/
def Execution.EventsOf (x : Execution) (c : Ctx) (evs : List (Nat × Ev)) : Prop :=
  (∀ i e, x.event i = some e → ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → (i, e) ∈ evs) ∧
  (∀ p ∈ evs, x.event p.1 = some p.2 ∧ ((p.2.ctx = c ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm)) ∧
  evs.Pairwise fun p q => Hb x p.1 q.1
/-- Event `i` is a sequentially consistent access. -/
def Execution.IsSc (x : Execution) (i : Nat) : Prop :=
  ∃ h e a d, x.event i = some (.access h e a d) ∧ e.order = .sc
/-- `v` is the latest sequentially consistent write of a byte `p` of the word `l` before event `j` in the order `S` that
no crash lies after. -/
def Execution.LatestScWrite (x : Execution) (S : Nat → Nat → Prop) (l j v : Nat) (p : Bytes := {}) : Prop :=
  x.IsSc v ∧ x.WritesAt v l ∧ x.Meets v p ∧ S v j ∧ ¬ x.CrashBetween v j ∧
    ∀ v', x.IsSc v' → x.WritesAt v' l → x.Meets v' p → S v v' → S v' j → x.CrashBetween v' j
/-- Event `i` is a sequentially consistent access or a write of an outside party. -/
def Execution.IsScOrOutside (x : Execution) (outside : Ctx → Bool) (i : Nat) : Prop :=
  x.IsSc i ∨ ∃ h e a d, x.event i = some (.access h e a d) ∧ e.kind = .write ∧ outside e.ctx = true
/-- `v` is the last write to a byte `p` of `l` before `j` in the order `S` among the events `P`, with no crash after
it. -/
def Execution.LatestWriteIn (x : Execution) (P : Nat → Prop) (S : Nat → Nat → Prop) (l j v : Nat) (p : Bytes := {}) :
    Prop :=
  P v ∧ x.WritesAt v l ∧ x.Meets v p ∧ S v j ∧ ¬ x.CrashBetween v j ∧
    ∀ v', P v' → x.WritesAt v' l → x.Meets v' p → S v v' → S v' j → x.CrashBetween v' j
/-- Multi-copy atomicity: the sequentially consistent accesses and the writes of outside parties lie in one order that
extends happens-before; a sequentially consistent read reads the last of them before it in that order, or another
    write that does not happen before that one; and a sequentially consistent read that reads no write has none of
    them before it
    since the last crash, so no two contexts see two writes in different orders and no context reads a location
    backwards. -/
def Execution.MultiCopyAtomic (x : Execution) (outside : Ctx → Bool) : Prop :=
  ∃ S : Nat → Nat → Prop, (∀ i, ¬ S i i) ∧ (∀ i j k, S i j → S j k → S i k) ∧
    (∀ i j, x.IsScOrOutside outside i → x.IsScOrOutside outside j → i ≠ j → S i j ∨ S j i) ∧
    (∀ i j, x.IsScOrOutside outside i → x.IsScOrOutside outside j → Hb x i j → S i j) ∧
    (∀ j h e a d w v, x.event j = some (.access h e a d) → e.order = .sc → e.kind ≠ .write → e.rf = some w →
      x.LatestWriteIn (x.IsScOrOutside outside) S e.loc j v e.part →
        w = v ∨ (¬ x.IsScOrOutside outside w ∧ ¬ Hb x w v)) ∧
    ∀ j h e a d v, x.event j = some (.access h e a d) → e.order = .sc → e.kind ≠ .write → e.rf = none →
      x.IsScOrOutside outside v → x.WritesAt v e.loc → x.Meets v e.part → S v j → x.CrashBetween v j
/-- The runtime of the language as part of an execution: allocations are fresh in range and generation, a read returns
an update that may still hold and sees none
    that certainly holds after it, a lock has one holder, a crash is ordered with every event, the waits for one lock
    are ordered, a lock goes to its waiters in the
    order they came, a sequentially consistent read reads the last sequentially consistent write before it or a write
    of another order that does not happen before that one, read-modify-writes are atomic, the writes of parts of one
word lie in one line, and a crash leaves one memory. -/
structure Runtime (x : Execution) : Prop where
  disjoint : Disjoint x
  freshGen : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
    x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂)
      →
      False
  readsFrom : ReadsFromReal x
  coherent : ∀ j h e a d w, x.event j = some (.access h e a d) → e.rf = some w →
    x.Survives w e.loc j ∧ ∀ u, x.Updates u e.loc → x.Meets u e.part → Hb x w u → Hb x u j →
      ¬ x.SurelySurvives u e.loc j
  lockExclusive : LockExclusive x
  fresh : ∀ j h e a d, x.event j = some (.access h e a d) → e.kind ≠ .write → e.rf = none →
    ∀ u, x.Updates u e.loc → x.Meets u e.part → Hb x u j → ¬ x.SurelySurvives u e.loc j
  crashTotal : ∀ k i, (x.event k = some .crash ∨ x.event k = some .crashWarm) → i < x.size → i ≠ k → Hb x i k ∨ Hb x k i
  waitsOrdered : ∀ i j c c' l, x.event i = some (.lockWait c l) → x.event j = some (.lockWait c' l) → i ≠ j →
    Hb x i j ∨ Hb x j i
  lockFifo : ∀ w₁ w₂ a₂ c₁ c₂ l r₂, x.event w₁ = some (.lockWait c₁ l) → x.event w₂ = some (.lockWait c₂ l) →
    c₁ ≠ c₂ → Hb x w₁ w₂ → x.event a₂ = some (.lockAcquire c₂ l r₂) → Hb x w₂ a₂ → ¬ x.CrashBetween w₁ a₂ →
    ∃ a₁ r₁, x.event a₁ = some (.lockAcquire c₁ l r₁) ∧ Hb x w₁ a₁ ∧ Hb x a₁ a₂
  scOrder : ∃ S : Nat → Nat → Prop, (∀ i, ¬ S i i) ∧ (∀ i j k, S i j → S j k → S i k) ∧
    (∀ i j, x.IsSc i → x.IsSc j → i ≠ j → S i j ∨ S j i) ∧ (∀ i j, x.IsSc i → x.IsSc j → Hb x i j → S i j) ∧
    (∀ j h e a d w v, x.event j = some (.access h e a d) → e.order = .sc → e.kind ≠ .write → e.rf = some w →
      x.LatestScWrite S e.loc j v e.part → w = v ∨ (¬ x.IsSc w ∧ ¬ Hb x w v)) ∧
    ∀ j h e a d v, x.event j = some (.access h e a d) → e.order = .sc → e.kind ≠ .write → e.rf = none →
      x.IsSc v → x.WritesAt v e.loc → x.Meets v e.part → S v j → x.CrashBetween v j
  /-- Read-modify-writes are atomic: two of one location that share a byte and read from the same update, or both from
    the start word, are one event or a crash lies between them. -/
  rmwAtomic : ∀ i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂, x.event i = some (.access h₁ e₁ a₁ d₁) →
    x.event j = some (.access h₂ e₂ a₂ d₂) → e₁.kind = .rmw → e₂.kind = .rmw → e₁.loc = e₂.loc →
      e₁.part.meets e₂.part = true → e₁.rf = e₂.rf → i = j ∨ x.CrashBetween i j ∨ x.CrashBetween j i
    /-- A context is joined only once it has ended in the same start: every join has an end or a forced exit of the
    joined context before it with no crash between (so
      it synchronises with the join, `Sw`). -/
  joinEnded : ∀ j c c', x.event j = some (.join c c') → ∃ e shp, (x.event e = some (.endCtx c' shp) ∨
    ∃ c₀ hs shp, x.event e = some (.preempt c₀ c' hs shp)) ∧ e < j ∧ ∀ k, e < k →
      k < j → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm
  /-- A context acquires a lock only after waiting for it since its last acquisition and the last crash. -/
  waitBeforeAcquire : ∀ a c l r, x.event a = some (.lockAcquire c l r) →
    ∃ w, x.event w = some (.lockWait c l) ∧ Hb x w a ∧ ¬ x.CrashBetween w a ∧
      ∀ k r', x.event k = some (.lockAcquire c l r') → Hb x w k → ¬ Hb x k a
    /-- A context waits for a lock once per acquisition: between two of its waits lies an acquisition or a crash. -/
  waitOnce : ∀ w₁ w₂ c l, x.event w₁ = some (.lockWait c l) → x.event w₂ = some (.lockWait c l) → Hb x w₁ w₂ →
    x.CrashBetween w₁ w₂ ∨ ∃ a r, x.event a = some (.lockAcquire c l r) ∧ Hb x w₁ a ∧ Hb x a w₂
  /-- The writes of parts of a word lie in one line. -/
  partsInLine : x.PartsInLine
  /-- A crash leaves one memory for all that is read after it. -/
  leavesOne : x.LeavesOne

/-- Faithful reads over B (machine A's `Faithful`): a read naming no source reads the start word and no
    happens-before update certainly survives to it; a read naming its source names a surviving update with
    none certainly surviving between it and the read (`Runtime.coherent`). Coherence alone excludes a
    stale read: if a newer write of a byte it reads happens-before the read, the read cannot name the older update. A
    write of a part of a word leaves the other bytes (`Execution.PartsInLine`). -/
def FaithfulB (x : Execution) : Prop :=
  (∀ j h e a d, x.event j = some (.access h e a d) → e.kind = .read → e.rf = none →
    e.value = e.part.keep (x.seedVal e.loc) ∧
      ∀ u, x.Updates u e.loc → x.Meets u e.part → Hb x u j → ¬ x.SurelySurvives u e.loc j) ∧
  (∀ j h e a d w, x.event j = some (.access h e a d) → e.rf = some w →
    x.Survives w e.loc j ∧ ∀ u, x.Updates u e.loc → x.Meets u e.part → Hb x w u → Hb x u j →
      ¬ x.SurelySurvives u e.loc j) ∧
  x.PartsInLine

/-- A forced exit silences its victim that is no outside party (`ExecutionOf`'s silence clauses verbatim):
    after the forced exit, the victim's own events until the next crash are only answers arriving, clock
    jumps and its partial reset; before it, its last event stands at an instruction boundary (its touch, a
    transient run or a hardware register change) unless only answers arrived since it. -/
def PreemptSilent (x : Execution) (outside : Ctx → Bool) : Prop :=
  ∀ c, outside c = false → ∃ evs, x.EventsOf c evs ∧
    (∀ j c₀ hs shp, x.event j = some (.preempt c₀ c hs shp) → ∀ p ∈ evs, j < p.1 →
      (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ p.2 = .crashWarm ∨
      (∃ k, j < k ∧ k < p.1 ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm)) ∨
      (∃ c' d, p.2 = .clockJump c' d) ∨ p.2 = .resetDev c) ∧
    ∀ j c₀ hs shp, x.event j = some (.preempt c₀ c hs shp) → ∀ p ∈ evs, p.1 < j →
      (∀ q ∈ evs, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
      (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ p.2 = .crashWarm ∨ (∃ cell w, p.2 = .touch c cell w) ∨
      (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨ (∃ pc r v h, p.2 = .glitch c pc r v h) ∨
      (∃ pc r v h npc, p.2 = .glitchPc c pc r v h npc) ∨ p.2 = .resetDev c ∨
      ∃ c' d, p.2 = .clockJump c' d

end Gabbro.Core.Axiomatic
