module

public import Core.Trusted.Instr
public import Core.Trusted.RunGuarantees
public import Core.Trusted.Platform.Hardware
public import Core.Trusted.Runs.CodeOutside

/- Machine A executes code. The state of a run is the reference state together with the control of every context: its
  address and its registers. Every instruction has one fixed meaning: it performs at most one reference step, the step
  the instruction names with the values in its registers, and moves the address on. Nothing is guarded: an access
  through a handle the context does not hold, a lock taken at a wrong rank, a key read as data — each is executed and
  shows as a violated guarantee of its step. The runtime parts of the language are fixed here too: an allocation takes
  an address range that overlaps no cell still in use, a load returns the current word (sequentially consistent) and
  names the write it read when that write still holds the word, and a lock is taken only when it is free and in the
  order of the tickets its waiters drew. The outside acts between steps as `OutsideStep` states (`CodeOutside`); the
  hardware may execute code transiently, changing only the timing cell (`CodeTransient`), and the outside may set every
  timing cell it shares at any time. -/

@[expose] public section

namespace Gabbro.Core.Ref


/-- The handle an empty handle register holds: read-only and with no rights; it grants nothing a context does not hold
    already (an allocation at address zero, generation zero, shares its address and generation). -/
def noCap : Cap := { loc := 0, gen := 0, write := false }

/-- The control of context `c` at its entry. -/
def Ctl.init (code : Code) (c : Ctx) : Ctl :=
  { pc := code.entry c, reg := fun _ => 0, cap := fun _ => noCap, msg := fun _ => none, lab := fun _ => 0,
    rel := fun _ => false }

/-- The entry control with unknown provenance: every number and handle register at the top label
    (`1 <<< 64`), values zero. A register a program overwrites (`Ctl.set` at the open-control label,
    which is `0` before any branch) loses the top label; one it reads first carries it into every
    step, branch and store that uses it, so boot-code contents never pass as public data. -/
def Ctl.freeInit (code : Code) (c : Ctx) : Ctl :=
  { Ctl.init code c with lab := fun _ => 1 <<< 64, capLab := fun _ => 1 <<< 64 }

/-- The controls a loader may hand over at a start: every context at its entry, number registers any word `< 2 ^ 64`,
    handle registers any handle with location `< 2 ^ 64` (generations unbounded), all at the top label (`1 <<< 64`):
    unknown provenance is top, never public. No declarable public entry parameter: no text form hands a register over at
    a declared label, so a public boot argument must arrive by a declared answer or memory. Remaining bookkeeping
    canonical (no answer taken, no open branch, no release value): a loader forges no release/answer authority, but a
    value it leaves is marked unknown-origin, and reading a register before writing it branches/sends/stores at top
    label. -/
def AdmissibleCtlOne (code : Code) (c : Ctx) (l : Ctl) : Prop :=
  l.pc = code.entry c ∧ (∀ r, l.lab r = 1 <<< 64 ∧ l.capLab r = 1 <<< 64 ∧
    l.msgLab r = 0 ∧ l.rel r = false ∧ l.msg r = none ∧ l.taken r = 0 ∧
    l.reg r < 2 ^ 64 ∧ (l.cap r).loc < 2 ^ 64) ∧ l.ctl = []

/-- The controls a loader may hand over at a start: every context admissible (`AdmissibleCtlOne`). -/
def AdmissibleCtl (code : Code) (ctl : Ctx → Ctl) : Prop :=
  ∀ c, AdmissibleCtlOne code c (ctl c)

/-- Continue at the next address. -/
def Ctl.next (l : Ctl) : Ctl := { l with pc := l.pc + 1 }

/-- The control after protecting handle register `k`: continue at the next address, and every register of this context
    holding a copy of the same cell (same `loc` and `gen`) now holds its read-only copy, as the reference state's held
    list does; registers of other contexts are untouched (they are other controls), and a copy another context holds by
    grant or share is untouched. -/
def Ctl.protectNext (l : Ctl) (k : Reg) : Ctl :=
  { l.next with cap := fun r =>
      if (l.cap r).loc = (l.cap k).loc ∧ (l.cap r).gen = (l.cap k).gen
        then { l.cap r with write := false } else l.cap r }

/-- The control after a domain switch: the next instruction, with every register empty (no value, label, handle or
    message of the old domain stays in a register; data passes between domains only through memory). -/
def Ctl.cleared (l : Ctl) : Ctl :=
  { pc := l.pc + 1, reg := fun _ => 0, cap := fun _ => noCap, msg := fun _ => none, lab := fun _ => 0,
    rel := fun _ => false }

/-- Set a register to a value of label `lb`, a word: the register keeps its low 64 bits, as the hardware does; it is no
result of a release function. -/
def Ctl.set (l : Ctl) (r : Reg) (v lb : Nat) : Ctl :=
  { l with reg := upd l.reg r (v % 2 ^ 64), lab := upd l.lab r lb, rel := upd l.rel r false }

/-- Set a register to the result `v` of a release function (where `rel` says so), of label `lb`. -/
def Ctl.setRel (l : Ctl) (r : Reg) (v lb : Nat) (rel : Bool := true) : Ctl :=
  { l.set r v lb with rel := upd l.rel r rel }

/-- The label of the open control: every branch not yet joined. -/
def Ctl.ctlLab (l : Ctl) : Nat := l.ctl.foldl (fun a e => a ||| e.1) 0

/-- The control after a branch on `r` to `t`: the branch's label opens on the control. -/
def Ctl.branched (l : Ctl) (r : Reg) (t : Nat) : Ctl :=
  { l with pc := t, ctl := (l.lab r ||| ((l.ctl.find? fun e => e.2 == l.pc).map Prod.fst).getD 0, l.pc) ::
      l.ctl.filter fun e => e.2 != l.pc }

/-- Put a handle into a handle register and continue at the next address. -/
def Ctl.withCap (l : Ctl) (k : Reg) (cap : Cap) : Ctl := { l with cap := upd l.cap k cap, pc := l.pc + 1 }

/-- The label of the handle in handle register `k`. -/
def Ctl.withCapLab (l : Ctl) (k : Reg) (cl : Nat) : Ctl := { l with capLab := upd l.capLab k cl }

/-- The kind of an allocation from its number. -/
def kindOf : Nat → Kind
  | 0 => .data
  | 1 => .key
  | _ => .nonce

/-- The index of the last event that writes `l`, if any. -/
def lastWriteAt (es : List Event) (l : Loc) : Option Nat :=
  (List.range es.length).reverse.find? fun i =>
    match es[i]? with
    | some e => e.kind.writes && decide (e.loc = l)
    | none => false

/-- The write a load of `l` reads from: the last write of `l`, while it still holds the current word. -/
def readsFrom (s : State) (l : Loc) : Option Nat :=
  match lastWriteAt s.events l with
  | some i => if (s.events[i]?.map Event.value) = some (s.word l) then some i else none
  | none => none

/-- The newest answer to question `q` that context `c` received. -/
def newestReceived (s : State) (c : Ctx) (q : Nat) : Option Msg :=
  ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = q)).getLast?).map Prod.snd

/-- Context `c` has an open question `q`: in this start it asked `q` more often than answers to `q` reached it. Every
    answer counts, one that came before the question or came twice too: it is there for the next question. -/
def openAsk (s : State) (c : Ctx) (q : Nat) : Prop :=
  s.received.countP (fun p => p.1 == c && p.2.qid == q) < s.askedBy.count (c, q)

open Classical in
/-- What a take of question `q` shows context `c`: nothing while the question is open, else the newest answer. A
    question never asked shows what arrived, as the messages of a link. -/
noncomputable def shownAnswer (s : State) (c : Ctx) (q : Nat) : Option Msg :=
  if openAsk s c q then none else newestReceived s c q

/-- The answer an effect cites as its authority: the newest answer to the question in the register `q` that context `c`
    received, or, when the instruction names a question register (`some q`) but no answer to it has arrived, a phantom
    answer no receipt carries (payload `2 ^ 64`, which no receipt bears), so an effect citing a missing answer fails
    provenance and currency visibly instead of passing unauthorised. -/
def authMsg (s : State) (c : Ctx) (l : Ctl) : Option Reg → Option Msg
  | none => none
  | some q => (newestReceived s c (l.reg q)).getD ⟨l.reg q, 0, 2 ^ 64⟩

/-- The code is closed: every address an instruction can pass control to holds an instruction, so no run
    falls off the end, into a header or blank line, or behind a jump into nothing. -/
def Code.Closed (code : Code) : Prop := ∀ pc i, code.instr pc = some i → ∀ t ∈ i.succs pc, code.instr t ≠ none

/-- The control at its address with the branches that join there closed. -/
noncomputable def Ctl.atJoin (code : Code) (l : Ctl) : Ctl :=
  { l with ctl := l.ctl.filter fun e => code.joinAt e.2 != some l.pc }

/-- The address an access through handle register `k` and offset register `off` names, modulo `2 ^ 64`. -/
def Ctl.addr (l : Ctl) (k off : Reg) : Loc := wrapLoc ((l.cap k).loc + l.reg off)

/-- The meaning of one instruction of context `c` with control `l` in reference state `s`: the reference step it
    performs (`none`: no step) and the control after it. `d` is the hardware's duration of the instruction and `tl` are
    the steps the clock of `c` goes by (`State.clockTicks`). -/
inductive Exec (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) : Instr → Option Step → Ctl →
  Prop where
  | const (r : Reg) (n : Nat) : Exec hw s c l d tl (.const r n) none (l.set r n l.ctlLab).next
  | arith (o : ArithOp) (r : Reg) (a : Reg) (b : Reg) : Exec hw s c l d tl (.arith o r a b) none (l.set r (o.eval (l.reg
    a) (l.reg b)) (joinLabel (joinLabel (l.lab a) (l.lab b)) l.ctlLab)).next
  | jump (t : Nat) : Exec hw s c l d tl (.jump t) none { l with pc := t }
  | branchTaken (r : Reg) (t : Nat) : l.reg r ≠ 0 → Exec hw s c l d tl (.branch r t) none (l.branched r t)
  | branchNext (r : Reg) (t : Nat) : l.reg r = 0 → Exec hw s c l d tl (.branch r t) none (l.branched r (l.pc + 1))
  | alloc (k : Reg) (size : Reg) (label : Nat) (kind : Nat) (purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec :
    Bool) (base : Nat) :
      0 < l.reg size →
      (0 < l.reg size → l.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + l.reg size ≤ b) →
      (∀ cell, s.cells base = some cell → cell.state = .freed) → base + l.reg size ≤ 2 ^ 64 →
      (∀ b n, s.durRegion = some (b, n) → base + l.reg size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ l.reg size = n)) →
      Exec hw s c l d tl (.alloc k size label kind purpose layout exec)
        (some (.alloc c base (l.reg size) label (kindOf kind) purpose d layout exec
          (joinLabel (l.lab size) l.ctlLab)))
        ((l.withCap k ⟨base, (s.cells base).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab k
          (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab))
  /-- A free adds to the memory shape the label of the freed cell, of its handle and of the open control: which cell
      is freed decides where a later allocation fits, and a handle may name a cell chosen by a secret (the order
      of grants decides `pick`). A quarantine or revoke adds the same (they take the handle from its place in the
      held list, which decides `pick`); a preempt adds the labels of the cells of the handles it passes on, of the
      victim and of the open control; the end of a context and a change of domain add the open control (they empty
      the held list). A crash frees every cell and keeps the shape label. -/
  | free (k : Reg) : Exec hw s c l d tl (.free k)
      (some (.free c (l.cap k) d (joinLabel (joinLabel (cellLabel s (l.cap k)) (l.capLab k)) l.ctlLab))) l.next
  | load (r : Reg) (k : Reg) (off : Reg) (order : Order) (ty : Nat) (width : Nat) :
      Exec hw s c l d tl (.load r k off order ty width)
        (some (.access c (l.cap k) ⟨c, .read, l.addr k off, order, s.word (l.addr k off),
          readsFrom s (l.addr k off), width, ty, 0⟩ none d))
        (l.set r (s.word (l.addr k off))
          (joinLabel (joinLabel (s.wordLabel (l.cap k) (l.addr k off)) (l.lab off)) (joinLabel (l.capLab
          k) l.ctlLab))).next
  | store (k : Reg) (off : Reg) (v : Reg) (order : Order) (ty : Nat) (width : Nat) (auth : Option Reg) :
      Exec hw s c l d tl (.store k off v order ty width auth)
        (some (.access c (l.cap k) ⟨c, .write, l.addr k off, order, l.reg v, none, width, ty, joinLabel (joinLabel
          (l.lab v) (l.lab off)) (joinLabel (l.capLab k) l.ctlLab)⟩
          (authMsg s c l auth) d))
        l.next
  | swap (r : Reg) (k : Reg) (off : Reg) (v : Reg) (order : Order) (ty : Nat) (width : Nat) :
      Exec hw s c l d tl (.swap r k off v order ty width)
        (some (.access c (l.cap k) ⟨c, .rmw, l.addr k off, order, l.reg v, readsFrom s (l.addr k off),
          width, ty, joinLabel (joinLabel (l.lab v) (l.lab off)) (joinLabel (l.capLab k) l.ctlLab)⟩ none d))
        (l.set r (s.word (l.addr k off))
          (joinLabel (joinLabel (s.wordLabel (l.cap k) (l.addr k off)) (l.lab off)) (joinLabel (l.capLab
          k) l.ctlLab))).next
  | fence (order : Order) : Exec hw s c l d tl (.fence order) (some (.fence c order)) l.next
  | send (qid : Reg) (payload : Reg) (label : Nat) (channel : Nat) (released : Bool) (auth : Option Reg) :
      Exec hw s c l d tl (.send qid payload label channel released auth)
        (some (.send c ⟨l.reg qid, joinLabel (joinLabel (joinLabel label (l.lab qid))
            (if released && l.rel payload then 0 else l.lab payload)) l.ctlLab, l.reg payload⟩ channel
          (released && l.rel payload)
          (authMsg s c l auth))) l.next
  | ask (qid : Reg) : Exec hw s c l d tl (.ask qid) (some (.ask c (l.reg qid))) l.next
  /-- Whether an answer came is public: the register carries the label of the question's number and of the control,
      found or not. What was taken keeps its own label, which its payload carries (`msgPayload`). -/
  | take (m : Reg) (qid : Reg) :
      Exec hw s c l d tl (.take m qid) none { l with
        msg := upd l.msg m (shownAnswer s c (l.reg qid)),
        msgLab := upd l.msgLab m (joinLabel (l.lab qid) l.ctlLab),
        taken := upd l.taken m s.received.length,
        pc := l.pc + 1 }
  | grant (k : Reg) (dst : Reg) (auth : Option Reg) : Exec hw s c l d tl (.grant k dst auth) (some (.grant c (l.reg dst)
    (l.cap k) (authMsg s c l auth) (joinLabel (joinLabel (cellLabel s (l.cap k)) (l.capLab k)) l.ctlLab))) l.next
  | pick (k : Reg) (i : Reg) :
      Exec hw s c l d tl (.pick k i) none ((l.withCap k (((s.held c)[l.reg i]?).getD noCap)).withCapLab k (joinLabel
        (joinLabel (l.lab i) l.ctlLab) s.shapeLab))
  | quarantine (k : Reg) : Exec hw s c l d tl (.quarantine k) (some (.quarantine c (l.cap k)
      (joinLabel (joinLabel (cellLabel s (l.cap k)) (l.capLab k)) l.ctlLab))) l.next
  | revoke (k : Reg) : Exec hw s c l d tl (.revoke k) (some (.revoke c (l.cap k)
      (joinLabel (joinLabel (cellLabel s (l.cap k)) (l.capLab k)) l.ctlLab))) l.next
  | erase (k : Reg) : Exec hw s c l d tl (.erase k) (some (.erase c (l.cap k))) l.next
  | persist (k : Reg) : Exec hw s c l d tl (.persist k) (some (.persist c (l.cap k))) l.next
  | protect (k : Reg) : Exec hw s c l d tl (.protect k) (some (.protect c (l.cap k)
      (joinLabel (joinLabel (cellLabel s (l.cap k)) (l.capLab k)) l.ctlLab))) (l.protectNext k)
  /-- A start reports in `st` whether it was made. The environment decides it at each start, so the status carries
      the label of the context's register, of the open control and of the memory shape, as an allocation's does. -/
  | spawn (st r : Reg) (dom : Nat) : Exec hw s c l d tl (.spawn st r dom) (some (.spawn c (l.reg r) dom))
      (l.set st 1 (joinLabel (joinLabel (l.lab r) l.ctlLab) s.shapeLab)).next
  | spawnFail (st r : Reg) (dom : Nat) : Exec hw s c l d tl (.spawn st r dom) (some (.spawnFail c (l.reg r) dom))
      (l.set st 0 (joinLabel (joinLabel (l.lab r) l.ctlLab) s.shapeLab)).next
  | join (r : Reg) : s.ended (l.reg r) = true → Exec hw s c l d tl (.join r) (some (.join c (l.reg r))) l.next
  | stop : Exec hw s c l d tl .stop (some (.endCtx c l.ctlLab)) l.cleared
  | switchDomain (dom : Nat) : Exec hw s c l d tl (.switchDomain dom)
      (some (.switchDomain c dom l.ctlLab)) l.cleared
  | clock (r : Reg) (v : Nat) : v = hw.clock s.starts tl →
      Exec hw s c l d tl (.clock r) (some (.clockRead c v)) (l.set r v (joinLabel (hw.domLevel (s.dom c))
        l.ctlLab)).next
  | hash (r : Reg) (a : Reg) (b : Reg) :
      Exec hw s c l d tl (.hash r a b) none (l.set r (hw.hash (l.reg a) (l.reg b)) (joinLabel (joinLabel (l.lab a)
        (l.lab b)) l.ctlLab)).next
  | crypto (key : Reg) (nonce : Option Reg) (purpose : Nat) (algo : Option Reg) :
      Exec hw s c l d tl (.crypto key nonce purpose algo)
        (some (.crypto c (l.cap key) (nonce.map fun n => (l.cap n).loc) purpose (authMsg s c l algo) d)) l.next
  | wrap (key : Reg) (dest : Reg) :
      Exec hw s c l d tl (.wrap key dest) (some (.wrap c (l.cap key) (l.cap dest).loc)) l.next
  | lock (lk : Nat) (rank : Nat) : s.locks lk = none → s.ticket c lk = some (s.serving lk) →
      Exec hw s c l d tl (.lock lk rank) (some (.lockAcquire c lk rank)) l.next
  | lockWait (lk : Nat) (rank : Nat) : s.ticket c lk = none → Exec hw s c l d tl (.lock lk rank) (some (.lockWait c lk))
    l
  | unlock (lk : Nat) : Exec hw s c l d tl (.unlock lk) (some (.lockRelease c lk)) l.next
  /-- A comparison in constant time gives one bit. In a context that declares reveals the bit is public and the step
      records it (`told`); elsewhere it carries the labels of the words. -/
  | ctEq (r : Reg) (a : Reg) (b : Reg) (v : Nat) : v ≤ 1 → (hw.freeTold = false ∨ hw.reveals c = 0 →
        v = if s.word (l.cap a).loc = s.word (l.cap b).loc then 1 else 0) →
      Exec hw s c l d tl (.ctEq r a b)
        (some (.ctEq c (l.cap a) (l.cap b) d (if hw.reveals c = 0 then none else some v)))
        (l.setRel r v (joinLabel (joinLabel (if hw.reveals c = 0 then
          joinLabel (s.wordLabel (l.cap a) (l.cap a).loc) (s.wordLabel (l.cap b) (l.cap b).loc) else 0)
            (joinLabel (l.capLab a) (l.capLab b))) l.ctlLab)).next
  | mark (p : Nat) : Exec hw s c l d tl (.mark p) (some (.mark c p)) l.next
  | require (p : Nat) : Exec hw s c l d tl (.require p) (some (.require c p)) l.next
  | assert (r : Reg) : Exec hw s c l d tl (.assert r) (some (.clause c (decide (l.reg r ≠ 0)))) l.next
  | msgPayload (r : Reg) (m : Reg) :
      Exec hw s c l d tl (.msgPayload r m) none (l.set r ((l.msg m).elim 0 Msg.payload) (joinLabel (joinLabel ((l.msg
        m).elim 0 Msg.label) (l.msgLab m)) l.ctlLab)).next
  | share (k : Reg) (dst : Reg) : Exec hw s c l d tl (.share k dst) (some (.share c (l.reg dst) (l.cap k)
    (joinLabel (joinLabel (cellLabel s (l.cap k)) (l.capLab k)) l.ctlLab))) l.next
  | msgPresent (r : Reg) (m : Reg) :
      Exec hw s c l d tl (.msgPresent r m) none (l.set r (if (l.msg m).isSome then 1 else 0) (joinLabel (l.msgLab m)
        l.ctlLab)).next
  | mac (r key data : Reg) (purpose : Nat) :
      Exec hw s c l d tl (.mac r key data purpose) (some (.crypto c (l.cap key) none purpose none d))
        (l.setRel r (hw.mac (hw.keyOf (l.cap key).loc (l.cap key).gen) (l.reg data)) (joinLabel (joinLabel (l.lab data)
          (l.capLab key)) l.ctlLab) (decide (¬ TagPurpose purpose))).next
  | flushTiming : Exec hw s c l d tl .flushTiming none l.next
  | preempt (r : Reg) : l.reg r ≠ c ∧ s.started (l.reg r) = true ∧ s.ended (l.reg r) = false ∧ (∀ lk rk, s.locks lk ≠
    some (l.reg r, rk)) ∧ (∀ lk, s.ticket (l.reg r) lk = none) →
      Exec hw s c l d tl (.preempt r) (some (.preempt c (l.reg r)
        (joinLabel (joinLabel ((s.held (l.reg r)).foldl (fun a h => joinLabel a (cellLabel s h)) 0) (l.lab r))
          l.ctlLab))) (l.set r (distinct (s.held (l.reg r))).length
        (joinLabel (joinLabel (joinLabel (hw.domLevel (s.dom c)) s.shapeLab) (joinLabel
          ((s.held (l.reg r)).foldl (fun a h => joinLabel a (cellLabel s h)) 0) (l.lab r))) l.ctlLab)).next
    /-- A failed allocation: the provider may refuse any allocation (it need not say why, and a request no base admits
      or one of size zero always fails); the instruction still runs, creates nothing, and the handle register gets
      `noCap`. -/
  | allocFail (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) :
      Exec hw s c l d tl (.alloc k size label kind purpose layout exec)
        (some (.allocFail c (l.reg size) label (kindOf kind) purpose d layout exec (s.dom c)
          (joinLabel (l.lab size) l.ctlLab)))
        ((l.withCap k noCap).withCapLab k (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab))
  /-- An allocation that a base admits, reporting success in register `st`. The status carries the label of the
    size, of the open control and of the memory shape before it (`s.shapeLab`): whether an allocation fits depends
    on all three, and the refusal itself is an input of the environment. The allocation's own contribution to the
    memory shape is the label of its size joined with the open control. -/
  | allocS (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) (base : Nat) :
      0 < l.reg size →
      (0 < l.reg size → l.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + l.reg size ≤ b) →
      (∀ cell, s.cells base = some cell → cell.state = .freed) → base + l.reg size ≤ 2 ^ 64 →
      (∀ b n, s.durRegion = some (b, n) → base + l.reg size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ l.reg size = n)) →
      Exec hw s c l d tl (.allocS k st size label kind purpose layout exec)
        (some (.alloc c base (l.reg size) label (kindOf kind) purpose d layout exec
          (joinLabel (l.lab size) l.ctlLab)))
        (((l.withCap k ⟨base, (s.cells base).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab k
          (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).set st 1
          (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab))
  /-- A failed allocation, reporting failure in register `st`: the provider may refuse any allocation, and one no base
      admits or of size zero always fails. The status carries the label of the size, of the open control and of the
      memory shape before it (`s.shapeLab`). -/
  | allocSFail (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) :
      Exec hw s c l d tl (.allocS k st size label kind purpose layout exec)
        (some (.allocFail c (l.reg size) label (kindOf kind) purpose d layout exec (s.dom c)
          (joinLabel (l.lab size) l.ctlLab)))
        (((l.withCap k noCap).withCapLab k (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).set st 0
          (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab))
  /-- An allocation of `pages` whole pages at a page-aligned base, reporting success in register `st`: the cell has
  `pages` times the page size words, kind `data`, a raw layout and is not executable. The status carries the label
  of the page count, of the open control and of the memory shape before it (`s.shapeLab`); the allocation's own
  contribution to the memory shape is the label of its page count joined with the open control. -/
  | allocP (k st pages : Reg) (label purpose : Nat) (base : Nat) :
      0 < l.reg pages → base % hw.pageWords = 0 →
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed →
        b + cell.size ≤ base ∨ base + l.reg pages * hw.pageWords ≤ b) →
      (∀ cell, s.cells base = some cell → cell.state = .freed) → base + l.reg pages * hw.pageWords ≤ 2 ^ 64 →
      (∀ b n, s.durRegion = some (b, n) → base + l.reg pages * hw.pageWords ≤ b ∨ b + n ≤ base ∨
        (base = b ∧ l.reg pages * hw.pageWords = n)) →
      Exec hw s c l d tl (.allocP k st pages label purpose)
        (some (.alloc c base (l.reg pages * hw.pageWords) label .data purpose d (rawLayout (l.reg pages * hw.pageWords))
          false (joinLabel (l.lab pages) l.ctlLab)))
        (((l.withCap k ⟨base, (s.cells base).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab k
          (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)).set st 1
          (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab))
  /-- A failed page allocation, reporting failure in register `st`: the provider may refuse any allocation, and one no
      page-aligned base admits or of zero pages always fails. The status carries the label of the page count, of the
      open control and of the memory shape before it (`s.shapeLab`). -/
  | allocPFail (k st pages : Reg) (label purpose : Nat) :
      Exec hw s c l d tl (.allocP k st pages label purpose)
        (some (.allocFail c (l.reg pages * hw.pageWords) label .data purpose d
          (rawLayout (l.reg pages * hw.pageWords)) false (s.dom c) (joinLabel (l.lab pages) l.ctlLab)))
        (((l.withCap k noCap).withCapLab k (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)).set st 0
          (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab))
  /-- A page allocation on hardware without row 31 (`zeroesFresh`), with free contents. -/
  | allocPFresh (k st pages : Reg) (label purpose : Nat) (base : Nat) (content : Loc → Nat) :
      hw.zeroesFresh = false →
      s.keeps c base (l.reg pages * hw.pageWords) label .data false = false →
      0 < l.reg pages → base % hw.pageWords = 0 →
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed →
        b + cell.size ≤ base ∨ base + l.reg pages * hw.pageWords ≤ b) →
      (∀ cell, s.cells base = some cell → cell.state = .freed) → base + l.reg pages * hw.pageWords ≤ 2 ^ 64 →
      (∀ b n, s.durRegion = some (b, n) → base + l.reg pages * hw.pageWords ≤ b ∨ b + n ≤ base ∨
        (base = b ∧ l.reg pages * hw.pageWords = n)) →
      (hcontent : ∀ l, content l < 2 ^ 64) →
      Exec hw s c l d tl (.allocP k st pages label purpose)
        (some (.allocFresh c base (l.reg pages * hw.pageWords) label .data purpose d
          (rawLayout (l.reg pages * hw.pageWords))
          false (joinLabel (l.lab pages) l.ctlLab) content))
        (((l.withCap k ⟨base, (s.cells base).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab k
          (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)).set st 1
          (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab))
  /-- A reporting allocation on hardware without row 31 (`zeroesFresh`), with free contents. -/
  | allocSFresh (k st size : Reg) (label kind purpose : Nat) (layout : Nat →
    Option (Nat × Nat)) (exec : Bool) (base : Nat)
      (content : Loc → Nat) :
      hw.zeroesFresh = false →
      s.keeps c base (l.reg size) label (kindOf kind) exec = false →
      0 < l.reg size →
      (0 < l.reg size → l.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + l.reg size ≤ b) →
      (∀ cell, s.cells base = some cell → cell.state = .freed) → base + l.reg size ≤ 2 ^ 64 →
      (∀ b n, s.durRegion = some (b, n) → base + l.reg size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ l.reg size = n)) →
      (hcontent : ∀ l, content l < 2 ^ 64) →
      Exec hw s c l d tl (.allocS k st size label kind purpose layout exec)
        (some (.allocFresh c base (l.reg size) label (kindOf kind) purpose d layout exec
          (joinLabel (l.lab size) l.ctlLab) content))
        (((l.withCap k ⟨base, (s.cells base).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab k
          (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).set st 1
          (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab))
  /-- An allocation on hardware without row 31 (`zeroesFresh`): the cell is created with the free contents
      `content` the earlier owner left there, labelled top where read unwritten. -/
  | allocFresh (k : Reg) (size : Reg) (label : Nat) (kind : Nat) (purpose : Nat) (layout : Nat →
    Option (Nat × Nat)) (exec :
    Bool) (base : Nat) (content : Loc → Nat) :
      hw.zeroesFresh = false →
      s.keeps c base (l.reg size) label (kindOf kind) exec = false →
      0 < l.reg size →
      (0 < l.reg size → l.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + l.reg size ≤ b) →
      (∀ cell, s.cells base = some cell → cell.state = .freed) → base + l.reg size ≤ 2 ^ 64 →
      (∀ b n, s.durRegion = some (b, n) → base + l.reg size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ l.reg size = n)) →
      (hcontent : ∀ l, content l < 2 ^ 64) →
      Exec hw s c l d tl (.alloc k size label kind purpose layout exec)
        (some (.allocFresh c base (l.reg size) label (kindOf kind) purpose d layout exec
          (joinLabel (l.lab size) l.ctlLab) content))
        ((l.withCap k ⟨base, (s.cells base).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab k
          (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab))

/-- The state of a code run: the reference state, the control of every context, and the state of every timing cell of
the hardware. -/
structure CSys where
  ref : State
  ctl : Ctx → Ctl
  uarch : Nat → Nat
  /-- The program's steps so far, each by its context, the domain it stood in at the tick, and its
      duration, over crashes too: what the time of an observation depends on. -/
  timeline : List (Ctx × Domain × Nat)

/-- The wall-clock timeline of a run state: each tick by its context and duration, without its domain. -/
def CSys.wallTimeline (u : CSys) : List (Ctx × Nat) := u.timeline.map fun p => (p.1, p.2.2)

/-- The run is final when every started context of the program has ended. -/
def CodeFinal (decl : Decl) (u : CSys) : Prop :=
  ∀ c, u.ref.started c = true → decl.outside c = false → u.ref.ended c = true

/-- Whether another context or the outside can see a step of a context: an access to a cell that was ever shared, an
    atomic access, or a write of a durable word, the creation of a cell at a base that was ever shared, and every step
    that synchronises, talks to the outside, passes authority, starts or ends a context or makes memory durable. A plain
    access to a cell only its context holds, the creation and the release of such a cell, the erasure, quarantining,
    revoking or protecting of such a cell, a cryptographic step on cells only its context holds and the check of a
    clause are private. -/
def visibleTo (s : State) : Option Step → Bool
  | none => false
  | some (.access _ cap ev _ _) =>
      ev.order.atomic || s.sharedCells.contains cap.loc || (ev.kind.writes && s.inDurable ev.loc)
  | some (.alloc _ base ..) => s.sharedCells.contains base
  | some (.allocFresh _ base ..) => s.sharedCells.contains base
  | some (.allocFail ..) => false
  | some (.spawnFail ..) => false
  | some (.free _ via _ _) => s.sharedCells.contains via.loc
  | some (.erase _ via) => s.sharedCells.contains via.loc
  | some (.quarantine _ via shp) => s.sharedCells.contains via.loc
  | some (.revoke _ via shp) => s.sharedCells.contains via.loc
  | some (.protect _ via _) => s.sharedCells.contains via.loc
  | some (.wrap _ key dest) => s.sharedCells.contains key.loc || s.sharedCells.contains dest
  | some (.ctEq _ a b _ _) => s.sharedCells.contains a.loc || s.sharedCells.contains b.loc
  | some (.crypto _ key nonce ..) =>
      s.sharedCells.contains key.loc || (match nonce with | some l => s.sharedCells.contains l | none => false)
  | some (.clause ..) => false
  | some (.tick ..) => false
  | some (.touch ..) => false
  | some (.spec ..) => false
  | some _ => true

/-- The address an instruction accesses in memory, or zero. -/
def touchAddr (l : Ctl) : Instr → Nat
  | .load _ k off .. => l.addr k off
  | .store k off .. => l.addr k off
  | .swap _ k off .. => l.addr k off
  | _ => 0

/-- What an instruction reaches besides its access: the bases of cells named by handle register (a nonce cell and a
wrap destination included) and bookkeeping entries by number: their lines are what it touches. An instruction that works
on a whole cell names the cell's size after its base, a forced exit the number of handles it passes on. -/
def cellBases (s : State) (l : Ctl) : Instr → List Nat
  | .free k | .quarantine k | .revoke k | .erase k | .persist k | .protect k =>
      [(l.cap k).loc, (s.cells (l.cap k).loc).elim 0 Cell.size]
  | .grant k dst _ | .share k dst => [(l.cap k).loc, (s.cells (l.cap k).loc).elim 0 Cell.size, l.reg dst]
  | .preempt c => [l.reg c, (s.held (l.reg c)).length]
  | .pick _ i => [l.reg i]
  | .load _ k .. | .store k .. | .swap _ k .. => [(l.cap k).loc]
  | .ctEq _ a b => [(l.cap a).loc, (l.cap b).loc]
  | .crypto key nonce _ _ => (l.cap key).loc :: nonce.toList.map fun n => (l.cap n).loc
  | .wrap key dest => [(l.cap key).loc, (l.cap dest).loc]
  | .mac _ key _ _ => [(l.cap key).loc]
  | .ask q | .take _ q => [l.reg q]
  | .spawn _ c _ | .join c => [l.reg c]
  | _ => []

/-- The payload of the answer an instruction took into its message register, seen from the control after it. -/
def takenPayload (l' : Ctl) : Instr → Nat
  | .take m _ => ((l'.msg m).map (·.payload)).getD 0
  | _ => 0

/-- What an instruction shows the hardware before it executes in state `s`. -/
def ctlView (s : State) (l : Ctl) (i : Instr) : View := ⟨l.pc, l.reg, touchAddr l i, cellBases s l i⟩

/-- What an instruction executed from `l` to `l'` shows the timing state. -/
def touchOf (s : State) (l l' : Ctl) (i : Instr) : Touch :=
  ⟨l.pc, l'.pc, touchAddr l i, l.reg, l'.reg, cellBases s l i, takenPayload l' i⟩

/-- The word a reference step writes, with its value: what a later load of a transient run may be forwarded from the
store buffer. -/
def Step.stores : Option Step → List (Loc × Nat)
  | some (.access _ _ ev _ _) => if ev.kind.writes then [(ev.loc, ev.value)] else []
  | _ => []

end Gabbro.Core.Ref
