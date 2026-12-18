module

public import Core.Trusted.Instr
public import Core.Trusted.RunGuarantees
public import Core.Trusted.Platform.Hardware

/- Machine A executes code. The state of a run is the reference state together with the control of every context: its
address and its registers. Every instruction
   has one fixed meaning: it performs at most one reference step, the step the instruction names with the values in its
   registers, and moves the address on. Nothing
   is guarded: an access through a handle the context does not hold, a lock taken at a wrong rank, a key read as data —
   each is executed and shows as a violated
   guarantee of its step. The runtime parts of the language are fixed here too: an allocation takes an address range
   that overlaps no cell still in use, a load
   returns the current word (sequentially consistent) and names the write it read when that write still holds the word,
   and a lock is taken only when it is free and
   in the order of the tickets its waiters drew. The outside acts freely between any two steps: it answers every asked
   question with any payload, an outside party
   writes any word of any cell it holds a writable handle to, and a crash restarts every context while the memory falls
   back to its durable contents. Durations are
   the hardware's: a run is taken under one assignment `dur` of durations to instructions, and they depend on the state
   of the domain's timing cell, which every
   instruction changes by what it is and the address it accesses. The hardware speculates: at any point it may execute
   code of a context transiently, from any
   address, with the context's registers and the current memory; that changes nothing but the timing cell; a fence stops
   it only on hardware with a speculation
   barrier, and its accesses reach any word. The outside may set the state of every timing cell it shares at any time
   (other software on the same core or cache). -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The control of one context: its address and its registers. `lab` is the label of the value in each number register:
the label of the data it was computed from. -/
structure Ctl where
  pc : Nat
  reg : Reg → Nat
  cap : Reg → Cap
  msg : Reg → Option Msg
  lab : Reg → Nat
  capLab : Reg → Nat := fun _ => 0
  msgLab : Reg → Nat := fun _ => 0
  ctl : List (Nat × Nat) := []
    /-- The number register holds the direct result of a release function (a keyed hash `mac`, a comparison in constant
    time): only such a value may leave as a
      declared release. -/
  rel : Reg → Bool
    /-- The number of answers the reference state had received in this start when the context last took into message
    register `m`: an answer received at a later
      position is one the context has not taken. -/
  taken : Reg → Nat := fun _ => 0

/-- The handle an empty handle register holds: read-only and with no rights; it grants nothing a context does not hold
already (an allocation at address zero,
    generation zero, shares its address and generation). -/
def noCap : Cap := { loc := 0, gen := 0, write := false }

/-- The control of context `c` at its entry. -/
def Ctl.init (code : Code) (c : Ctx) : Ctl :=
  { pc := code.entry c, reg := fun _ => 0, cap := fun _ => noCap, msg := fun _ => none, lab := fun _ => 0,
    rel := fun _ => false }

/-- Continue at the next address. -/
/-- The controls a loader may hand over at a start: every context at its entry address, its number
    and handle registers holding any word or handle a loader or firmware may have left there, and
    the label and message bookkeeping canonical (no answer taken yet, no branch label open, no
    release value held): a label is tracked by the program's own instructions, never invented by a
    loader, while a register value is exactly what boot code leaves behind. -/
def AdmissibleCtl (code : Code) (ctl : Ctx → Ctl) : Prop :=
  ∀ c, (ctl c).pc = code.entry c ∧ (∀ r, (ctl c).lab r = 0 ∧ (ctl c).capLab r = 0 ∧
    (ctl c).msgLab r = 0 ∧ (ctl c).rel r = false ∧ (ctl c).msg r = none ∧ (ctl c).taken r = 0) ∧
    (ctl c).ctl = []

def Ctl.next (l : Ctl) : Ctl := { l with pc := l.pc + 1 }

/-- The control after a domain switch: the next instruction, with every register empty (no value, label, handle or
message of the old domain stays in a register;
    data passes between domains only through memory). -/
def Ctl.cleared (l : Ctl) : Ctl :=
  { pc := l.pc + 1, reg := fun _ => 0, cap := fun _ => noCap, msg := fun _ => none, lab := fun _ => 0,
    rel := fun _ => false }

/-- Set a register to a value of label `lb`, a word: the register keeps its low 64 bits, as the hardware does; it is no
result of a release function. -/
def Ctl.set (l : Ctl) (r : Reg) (v lb : Nat) : Ctl :=
  { l with reg := upd l.reg r (v % 2 ^ 64), lab := upd l.lab r lb, rel := upd l.rel r false }

/-- Set a register to the result `v` of a release function, of label `lb`. -/
def Ctl.setRel (l : Ctl) (r : Reg) (v lb : Nat) : Ctl := { l.set r v lb with rel := upd l.rel r true }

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

/-- The answer an effect cites as its authority: the newest answer to the question in the register
    `q` that context `c` received, or, when the instruction names a question register (`some q`) but
    no answer to it has arrived, a phantom answer no receipt carries (payload `2 ^ 64`, which no
    receipt bears), so an effect citing a missing answer fails provenance and currency visibly
    instead of passing unauthorised. -/
def authMsg (s : State) (c : Ctx) (l : Ctl) : Option Reg → Option Msg
  | none => none
  | some q => (newestReceived s c (l.reg q)).getD ⟨l.reg q, 0, 2 ^ 64⟩

/-- The addresses the code may go on to after instruction `i` at address `pc`. -/
def Instr.succs (pc : Nat) : Instr → List Nat
  | .jump t => [t]
  | .branch _ t => [t, pc + 1]
  | .stop => []
  | _ => [pc + 1]

/-- The code is closed: every address an instruction can pass control to holds an instruction, so no run
    falls off the end, into a header or blank line, or behind a jump into nothing. -/
def Code.Closed (code : Code) : Prop := ∀ pc i, code.instr pc = some i → ∀ t ∈ i.succs pc, code.instr t ≠ none

/-- Every way on from address `pc` comes to address `j` before it ends. -/
inductive Code.AllReach (code : Code) (j : Nat) : Nat → Prop where
  | here : code.AllReach j j
  | step {pc : Nat} {i : Instr} : pc ≠ j → code.instr pc = some i → i.succs pc ≠ [] →
      (∀ q ∈ i.succs pc, code.AllReach j q) → code.AllReach j pc

/-- Address `j` joins the branch at `b`: every way on from it comes to `j`. -/
def Code.Joins (code : Code) (b j : Nat) : Prop :=
  j ≠ b ∧ ∃ i, code.instr b = some i ∧ ∀ q ∈ i.succs b, code.AllReach j q

/-- Address `j` is the nearest join of the branch at `b`: every other join is at or after it. -/
def Code.IsJoin (code : Code) (b j : Nat) : Prop :=
  code.Joins b j ∧ ∀ j', code.Joins b j' → j ≤ j'

open Classical in
/-- The nearest join of the branch at `b`, if it has one. -/
noncomputable def Code.joinAt (code : Code) (b : Nat) : Option Nat :=
  if h : ∃ j, code.IsJoin b j then some (Classical.choose h) else none

/-- The control at its address with the branches that join there closed. -/
noncomputable def Ctl.atJoin (code : Code) (l : Ctl) : Ctl :=
  { l with ctl := l.ctl.filter fun e => code.joinAt e.2 != some l.pc }

/-- The address an access through handle register `k` and offset register `off` names, modulo `2 ^ 64`. -/
def Ctl.addr (l : Ctl) (k off : Reg) : Loc := wrapLoc ((l.cap k).loc + l.reg off)

/-- The meaning of one instruction of context `c` with control `l` in reference state `s`: the reference step it
performs (`none`: no step) and the control after it.
    `d` is the hardware's duration of the instruction and `tl` is the program's timeline so far, which a clock of a
    domain that is not time-partitioned shows. -/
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
      of grants decides `pick`). A quarantine, revoke, erase or end of a context frees no base (a quarantined cell
      still blocks its range), so it adds nothing; a crash frees every cell and keeps the shape label. -/
  | free (k : Reg) : Exec hw s c l d tl (.free k)
      (some (.free c (l.cap k) d (joinLabel (joinLabel (cellLabel s (l.cap k)) (l.capLab k)) l.ctlLab))) l.next
  | load (r : Reg) (k : Reg) (off : Reg) (order : Order) (ty : Nat) (width : Nat) :
      Exec hw s c l d tl (.load r k off order ty width)
        (some (.access c (l.cap k) ⟨c, .read, l.addr k off, order, s.word (l.addr k off),
          readsFrom s (l.addr k off), width, ty, 0⟩ none d))
        (l.set r (s.word (l.addr k off)) (joinLabel (joinLabel (cellLabel s (l.cap k)) (l.lab off)) (joinLabel (l.capLab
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
        (l.set r (s.word (l.addr k off)) (joinLabel (joinLabel (cellLabel s (l.cap k)) (l.lab off)) (joinLabel (l.capLab
          k) l.ctlLab))).next
  | fence (order : Order) : Exec hw s c l d tl (.fence order) (some (.fence c order)) l.next
  | send (qid : Reg) (payload : Reg) (label : Nat) (channel : Nat) (released : Bool) (auth : Option Reg) :
      Exec hw s c l d tl (.send qid payload label channel released auth)
        (some (.send c ⟨l.reg qid, joinLabel (joinLabel (joinLabel label (l.lab qid))
            (if released && l.rel payload then 0 else l.lab payload)) l.ctlLab, l.reg payload⟩ channel
          (released && l.rel payload)
          (authMsg s c l auth))) l.next
  | ask (qid : Reg) : Exec hw s c l d tl (.ask qid) (some (.ask c (l.reg qid))) l.next
  | take (m : Reg) (qid : Reg) :
      Exec hw s c l d tl (.take m qid) none { l with
        msg := upd l.msg m (newestReceived s c (l.reg qid)),
        msgLab := upd l.msgLab m (joinLabel (joinLabel (l.lab qid) ((newestReceived s c (l.reg qid)).elim 0
          Msg.label)) l.ctlLab),
        taken := upd l.taken m s.received.length,
        pc := l.pc + 1 }
  | grant (k : Reg) (dst : Reg) (auth : Option Reg) : Exec hw s c l d tl (.grant k dst auth) (some (.grant c (l.reg dst)
    (l.cap k) (authMsg s c l auth) (joinLabel (joinLabel (cellLabel s (l.cap k)) (l.capLab k)) l.ctlLab))) l.next
  | pick (k : Reg) (i : Reg) :
      Exec hw s c l d tl (.pick k i) none ((l.withCap k (((s.held c)[l.reg i]?).getD noCap)).withCapLab k (joinLabel
        (joinLabel (l.lab i) l.ctlLab) s.shapeLab))
  | quarantine (k : Reg) : Exec hw s c l d tl (.quarantine k) (some (.quarantine c (l.cap k))) l.next
  | revoke (k : Reg) : Exec hw s c l d tl (.revoke k) (some (.revoke c (l.cap k))) l.next
  | erase (k : Reg) : Exec hw s c l d tl (.erase k) (some (.erase c (l.cap k))) l.next
  | persist (k : Reg) : Exec hw s c l d tl (.persist k) (some (.persist c (l.cap k))) l.next
  | protect (k : Reg) : Exec hw s c l d tl (.protect k) (some (.protect c (l.cap k))) l.next
  | spawn (r : Reg) (dom : Nat) : Exec hw s c l d tl (.spawn r dom) (some (.spawn c (l.reg r) dom)) l.next
  | join (r : Reg) : s.ended (l.reg r) = true → Exec hw s c l d tl (.join r) (some (.join c (l.reg r))) l.next
  | stop : Exec hw s c l d tl .stop (some (.endCtx c)) l
  | switchDomain (dom : Nat) : Exec hw s c l d tl (.switchDomain dom) (some (.switchDomain c dom)) l.cleared
  | clock (r : Reg) (v : Nat) : (hw.isolated (s.dom c) = true → v = s.elapsed (s.dom c)) ∧ (hw.isolated (s.dom c) =
    false → v = hw.wall tl) →
      Exec hw s c l d tl (.clock r) (some (.clockRead c v)) (l.set r v (joinLabel (1 <<< 64) l.ctlLab)).next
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
  | ctEq (r : Reg) (a : Reg) (b : Reg) :
      Exec hw s c l d tl (.ctEq r a b) (some (.ctEq c (l.cap a) (l.cap b) d))
        (l.setRel r (if s.word (l.cap a).loc = s.word (l.cap b).loc then 1 else 0)
          (joinLabel (joinLabel (joinLabel (cellLabel s (l.cap a)) (cellLabel s (l.cap b)))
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
          (l.capLab key)) l.ctlLab)).next
  | flushTiming : Exec hw s c l d tl .flushTiming none l.next
  | preempt (r : Reg) : l.reg r ≠ c ∧ s.started (l.reg r) = true ∧ s.ended (l.reg r) = false ∧ (∀ lk rk, s.locks lk ≠
    some (l.reg r, rk)) ∧ (∀ lk, s.ticket (l.reg r) lk = none) →
      Exec hw s c l d tl (.preempt r) (some (.preempt c (l.reg r))) (l.set r (distinct (s.held (l.reg r))).length
        (joinLabel (1 <<< 64) l.ctlLab)).next
    /-- A failed allocation: the provider may refuse any allocation (it need not say why, and a request no base admits
      or one of size zero always fails); the instruction still runs, creates nothing, and the handle register gets
      `noCap`. -/
  | allocFail (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) :
      Exec hw s c l d tl (.alloc k size label kind purpose layout exec)
        (some (.allocFail c (l.reg size) label (kindOf kind) purpose d layout exec))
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
        (some (.allocFail c (l.reg size) label (kindOf kind) purpose d layout exec))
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
          (rawLayout (l.reg pages * hw.pageWords)) false))
        (((l.withCap k noCap).withCapLab k (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)).set st 0
          (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab))

/-- The outside steps in state `s`: a message to any started context (`started` stays true after the
context ended, so answers to ended contexts are steps too, as PERFECT-MODEL §3.5 states), with any question and any payload that is a word
(asked or not) and the label the text declares
    for answers to its question (`Decl.qlabel`), a relaxed write of an outside party, a crash when the hardware or the
    host may stop the machine, and a fault of the
    memory when the hardware has one. A confined party (`conf`: its hardware row confines it, by an IOMMU or by the
    host's memory protection) writes only through
    writable handles it holds, on the pages the cell of the handle's generation touches (the protection maps whole
    pages: a write beside the cell on such a page
    breaks memory safety, so a program gives an outside party only cells that fill their pages), inside the cell to a
    slot of its layout (into executable memory too,
    where it was given a writable handle to it, which breaks memory safety); it keeps its handle when the program frees
    or quarantines the cell (a device keeps its
    mapping), so its write may come after the end of the cell, which breaks memory safety: a program ends no cell an
    outside party may still write (as in B), unless
    it revokes the cell, which takes the mapping away (an unmapping, `State.revoked`) — the mapping a
    device cached in its own translation cache is state (`State.devCache`): without row 21
    (`iommuFlush`) the device may still write through that cached translation after the revocation,
    until a flush step (`Step.flushDev`) empties the cache; a confined party also reads, through a
    handle it holds (write or not), on the pages and slots above (`Step.access` with a reading
    event: the outside read, state unchanged, as on S `.outsideRead`); an unconfined party (a bus master
    without an IOMMU) writes and reads any word of any
    cell, with any handle or none of the above limits, which breaks memory safety (`MemorySafe`), so only programs whose rows confine every outside party can be
    accepted. An outside party may also stop a single context of the program between two of its
    instructions (`Step.preempt`, its handles passing to the outside party as at a program `preempt`):
    the asynchronous interruption of one context; no handler entry runs in it (row 22, `noSignals`;
    the language has no handler-entry form). An outside party (the host, a device)
    may also provide memory: it allocates a fresh data cell of whole pages (a host maps and a device window covers whole
    pages; no key, never executable, of the
    label the party may receive (its `shape` field carries that label, the party's clearance, so where the cell
    lands is labelled by the party, as a program allocation's landing is labelled by its size), laid out as plain
    words, `rawLayout`: the host maps words and chooses no types) outside
    the durable region the text declares (the
    durable contents belong to the program alone) and grants it to a context of the program or shares it with one (a
    region the host maps, a window of device
    registers), never to a context that runs a declared device: no party outside can add a cell to what a device unit
    holds (a DMA device cannot add an IOMMU
    mapping). Memory once provided stays: a host or device that takes it back (unmapping it, unplugging it) stops the
    machine, which is a crash of the host
    (`Hw.crashes`), never a step the program sees. -/
def OutsideStep (decl : Decl) (hw : Hw) (conf : Ctx → Bool) (faults crashes : Bool) (s : State) : Step → Prop
  | .recv c m => s.started c = true ∧ m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64
  | .access c cap ev a dur => decl.outside c = true ∧ (ev.kind = .write → hw.dmaCoherent = true) ∧
      (conf c = true → cap ∈ s.held c ∧ (ev.kind = .write → cap.write = true) ∧
        (((cap.loc, cap.gen) ∉ s.revoked ∧
          ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧ OnPages hw cap.loc cell.size ev.loc ∧
          (cap.loc ≤ ev.loc → ev.loc < cap.loc + cell.size → cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width))) ∨
        (hw.iommuFlushOnRevoke = false ∧ ∃ sz, (cap.loc, cap.gen, sz) ∈ s.devCache ∧
          OnPages hw cap.loc sz ev.loc))) ∧
      ev.ctx = c ∧ (ev.kind = .write ∨ ev.kind = .read) ∧ ev.order = .rlx ∧ ev.rf = none ∧ ev.label = 0 ∧ a = none ∧ dur = 0 ∧
      ev.value < 2 ^ 64 ∧ (ev.kind = .read → ev.value = s.word ev.loc)
  | .devWrite c cap ev => decl.outside c = true ∧ hw.dmaCoherent = false ∧ ev.kind = .write ∧
      (conf c = true → cap ∈ s.held c ∧ cap.write = true ∧
        (((cap.loc, cap.gen) ∉ s.revoked ∧
          ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧ OnPages hw cap.loc cell.size ev.loc ∧
          (cap.loc ≤ ev.loc → ev.loc < cap.loc + cell.size → cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width))) ∨
        (hw.iommuFlushOnRevoke = false ∧ ∃ sz, (cap.loc, cap.gen, sz) ∈ s.devCache ∧
          OnPages hw cap.loc sz ev.loc))) ∧
      ev.ctx = c ∧ ev.order = .rlx ∧ ev.rf = none ∧ ev.label = 0 ∧ ev.value < 2 ^ 64
  | .drainDev l => hw.dmaCoherent = false ∧ ∃ c v, (c, l, v) ∈ s.devPending
  | .flushDev c _ _ => decl.outside c = true
  | .preempt c c' => decl.outside c = true ∧ decl.outside c' = false ∧ s.started c' = true ∧
      s.ended c' = false
  | .crash => crashes = true
  | .fault _ v => faults = true ∧ v < 2 ^ 64
  | .writeBack _ => crashes = true
  | .alloc c base size label kind _ dur layout exec shape => decl.outside c = true ∧ dur = 0 ∧ shape = label ∧
      kind = .data ∧ 0 < size ∧
      exec = false ∧ label = decl.clearance c ∧
      (∀ b n, s.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + size ≤ b) ∧
      (∀ cell, s.cells base = some cell → cell.state = .freed) ∧
      layout = rawLayout size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64
  | .grant c d cap a shp => decl.outside c = true ∧ decl.outside d = false ∧ Usable s c cap ∧ a = none ∧
      shp = decl.clearance c ∧ decl.device d = false
  | .share c d cap shp => decl.outside c = true ∧ decl.outside d = false ∧ Usable s c cap ∧
      shp = decl.clearance c ∧ decl.device d = false
  | _ => False

/-- The state of a code run: the reference state, the control of every context, and the state of every timing cell of
the hardware. -/
structure CSys where
  ref : State
  ctl : Ctx → Ctl
  uarch : Nat → Nat
  /-- The program's steps so far, each by its context, the domain it stood in at the tick, and its
      duration: what a clock that is not time-partitioned depends on. -/
  timeline : List (Ctx × Domain × Nat)

/-- The wall-clock timeline of a run state: each tick by its context and duration, without its domain. -/
def CSys.wallTimeline (u : CSys) : List (Ctx × Nat) := u.timeline.map fun p => (p.1, p.2.2)

/-- The run is final when every started context of the program has ended. -/
def CodeFinal (decl : Decl) (u : CSys) : Prop :=
  ∀ c, u.ref.started c = true → decl.outside c = false → u.ref.ended c = true

/-- Whether another context or the outside can see a step of a context: an access to a cell that was
    ever shared, an atomic access, or a write of a durable word, the creation of a cell at a base that
    was ever shared, and every step that synchronises, talks to the outside, passes authority, starts
    or ends a context or makes memory durable. A plain access to a cell only its context holds, the
    creation and the release of such a cell, the erasure, quarantining, revoking or protecting of such
    a cell, a cryptographic step on cells only its context holds and the check of a clause are
    private. -/
def visibleTo (s : State) : Option Step → Bool
  | none => false
  | some (.access _ cap ev _ _) =>
      ev.order.atomic || s.sharedCells.contains cap.loc || (ev.kind.writes && s.inDurable ev.loc)
  | some (.alloc _ base ..) => s.sharedCells.contains base
  | some (.allocFail ..) => false
  | some (.free _ via _ _) => s.sharedCells.contains via.loc
  | some (.erase _ via) => s.sharedCells.contains via.loc
  | some (.quarantine _ via) => s.sharedCells.contains via.loc
  | some (.revoke _ via) => s.sharedCells.contains via.loc
  | some (.protect _ via) => s.sharedCells.contains via.loc
  | some (.wrap _ _ dest) => s.sharedCells.contains dest
  | some (.ctEq _ a b _) => s.sharedCells.contains a.loc || s.sharedCells.contains b.loc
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
wrap destination included) and bookkeeping entries by number: their lines are what it touches. -/
def cellBases (l : Ctl) : Instr → List Nat
  | .free k | .quarantine k | .revoke k | .erase k | .persist k => [(l.cap k).loc]
  | .protect k => [(l.cap k).loc]
  | .grant k dst _ | .share k dst => [(l.cap k).loc, l.reg dst]
  | .pick _ i => [l.reg i]
  | .load _ k .. | .store k .. | .swap _ k .. => [(l.cap k).loc]
  | .ctEq _ a b => [(l.cap a).loc, (l.cap b).loc]
  | .crypto key nonce _ _ => (l.cap key).loc :: nonce.toList.map fun n => (l.cap n).loc
  | .wrap key dest => [(l.cap key).loc, (l.cap dest).loc]
  | .mac _ key _ _ => [(l.cap key).loc]
  | .ask q | .take _ q => [l.reg q]
  | .spawn c _ | .join c | .preempt c => [l.reg c]
  | _ => []

/-- The payload of the answer an instruction took into its message register, seen from the control after it. -/
def takenPayload (l' : Ctl) : Instr → Nat
  | .take m _ => ((l'.msg m).map (·.payload)).getD 0
  | _ => 0

/-- What an instruction shows the hardware before it executes. -/
def ctlView (l : Ctl) (i : Instr) : View := ⟨l.pc, l.reg, touchAddr l i, cellBases l i⟩

/-- What an instruction executed from `l` to `l'` shows the timing state. -/
def touchOf (l l' : Ctl) (i : Instr) : Touch :=
  ⟨l.pc, l'.pc, touchAddr l i, l.reg, l'.reg, cellBases l i, takenPayload l' i⟩

/-- The word a reference step writes, with its value: what a later load of a transient run may be forwarded from the
store buffer. -/
def Step.stores : Option Step → List (Loc × Nat)
  | some (.access _ _ ev _ _) => if ev.kind.writes then [(ev.loc, ev.value)] else []
  | _ => []

end Gabbro.Core.Ref
