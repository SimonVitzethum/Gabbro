module

public import Core.Trusted.Instr
public import Core.Trusted.RunGuarantees
public import Core.Trusted.Platform.Hardware

/-
  Machine A executes code. The state of a run is the reference state together with the control of every
  context: its address and its registers. Every instruction has one fixed meaning: it performs at most
  one reference step, the step the instruction names with the values in its registers, and moves the
  address on. Nothing is guarded: an access through a handle the context does not hold, a lock taken at a
  wrong rank, a key read as data — each is executed and shows as a violated guarantee of its step. The
  runtime parts of the language are fixed here too: an allocation takes an address range that overlaps no
  cell still in use, a load returns the current word (sequentially consistent) and names the write it
  read when that write still holds the word, and a lock is taken only when it is free and in the order of the tickets its waiters drew. The outside acts
  freely between any two steps: it answers every asked question with any payload, an outside party writes
  any word of any cell it holds a writable handle to, and a crash restarts every context while the
  memory falls back to its durable contents. Durations are the hardware's: a run is taken under one
  assignment `dur` of durations to instructions, and they depend on the state of the domain's timing cell,
  which every instruction changes by what it is and the address it accesses. The hardware speculates: at any
  point it may execute code of a context transiently, from any address, with the context's registers and the
  current memory; that changes nothing but the timing cell; a fence stops it only on hardware with a
  speculation barrier, and its accesses reach any word. The outside may set the
  state of every timing cell it shares at any time (other software on the same core or cache).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The control of one context: its address and its registers. `lab` is the label of the value in each
    number register: the label of the data it was computed from. -/
structure Ctl where
  pc : Nat
  reg : Reg → Nat
  cap : Reg → Cap
  msg : Reg → Option Msg
  lab : Reg → Nat
  /-- The number register holds the direct result of a release function (a keyed hash `mac`, a comparison
      in constant time): only such a value may leave as a declared release. -/
  rel : Reg → Bool
  /-- The number of answers the reference state had received in this start when the context last took into
      message register `m`: an answer received at a later position is one the context has not taken. -/
  taken : Reg → Nat := fun _ => 0

/-- The handle an empty handle register holds: read-only and with no rights; it grants nothing a context does
    not hold already (an allocation at address zero, generation zero, shares its address and generation). -/
def noCap : Cap := { loc := 0, gen := 0, write := false }

/-- The control of context `c` at its entry. -/
def Ctl.init (code : Code) (c : Ctx) : Ctl :=
  { pc := code.entry c, reg := fun _ => 0, cap := fun _ => noCap, msg := fun _ => none, lab := fun _ => 0,
    rel := fun _ => false }

/-- Continue at the next address. -/
def Ctl.next (l : Ctl) : Ctl := { l with pc := l.pc + 1 }

/-- The control after a domain switch: the next instruction, with every register empty (no value, label,
    handle or message of the old domain stays in a register; data passes between domains only through memory). -/
def Ctl.cleared (l : Ctl) : Ctl :=
  { pc := l.pc + 1, reg := fun _ => 0, cap := fun _ => noCap, msg := fun _ => none, lab := fun _ => 0,
    rel := fun _ => false }

/-- Set a register to a value of label `lb`, a word: the register keeps its low 64 bits, as the hardware does;
    it is no result of a release function. -/
def Ctl.set (l : Ctl) (r : Reg) (v lb : Nat) : Ctl :=
  { l with reg := upd l.reg r (v % 2 ^ 64), lab := upd l.lab r lb, rel := upd l.rel r false }

/-- Set a register to the result `v` of a release function, of label `lb`. -/
def Ctl.setRel (l : Ctl) (r : Reg) (v lb : Nat) : Ctl := { l.set r v lb with rel := upd l.rel r true }

/-- The label of the cell a handle names (zero when it names none). -/
def cellLabel (s : State) (cap : Cap) : Nat := (s.cells cap.loc).elim 0 Cell.label

/-- Put a handle into a handle register and continue at the next address. -/
def Ctl.withCap (l : Ctl) (k : Reg) (cap : Cap) : Ctl := { l with cap := upd l.cap k cap, pc := l.pc + 1 }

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

/-- The address an access through handle register `k` and offset register `off` names, modulo `2 ^ 64`. -/
def Ctl.addr (l : Ctl) (k off : Reg) : Loc := wrapLoc ((l.cap k).loc + l.reg off)

/-- The meaning of one instruction of context `c` with control `l` in reference state `s`: the reference
    step it performs (`none`: no step) and the control after it. `d` is the hardware's duration of the
    instruction. -/
inductive Exec (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) : Instr → Option Step → Ctl → Prop where
  | const (r : Reg) (n : Nat) : Exec hw s c l d (.const r n) none (l.set r n 0).next
  | arith (o : ArithOp) (r : Reg) (a : Reg) (b : Reg) : Exec hw s c l d (.arith o r a b) none (l.set r (o.eval (l.reg a) (l.reg b)) (joinLabel (l.lab a) (l.lab b))).next
  | jump (t : Nat) : Exec hw s c l d (.jump t) none { l with pc := t }
  | branchTaken (r : Reg) (t : Nat) : l.reg r ≠ 0 → Exec hw s c l d (.branch r t) none { l with pc := t }
  | branchNext (r : Reg) (t : Nat) : l.reg r = 0 → Exec hw s c l d (.branch r t) none l.next
  | alloc (k : Reg) (size : Reg) (label : Nat) (kind : Nat) (purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) (base : Nat) :
      (0 < l.reg size → l.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + l.reg size ≤ b) →
      (∀ cell, s.cells base = some cell → cell.state = .freed) → base + l.reg size ≤ 2 ^ 64 →
      Exec hw s c l d (.alloc k size label kind purpose layout exec)
        (some (.alloc c base (l.reg size) label (kindOf kind) purpose d layout exec))
        (l.withCap k ⟨base, (s.cells base).elim 0 fun cell => cell.gen + 1, true⟩)
  | free (k : Reg) : Exec hw s c l d (.free k) (some (.free c (l.cap k) d)) l.next
  | load (r : Reg) (k : Reg) (off : Reg) (order : Order) (ty : Nat) (width : Nat) :
      Exec hw s c l d (.load r k off order ty width)
        (some (.access c (l.cap k) ⟨c, .read, l.addr k off, order, s.word (l.addr k off),
          readsFrom s (l.addr k off), width, ty, 0⟩ none d))
        (l.set r (s.word (l.addr k off)) (joinLabel (cellLabel s (l.cap k)) (l.lab off))).next
  | store (k : Reg) (off : Reg) (v : Reg) (order : Order) (ty : Nat) (width : Nat) (auth : Option Reg) :
      Exec hw s c l d (.store k off v order ty width auth)
        (some (.access c (l.cap k) ⟨c, .write, l.addr k off, order, l.reg v, none, width, ty, joinLabel (l.lab v) (l.lab off)⟩
          (auth.bind fun q => newestReceived s c (l.reg q)) d))
        l.next
  | swap (r : Reg) (k : Reg) (off : Reg) (v : Reg) (order : Order) (ty : Nat) (width : Nat) :
      Exec hw s c l d (.swap r k off v order ty width)
        (some (.access c (l.cap k) ⟨c, .rmw, l.addr k off, order, l.reg v, readsFrom s (l.addr k off),
          width, ty, joinLabel (l.lab v) (l.lab off)⟩ none d))
        (l.set r (s.word (l.addr k off)) (joinLabel (cellLabel s (l.cap k)) (l.lab off))).next
  | fence (order : Order) : Exec hw s c l d (.fence order) (some (.fence c order)) l.next
  | send (qid : Reg) (payload : Reg) (label : Nat) (channel : Nat) (released : Bool) (auth : Option Reg) :
      Exec hw s c l d (.send qid payload label channel released auth)
        (some (.send c ⟨l.reg qid, joinLabel (joinLabel label (l.lab qid))
            (if released && l.rel payload then 0 else l.lab payload), l.reg payload⟩ channel
          (released && l.rel payload)
          (auth.bind fun q => newestReceived s c (l.reg q)))) l.next
  | ask (qid : Reg) : Exec hw s c l d (.ask qid) (some (.ask c (l.reg qid))) l.next
  | take (m : Reg) (qid : Reg) :
      Exec hw s c l d (.take m qid) none { l with
        msg := upd l.msg m (newestReceived s c (l.reg qid)),
        taken := upd l.taken m s.received.length,
        pc := l.pc + 1 }
  | grant (k : Reg) (dst : Reg) (auth : Option Reg) : Exec hw s c l d (.grant k dst auth) (some (.grant c (l.reg dst) (l.cap k) (auth.bind fun q => newestReceived s c (l.reg q)))) l.next
  | pick (k : Reg) (i : Reg) :
      Exec hw s c l d (.pick k i) none (l.withCap k (((s.held c)[l.reg i]?).getD noCap))
  | quarantine (k : Reg) : Exec hw s c l d (.quarantine k) (some (.quarantine c (l.cap k))) l.next
  | revoke (k : Reg) : Exec hw s c l d (.revoke k) (some (.revoke c (l.cap k))) l.next
  | erase (k : Reg) : Exec hw s c l d (.erase k) (some (.erase c (l.cap k))) l.next
  | persist (k : Reg) : Exec hw s c l d (.persist k) (some (.persist c (l.cap k))) l.next
  | protect (k : Reg) : Exec hw s c l d (.protect k) (some (.protect c (l.cap k))) l.next
  | spawn (r : Reg) (dom : Nat) : Exec hw s c l d (.spawn r dom) (some (.spawn c (l.reg r) dom)) l.next
  | join (r : Reg) : s.ended (l.reg r) = true → Exec hw s c l d (.join r) (some (.join c (l.reg r))) l.next
  | stop : Exec hw s c l d .stop (some (.endCtx c)) l
  | switchDomain (dom : Nat) : Exec hw s c l d (.switchDomain dom) (some (.switchDomain c dom)) l.cleared
  | clock (r : Reg) (v : Nat) : (hw.isolated (s.dom c) = true → v = s.elapsed (s.dom c)) →
      Exec hw s c l d (.clock r) (some (.clockRead c v)) (l.set r v 0).next
  | hash (r : Reg) (a : Reg) (b : Reg) :
      Exec hw s c l d (.hash r a b) none (l.set r (hw.hash (l.reg a) (l.reg b)) (joinLabel (l.lab a) (l.lab b))).next
  | crypto (key : Reg) (nonce : Option Reg) (purpose : Nat) (algo : Option Reg) :
      Exec hw s c l d (.crypto key nonce purpose algo)
        (some (.crypto c (l.cap key) (nonce.map l.reg) purpose (algo.bind fun q => newestReceived s c (l.reg q)) d)) l.next
  | wrap (key : Reg) (dest : Reg) : Exec hw s c l d (.wrap key dest) (some (.wrap c (l.cap key) (l.reg dest))) l.next
  | lock (lk : Nat) (rank : Nat) : s.locks lk = none → s.ticket c lk = some (s.serving lk) →
      Exec hw s c l d (.lock lk rank) (some (.lockAcquire c lk rank)) l.next
  | lockWait (lk : Nat) (rank : Nat) : s.ticket c lk = none → Exec hw s c l d (.lock lk rank) (some (.lockWait c lk)) l
  | unlock (lk : Nat) : Exec hw s c l d (.unlock lk) (some (.lockRelease c lk)) l.next
  | ctEq (r : Reg) (a : Reg) (b : Reg) :
      Exec hw s c l d (.ctEq r a b) (some (.ctEq c (l.cap a) (l.cap b) d))
        (l.setRel r (if s.word (l.cap a).loc = s.word (l.cap b).loc then 1 else 0)
          (joinLabel (cellLabel s (l.cap a)) (cellLabel s (l.cap b)))).next
  | mark (p : Nat) : Exec hw s c l d (.mark p) (some (.mark c p)) l.next
  | require (p : Nat) : Exec hw s c l d (.require p) (some (.require c p)) l.next
  | assert (r : Reg) : Exec hw s c l d (.assert r) (some (.clause c (decide (l.reg r ≠ 0)))) l.next
  | msgPayload (r : Reg) (m : Reg) :
      Exec hw s c l d (.msgPayload r m) none (l.set r ((l.msg m).elim 0 Msg.payload) ((l.msg m).elim 0 Msg.label)).next
  | share (k : Reg) (dst : Reg) : Exec hw s c l d (.share k dst) (some (.share c (l.reg dst) (l.cap k))) l.next
  | msgPresent (r : Reg) (m : Reg) :
      Exec hw s c l d (.msgPresent r m) none (l.set r (if (l.msg m).isSome then 1 else 0) 0).next
  | mac (r key data : Reg) (purpose : Nat) :
      Exec hw s c l d (.mac r key data purpose) (some (.crypto c (l.cap key) none purpose none d))
        (l.setRel r (hw.mac (hw.keyOf (l.cap key).loc (l.cap key).gen) (l.reg data)) (l.lab data)).next
  | flushTiming : Exec hw s c l d .flushTiming none l.next
  | preempt (r : Reg) : l.reg r ≠ c →
      Exec hw s c l d (.preempt r) (some (.preempt c (l.reg r))) (l.set r (distinct (s.held (l.reg r))).length 0).next
  /-- An allocation no base admits (every aligned base overlaps a live cell, holds one, or runs past the
      address word): the instruction still runs, creates nothing, and the handle register gets `noCap`. -/
  | allocFail (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) :
      (¬ ∃ base, (0 < l.reg size → l.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) ∧
        (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + l.reg size ≤ b) ∧
        (∀ cell, s.cells base = some cell → cell.state = .freed) ∧ base + l.reg size ≤ 2 ^ 64) →
      Exec hw s c l d (.alloc k size label kind purpose layout exec)
        (some (.allocFail c (l.reg size) label (kindOf kind) purpose d layout exec))
        (l.withCap k noCap)
  /-- An allocation that a base admits, reporting success in register `st`. -/
  | allocS (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) (base : Nat) :
      (0 < l.reg size → l.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + l.reg size ≤ b) →
      (∀ cell, s.cells base = some cell → cell.state = .freed) → base + l.reg size ≤ 2 ^ 64 →
      Exec hw s c l d (.allocS k st size label kind purpose layout exec)
        (some (.alloc c base (l.reg size) label (kindOf kind) purpose d layout exec))
        ((l.withCap k ⟨base, (s.cells base).elim 0 fun cell => cell.gen + 1, true⟩).set st 1 0)
  /-- An allocation no base admits, reporting failure in register `st`. -/
  | allocSFail (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) :
      (¬ ∃ base, (0 < l.reg size → l.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) ∧
        (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + l.reg size ≤ b) ∧
        (∀ cell, s.cells base = some cell → cell.state = .freed) ∧ base + l.reg size ≤ 2 ^ 64) →
      Exec hw s c l d (.allocS k st size label kind purpose layout exec)
        (some (.allocFail c (l.reg size) label (kindOf kind) purpose d layout exec))
        ((l.withCap k noCap).set st 0 0)

/-- The failure form is inhabited: one cell covering the whole address word admits no further allocation. -/
theorem Exec.allocFail_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (k size : Reg) (label kind purpose : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Exec hw s c l d (.alloc k size label kind purpose layout exec)
        (some (.allocFail c (l.reg size) label (kindOf kind) purpose d layout exec)) (l.withCap k noCap) := by
  refine ⟨({ dur := fun _ _ _ => 0, timingCell := fun _ => 0, touch := fun _ _ _ => 0, wall := fun _ => 0,
            isolated := fun _ => false, hash := fun _ b => b, confined := fun _ => false, faults := false,
            cpuFaults := false, crashes := false, mca := false, outsideTouches := fun _ => true,
            specBarrier := false } : Hw),
    { State.empty (fun _ => 0) none with
        cells := fun b => if b = 0 then some ⟨2 ^ 64, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ else none },
    0, { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0,
    0, 0, 0, 0, 0, fun _ => none, false, ?_⟩
  refine Exec.allocFail 0 0 0 0 0 (fun _ => none) false ?_
  rintro ⟨base, -, hdisj, -, hle⟩
  have h1 := hdisj 0 ⟨2 ^ 64, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ rfl (by decide)
  dsimp only at h1 hle
  omega

/-- The success form is inhabited: in an empty address space the first word admits an allocation. -/
theorem Exec.allocS_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (k st size : Reg) (label kind purpose : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool) (base : Nat),
      Exec hw s c l d (.allocS k st size label kind purpose layout exec)
        (some (.alloc c base (l.reg size) label (kindOf kind) purpose d layout exec))
        ((l.withCap k ⟨base, (s.cells base).elim 0 fun cell => cell.gen + 1, true⟩).set st 1 0) := by
  refine ⟨({ dur := fun _ _ _ => 0, timingCell := fun _ _ _ => 0, touch := fun _ _ _ => 0, wall := fun _ => 0,
            isolated := fun _ => false, hash := fun _ b => b, confined := fun _ => false, faults := false,
            cpuFaults := false, crashes := false, mca := false, outsideTouches := fun _ => true,
            specBarrier := false } : Hw),
    State.empty (fun _ => 0) none,
    0, { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0,
    0, 0, 0, 0, 0, 0, fun _ => none, false, 0, ?_⟩
  refine Exec.allocS 0 0 0 0 0 0 (fun _ => none) false 0 ?_ ?_ ?_ ?_
  · intro _ h2
    exact absurd h2 (by decide)
  · intro b cell hcell _
    cases hcell
  · intro cell hcell
    cases hcell
  · decide

/-- The failure form of the reporting allocation is inhabited: one cell covering the whole address word
    admits no further allocation. -/
theorem Exec.allocSFail_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (k st size : Reg) (label kind purpose : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Exec hw s c l d (.allocS k st size label kind purpose layout exec)
        (some (.allocFail c (l.reg size) label (kindOf kind) purpose d layout exec))
        ((l.withCap k noCap).set st 0 0) := by
  refine ⟨({ dur := fun _ _ _ => 0, timingCell := fun _ _ _ => 0, touch := fun _ _ _ => 0, wall := fun _ => 0,
            isolated := fun _ => false, hash := fun _ b => b, confined := fun _ => false, faults := false,
            cpuFaults := false, crashes := false, mca := false, outsideTouches := fun _ => true,
            specBarrier := false } : Hw),
    { State.empty (fun _ => 0) none with
        cells := fun b => if b = 0 then some ⟨2 ^ 64, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ else none },
    0, { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0,
    0, 0, 0, 0, 0, 0, fun _ => none, false, ?_⟩
  refine Exec.allocSFail 0 0 0 0 0 0 (fun _ => none) false ?_
  rintro ⟨base, -, hdisj, -, hle⟩
  have h1 := hdisj 0 ⟨2 ^ 64, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ rfl (by decide)
  dsimp only at h1 hle
  omega

/-- The outside steps in state `s`: a message to any running context, with any question and any payload that is
    a word (asked or not) and the label the text declares for answers to its question (`Decl.qlabel`), a
    relaxed write of an outside party, a crash when the hardware or the host may stop the machine, and a fault of the memory when the hardware has one. A confined party (`conf`: its hardware row confines
    it, by an IOMMU or by the host's memory protection) writes only through writable handles it holds, on the
    pages the cell of the handle's generation touches (the protection maps whole pages: a write beside the cell
    on such a page breaks memory safety, so a program gives an outside party only cells that fill their pages),
    inside the cell to a slot of its layout (into executable memory too, where it was given a writable handle to
    it, which breaks memory safety); it keeps its
    handle when the program frees or quarantines the cell (a device keeps its mapping), so its write may come
    after the end of the cell, which breaks memory safety: a program ends no cell an outside party may still
    write (as in B), unless it revokes the cell, which takes the mapping away (an unmapping, `State.revoked`); an unconfined party (a bus master
    without an IOMMU) writes any word of any cell, which breaks memory safety (`MemorySafe`), so only programs
    whose rows confine every outside party can be accepted. An outside party (the host, a device) may also provide
    memory: it allocates a fresh data cell of whole pages (a host maps and a device window covers whole pages; no
    key, never executable, of the label the party may receive, laid out as plain words, `rawLayout`: the host
    maps words and chooses no types) outside the durable region the text declares (the durable contents belong
    to the program alone) and grants it to a context of the program or shares it with one (a
    region the host maps, a window of device registers), never to a context that runs a declared device: no
    party outside can add a cell to what a device unit holds (a DMA device cannot add an IOMMU mapping). Memory once provided stays: a host or device that
    takes it back (unmapping it, unplugging it) stops the machine, which is a crash of the host
    (`Hw.crashes`), never a step the program sees. -/
def OutsideStep (decl : Decl) (hw : Hw) (conf : Ctx → Bool) (faults crashes : Bool) (s : State) : Step → Prop
  | .recv c m => s.started c = true ∧ m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64
  | .access c cap ev a dur => decl.outside c = true ∧
      (conf c = true → cap ∈ s.held c ∧ cap.write = true ∧ (cap.loc, cap.gen) ∉ s.revoked ∧
        ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧ OnPages hw cap.loc cell.size ev.loc ∧
        (cap.loc ≤ ev.loc → ev.loc < cap.loc + cell.size → cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width))) ∧
      ev.ctx = c ∧ ev.kind = .write ∧ ev.order = .rlx ∧ ev.rf = none ∧ ev.label = 0 ∧ a = none ∧ dur = 0 ∧
      ev.value < 2 ^ 64
  | .crash => crashes = true
  | .fault _ v => faults = true ∧ v < 2 ^ 64
  | .writeBack _ => crashes = true
  | .alloc c base size label kind _ dur layout exec => decl.outside c = true ∧ dur = 0 ∧ kind = .data ∧
      exec = false ∧ label = decl.clearance c ∧
      (∀ b n, s.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + size ≤ b) ∧
      (∀ cell, s.cells base = some cell → cell.state = .freed) ∧
      layout = rawLayout size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64
  | .grant c d cap a => decl.outside c = true ∧ decl.outside d = false ∧ Usable s c cap ∧ a = none ∧
      decl.device d = false
  | .share c d cap => decl.outside c = true ∧ decl.outside d = false ∧ Usable s c cap ∧ decl.device d = false
  | _ => False

/-- The state of a code run: the reference state, the control of every context, and the state of every
    timing cell of the hardware. -/
structure CSys where
  ref : State
  ctl : Ctx → Ctl
  uarch : Nat → Nat
  /-- The program's steps so far, each by its context and duration: what a clock that is not
      time-partitioned depends on. -/
  timeline : List (Ctx × Nat)

/-- The run is final when every started context of the program has ended. -/
def CodeFinal (decl : Decl) (u : CSys) : Prop :=
  ∀ c, u.ref.started c = true → decl.outside c = false → u.ref.ended c = true

/-- Whether another context or the outside can see a step of a context: an access to a cell that was ever
    shared, or an atomic access, and every step that synchronises, talks to the outside, passes authority,
    starts or ends a context or makes memory durable. A plain access to a cell only its context holds, the
    creation and the release of such a cell, an internal step and the check of a clause are private. -/
def visibleTo (s : State) : Option Step → Bool
  | none => false
  | some (.access _ cap ev _ _) => ev.order.atomic || s.sharedCells.contains cap.loc
  | some (.alloc ..) => false
  | some (.allocFail ..) => false
  | some (.free _ via _) => s.sharedCells.contains via.loc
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

/-- What an instruction reaches besides its memory access: the bases of the cells it names by handle register,
    the addresses it reads or writes from a number register (a nonce, the destination of a wrap) and the entries
    of the runtime's bookkeeping it reaches by number (an index into the held handles, a question, a context):
    their lines are what it touches. -/
def cellBases (l : Ctl) : Instr → List Nat
  | .free k | .quarantine k | .revoke k | .erase k | .persist k => [(l.cap k).loc]
  | .protect k => [(l.cap k).loc]
  | .grant k dst _ | .share k dst => [(l.cap k).loc, l.reg dst]
  | .pick _ i => [l.reg i]
  | .load _ k .. | .store k .. | .swap _ k .. => [(l.cap k).loc]
  | .ctEq _ a b => [(l.cap a).loc, (l.cap b).loc]
  | .crypto key nonce _ _ => (l.cap key).loc :: nonce.toList.map l.reg
  | .wrap key dest => [(l.cap key).loc, l.reg dest]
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

/-- The word a reference step writes, with its value: what a later load of a transient run may be forwarded from
    the store buffer. -/
def Step.stores : Option Step → List (Loc × Nat)
  | some (.access _ _ ev _ _) => if ev.kind.writes then [(ev.loc, ev.value)] else []
  | _ => []

/-- The choice `ch` of a transient run of context `c` fits where the run stands (control `l`, its own stores
    `fw`): the next instruction runs transiently; a load takes an entry of the bypass that exists and the
    hardware lets it take; the run is sent where the hardware may send it; a load is fed an entry of the run's
    own stores the hardware forwards; an instruction that may be passed is passed. -/
def TChoice.Fits (code : Code) (hw : Hw) (s : State) (c : Ctx) (fw : List (Loc × Nat)) (l : Ctl) : TChoice → Prop
  | .step => ∃ i, code.instr l.pc = some i ∧ i.transient hw.specBarrier hw.specFollowsCode = true ∧
      i.passable = false
  | .stale idx => (∃ r k off order ty width, code.instr l.pc = some (.load r k off order ty width)) ∧
      ∃ c' a' v f, s.bypass[idx]? = some (c', a', v, f) ∧
        ((c' = c ∧ hw.storeBypass = true ∧ (f = true → hw.specBarrier = false)) ∨ hw.bufferSampling = true)
  | .redirect pc' => hw.specFollowsCode = true →
      (∃ r t, code.instr l.pc = some (.branch r t) ∧ (pc' = t ∨ pc' = l.pc + 1)) ∨
        ∃ t, code.instr l.pc = some (.jump t) ∧ pc' = l.pc + 1
  | .forward idx => ∃ r k off order ty width a' v, code.instr l.pc = some (.load r k off order ty width) ∧
      fw[idx]? = some (a', v) ∧ (a' = l.addr k off ∨ hw.storeBypass = true)
  | .pass => ∃ i, code.instr l.pc = some i ∧ i.passable = true
  | .alloc _ => (∃ k size label kind purpose layout exec,
      code.instr l.pc = some (.alloc k size label kind purpose layout exec)) ∨
      ∃ k st size label kind purpose layout exec,
      code.instr l.pc = some (.allocS k st size label kind purpose layout exec)
  | .current _ => (∃ r k off order ty width, code.instr l.pc = some (.load r k off order ty width)) ∧
      (hw.bufferSampling = true ∨ hw.specFollowsCode = false)

/-- A transient execution of context `c` from the control `l` along the script `sc` of the hardware's
    choices: instructions of the code run with the context's registers and the current memory, without any
    architectural effect, and change only the state `w` of the timing cell, in `n` instructions; it passes a
    fence unless the hardware has a speculation barrier, and its accesses read any word. The hardware may start it at any address and send it
    anywhere, so it over-approximates every predictor. A load of it may be fed by a store the run made before
    (`fw`, the words it stored and their values), as the store buffer forwards it. A clock read in it shows what
    the clock shows (`tl` is the program's timeline), so the start and the length fix it. The script holds
    every choice of the run and no value: the values follow from the state. -/
inductive Transient (code : Code) (hw : Hw) (s : State) (c : Ctx) (tl : List (Ctx × Nat)) :
    List (Loc × Nat) → Nat → Ctl → Nat → Nat → List TChoice → Prop where
  | stop {fw : List (Loc × Nat)} {l : Ctl} {w : Nat} : Transient code hw s c tl fw 0 l w w []
  | step {fw : List (Loc × Nat)} {n : Nat} {l l' : Ctl} {w w' d : Nat} {i : Instr} {r : Option Step}
      {sc : List TChoice} :
      code.instr l.pc = some i → i.transient hw.specBarrier hw.specFollowsCode = true → i.passable = false →
      Exec hw s c l d i r l' →
      (∀ v, r = some (.clockRead c v) → hw.isolated (s.dom c) = false → v = hw.wall tl) →
      Transient code hw s c tl (Step.stores r ++ fw) n l' (hw.touch w i (touchOf l l' i)) w' sc →
      Transient code hw s c tl fw (n + 1) l w w' (.step :: sc)
  /-- A load that runs past newer stores sees a value a word held before an update of it by any context since
      the start: its own older value (speculative store bypass), the value forwarded from a store to another
      address (predictive store forwarding) or a value left in the buffers of the core (buffer sampling, which
      reaches other contexts on the same core); a fence of the context that is a speculation barrier ends only its
      own bypass, never what others sample. -/
  | stale {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' : Nat} {r k off : Reg} {order : Order}
      {ty width v lb : Nat} {f : Bool} {c' : Ctx} {a' : Loc} {sc : List TChoice} (i : Nat) :
      code.instr l.pc = some (.load r k off order ty width) →
      ((c' = c ∧ hw.storeBypass = true ∧ (f = true → hw.specBarrier = false)) ∨ hw.bufferSampling = true) →
      s.bypass[i]? = some (c', a', v, f) →
      Transient code hw s c tl fw n (l.set r v lb).next
        (hw.touch w (.load r k off order ty width) (touchOf l (l.set r v lb).next (.load r k off order ty width))) w' sc →
      Transient code hw s c tl fw (n + 1) l w w' (.stale i :: sc)
  /-- The predictor sends the run to any address at any point (a mispredicted branch inside the window, a
      non-branch taken for one), with the registers the run has; where speculation follows the code, only to
      either way of a conditional branch, or straight on past a jump (straight-line speculation). -/
  | redirect {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' : Nat} {sc : List TChoice} (pc' : Nat) :
      (hw.specFollowsCode = true → (∃ r t, code.instr l.pc = some (.branch r t) ∧ (pc' = t ∨ pc' = l.pc + 1)) ∨
        ∃ t, code.instr l.pc = some (.jump t) ∧ pc' = l.pc + 1) →
      Transient code hw s c tl fw n { l with pc := pc' } w w' sc →
      Transient code hw s c tl fw n l w w' (.redirect pc' :: sc)
  /-- A load is fed a value a store of the run wrote: to its own word (store forwarding), or to another word
      where the hardware forwards by prediction. -/
  | forward {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' : Nat} {r k off : Reg} {order : Order}
      {ty width v lb : Nat} {a' : Loc} {sc : List TChoice} (i : Nat) :
      code.instr l.pc = some (.load r k off order ty width) → fw[i]? = some (a', v) →
      (a' = l.addr k off ∨ hw.storeBypass = true) →
      Transient code hw s c tl fw n (l.set r v lb).next
        (hw.touch w (.load r k off order ty width) (touchOf l (l.set r v lb).next (.load r k off order ty width))) w' sc →
      Transient code hw s c tl fw (n + 1) l w w' (.forward i :: sc)
  /-- A lock or a join is passed as if it had succeeded, whatever its holder or the joined context does (speculative concurrent use: a critical section runs transiently while another
      context holds the lock). -/
  | pass {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' : Nat} {i : Instr} {sc : List TChoice} :
      code.instr l.pc = some i → i.passable = true →
      Transient code hw s c tl fw n l.next (hw.touch w i (touchOf l l.next i)) w' sc →
      Transient code hw s c tl fw (n + 1) l w w' (.pass :: sc)
  /-- An allocation runs transiently: the allocator hands the handle register a cell at any base the script
      names (the head of its free list, a cell another domain freed), without creating it. -/
  | alloc {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' : Nat} {k size : Reg} {label kind purpose : Nat}
      {layout : Nat → Option (Nat × Nat)} {exec : Bool} {sc : List TChoice} (base : Nat) :
      code.instr l.pc = some (.alloc k size label kind purpose layout exec) →
      Transient code hw s c tl fw n (l.withCap k ⟨base, 0, true⟩)
        (hw.touch w (.alloc k size label kind purpose layout exec)
          (touchOf l (l.withCap k ⟨base, 0, true⟩) (.alloc k size label kind purpose layout exec))) w' sc →
      Transient code hw s c tl fw (n + 1) l w w' (.alloc base :: sc)
  /-- A reporting allocation runs transiently as an allocation, reporting success in its status register. -/
  | allocS {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' : Nat} {k st size : Reg} {label kind purpose : Nat}
      {layout : Nat → Option (Nat × Nat)} {exec : Bool} {sc : List TChoice} (base : Nat) :
      code.instr l.pc = some (.allocS k st size label kind purpose layout exec) →
      Transient code hw s c tl fw n ((l.withCap k ⟨base, 0, true⟩).set st 1 0)
        (hw.touch w (.allocS k st size label kind purpose layout exec)
          (touchOf l ((l.withCap k ⟨base, 0, true⟩).set st 1 0) (.allocS k st size label kind purpose layout exec))) w' sc →
      Transient code hw s c tl fw (n + 1) l w w' (.alloc base :: sc)
  /-- A choice the run cannot take where it stands ends the run there, as the hardware squashes it: every script
      runs as far as it fits. -/
  | squash {fw : List (Loc × Nat)} {l : Ctl} {w : Nat} {ch : TChoice} {sc : List TChoice} :
      ¬ ch.Fits code hw s c fw l → Transient code hw s c tl fw 0 l w w (ch :: sc)
  /-- A load takes the word memory holds now at any address, where the core predicts load addresses or
      values (load-address and load-value prediction learn them from other loads at the same address of the
      code, another context's included) or samples its buffers, or where speculation does not follow the code
      (another process reads memory through the host's speculation): rows `bufferSamplingOff` and
      `speculationFollowsCode` together name the hardware that does none of these. -/
  | current {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' : Nat} {r k off : Reg} {order : Order}
      {ty width lb : Nat} {sc : List TChoice} (a : Nat) :
      code.instr l.pc = some (.load r k off order ty width) → (hw.bufferSampling = true ∨ hw.specFollowsCode = false) →
      Transient code hw s c tl fw n (l.set r (s.word a) lb).next
        (hw.touch w (.load r k off order ty width)
          (touchOf l (l.set r (s.word a) lb).next (.load r k off order ty width))) w' sc →
      Transient code hw s c tl fw (n + 1) l w w' (.current a :: sc)

/-- The events of a code run: a step of context `c` with its reference step and whether it is visible,
    or a step of the outside. -/
inductive CEv where
  /-- Context `c` executes an instruction that takes `dur`, with its reference step, if any, and leaves the
      timing cell `cell` of its domain in state `w`. -/
  | act (c : Ctx) (r : Option Step) (visible : Bool) (dur cell w : Nat)
  | env (r : Step)
  /-- The hardware executes `n` instructions of context `c` transiently from address `pc` along the script
      `sc` of its choices; nothing but the timing cell `cell` of its domain changes, to the state `w`. -/
  | spec (c : Ctx) (pc n cell w : Nat) (sc : List TChoice)
  /-- The outside sets the state of the timing cell `cell` it shares to `w`. -/
  | noise (cell w : Nat)
  /-- The hardware changes register `r` of context `c` by itself at its address `pc` (a fault of a register or
      of the result of an instruction): its number to `v` and its handle to `cap`, which may be any handle,
      since a pointer is a number in a register. -/
  | glitch (c : Ctx) (pc : Nat) (r : Reg) (v : Nat) (cap : Cap)

/-- Apply an optional reference step. -/
def applyOpt (s : State) : Option Step → State
  | none => s
  | some r => r.apply s

/-- The control after an outside step: a crash restarts every context at its entry. -/
def afterOutside (code : Code) (r : Step) (ctl : Ctx → Ctl) : Ctx → Ctl :=
  match r with
  | .crash => Ctl.init code
  | _ => ctl

/-- One step of the code `code` with declarations `decl` under the hardware choice `hw`: the duration of an
    instruction depends on the state of its domain's timing cell, which the instruction then changes; a started, not ended
    context of the program executes the instruction at its address, and its tick charges the duration to the
    context's domain, or the outside acts. -/
inductive CStep (code : Code) (decl : Decl) (hw : Hw) : CSys → Option CEv → CSys → Prop where
  | act {u : CSys} {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} :
      ¬ CodeFinal decl u → decl.outside c = false → u.ref.started c = true → u.ref.ended c = false →
      code.instr (u.ctl c).pc = some i →
      Exec hw u.ref c (u.ctl c) (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i)) i r l →
      (∀ v, r = some (.clockRead c v) → hw.isolated (u.ref.dom c) = false → v = hw.wall u.timeline) →
      CStep code decl hw u (some (.act c r (visibleTo u.ref r)
          (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i)) (hw.timingCell (u.ref.dom c))
          (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) i (touchOf (u.ctl c) l i))))
        ⟨Step.apply (applyOpt u.ref r) (.tick c (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))),
          upd u.ctl c l,
          upd u.uarch (hw.timingCell (u.ref.dom c))
            (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) i (touchOf (u.ctl c) l i)),
          u.timeline ++ [(c, hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))]⟩
  | env {u : CSys} {r : Step} :
      (¬ CodeFinal decl u ∨ r = .crash) → OutsideStep decl hw hw.confined hw.faults hw.crashes u.ref r →
      CStep code decl hw u (some (.env r)) ⟨r.apply u.ref, afterOutside code r u.ctl, u.uarch, u.timeline⟩
  | spec {u : CSys} {c : Ctx} {pc n w : Nat} {sc : List TChoice} :
      ¬ CodeFinal decl u → decl.outside c = false → u.ref.started c = true → u.ref.ended c = false →
      pc = (u.ctl c).pc →
      Transient code hw u.ref c u.timeline [] n { u.ctl c with pc := pc } (u.uarch (hw.timingCell (u.ref.dom c))) w sc →
      CStep code decl hw u (some (.spec c pc n (hw.timingCell (u.ref.dom c)) w sc)) ⟨u.ref, u.ctl, upd u.uarch (hw.timingCell (u.ref.dom c)) w, u.timeline⟩
  | noise {u : CSys} {cell w : Nat} :
      ¬ CodeFinal decl u → hw.outsideTouches cell = true →
      CStep code decl hw u (some (.noise cell w)) ⟨u.ref, u.ctl, upd u.uarch cell w, u.timeline⟩
  | glitch {u : CSys} {c : Ctx} {r : Reg} {v : Nat} {cap : Cap} :
      ¬ CodeFinal decl u → hw.cpuFaults = true → decl.outside c = false → u.ref.started c = true →
      u.ref.ended c = false →
      CStep code decl hw u (some (.glitch c (u.ctl c).pc r v cap))
        ⟨u.ref, upd u.ctl c { (u.ctl c).set r v ((u.ctl c).lab r) with cap := upd (u.ctl c).cap r cap },
          u.uarch, u.timeline⟩

/-- The reference steps an event emits: an instruction its step, if any, then its tick and then its touch of
    the timing cell; an outside step itself; a transient run and a touch of the outside their timing step; a
    fault of a register its step, which B reads as an event of the context. -/
def CEv.emit : Option CEv → List Step
  | some (.act c r _ d cell w) => r.toList ++ [.tick c d, .touch c cell w]
  | some (.env r) => [r]
  | some (.spec c pc n cell w sc) => [.spec c pc n cell w sc]
  | some (.noise cell w) => [.noise cell w]
  | some (.glitch c pc r v cap) => [.glitch c pc r v cap]
  | none => []

/-- The start of a code run: the empty reference state and every context at its entry. -/
def codeInit (code : Code) (dom : Ctx → Domain) (dur : Option (Nat × Nat) := none) : CSys :=
  ⟨State.empty dom dur, Ctl.init code, fun _ => 0, []⟩

end Gabbro.Core.Ref
