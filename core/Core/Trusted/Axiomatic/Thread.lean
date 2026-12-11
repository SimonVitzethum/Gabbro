module

public import Core.Trusted.Axiomatic.ThreadBase
public import Core.Trusted.Axiomatic.OfEvents

/-
  Machine B executes code too, without machine A. An execution of a program is an event graph whose every
  context follows the code from its entry: the events of a context, in program order, are the events its
  instructions produce, each instruction followed by its tick, which carries its duration as the state of
  its domain's timing cell gives it, and its touch, which changes that state, with every choice
  the code leaves open read off the graph — a load returns the value of the write it reads from (zero when it
  names none), a picked handle is the one at the picked position of the handles the context holds there, in
  the order machine A keeps them, a taken answer, and the answer an effect takes as its authority, is the newest answer of its question the context received since the last crash. Answers may arrive at any point.
  A crash may come at any point where the hardware or the host may stop the machine: it is ordered with every event, every context of the program that has not
  ended starts again from its entry in the domain it started in, every word falls back to its durable
  contents, every lock is free, and every question and answer before it is forgotten. Outside parties
  write any word of any cell they hold, and touch any timing cell they share. The hardware may run any
  instructions of a context transiently between two of its instructions; that changes only the timing cell
  of its domain, as the instructions it runs touch it. A clock shows the wall clock of the ticks before it, and in a
  time-partitioned domain the time of the ticks charged to that domain, each tick to the domain its context
  is in there.
  The runtime of the language is part of what an execution is:
  allocations take fresh ranges and generations, a read returns an update of its word that every crash
  since may have kept (zero when there is none) and none that a later update, which certainly holds at the
  read, replaced along happens-before (writes to a word have no order beyond happens-before and the one order
  of sequentially consistent accesses; the rest is in `Runtime`), a lock is held by one
  context at a time, and an answer answers a question that was asked; `Runtime` lists every such assumption,
  and nothing else is assumed: every guarantee of `Consistent` is then a claim about
  the program.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An instruction step of context `c` that produces no event but its tick; `n` is the index of the
    context's next event, which is that tick in a run of A (or the size of the run). -/
inductive Silent (x : Execution) (hashf : Nat → Nat → Nat) (c : Ctx) (n : Nat) (t : TCtl) : Instr → TCtl → Prop where
  | const (r : Reg) (v : Nat) : Silent x hashf c n t (.const r v) (t.put r v 0).next
  | arith (o : ArithOp) (r a b : Reg) : Silent x hashf c n t (.arith o r a b) (t.put r (o.eval (t.reg a) (t.reg b)) (joinLabel (t.lab a) (t.lab b))).next
  | jump (k : Nat) : Silent x hashf c n t (.jump k) { t with pc := k }
  | branchTaken (r : Reg) (k : Nat) : t.reg r ≠ 0 → Silent x hashf c n t (.branch r k) { t with pc := k }
  | branchNext (r : Reg) (k : Nat) : t.reg r = 0 → Silent x hashf c n t (.branch r k) t.next
  | take (m q : Reg) (j : Nat) (msg : Message) :
      x.event j = some (.recv c msg) → msg.qid = t.reg q → Hb x j n → ¬ x.CrashBetween j n →
      (∀ j' msg', x.event j' = some (.recv c msg') → msg'.qid = t.reg q → Hb x j' n → ¬ x.CrashBetween j' n →
        j' = j ∨ Hb x j' j) →
      Silent x hashf c n t (.take m q) { t with msg := fun r => if r = m then some (j, msg) else t.msg r, pc := t.pc + 1 }
  | takeNone (m q : Reg) :
      (∀ j msg, x.event j = some (.recv c msg) → msg.qid = t.reg q → Hb x j n → x.CrashBetween j n) →
      Silent x hashf c n t (.take m q) { t with msg := fun r => if r = m then none else t.msg r, pc := t.pc + 1 }
  | hash (r a b : Reg) :
      Silent x hashf c n t (.hash r a b) (t.put r (hashf (t.reg a) (t.reg b)) (joinLabel (t.lab a) (t.lab b))).next
  | msgPresent (r m : Reg) :
      Silent x hashf c n t (.msgPresent r m) (t.put r (if (t.msg m).isSome then 1 else 0) 0).next
  | msgPayload (r m : Reg) :
      Silent x hashf c n t (.msgPayload r m) (t.put r ((t.msg m).elim 0 fun p => p.2.payload) ((t.msg m).elim 0 fun p => p.2.label)).next
  | pick (k i : Reg) :
      Silent x hashf c n t (.pick k i)
        { t with cap := fun r => if r = k then ((x.heldList c n)[t.reg i]?).getD noHandle else t.cap r, pc := t.pc + 1 }
  | flushTiming : Silent x hashf c n t .flushTiming t.next

/-- An instruction step of context `c` that produces the event `e` at index `i`. -/
inductive Emits (x : Execution) (hw : Hw) (dur : Instr → Nat) (c : Ctx) (i : Nat) (t : TCtl) :
    Instr → Ev → TCtl → Prop where
  | alloc (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
      (base gen owner : Nat) :
      x.DomainAt c i owner → (0 < t.reg size → t.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      base + t.reg size ≤ 2 ^ 64 →
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.alloc c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout)
        { t with cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r, pc := t.pc + 1 }
  | free (k : Reg) : Emits x hw dur c i t (.free k) (.free c (t.cap k) (dur (.free k))) t.next
  | load (r k off : Reg) (order : Order) (ty width : Nat) (rf : Option Nat) (v lb : Nat) :
      ReadValue x rf v → x.CellLabel (t.cap k) lb →
      Emits x hw dur c i t (.load r k off order ty width)
        (.access (t.cap k) ⟨c, .read, t.addr k off, order, v, rf, width, ty, 0⟩ none
          (dur (.load r k off order ty width)))
        (t.put r v (joinLabel lb (t.lab off))).next
  | store (k off v : Reg) (order : Order) (ty width : Nat) (auth : Option Reg) (ai : Option Nat) :
      AuthIdx x c i t auth ai →
      Emits x hw dur c i t (.store k off v order ty width auth)
        (.access (t.cap k) ⟨c, .write, t.addr k off, order, t.reg v, none, width, ty, joinLabel (t.lab v) (t.lab off)⟩
          ai (dur (.store k off v order ty width auth)))
        t.next
  | swap (r k off v : Reg) (order : Order) (ty width : Nat) (rf : Option Nat) (old lb : Nat) :
      ReadValue x rf old → x.CellLabel (t.cap k) lb →
      Emits x hw dur c i t (.swap r k off v order ty width)
        (.access (t.cap k) ⟨c, .rmw, t.addr k off, order, t.reg v, rf, width, ty, joinLabel (t.lab v) (t.lab off)⟩ none
          (dur (.swap r k off v order ty width)))
        (t.put r old (joinLabel lb (t.lab off))).next
  | fence (order : Order) : Emits x hw dur c i t (.fence order) (.fence c order) t.next
  | send (q p : Reg) (label channel : Nat) (released : Bool) (auth : Option Reg) (ai : Option Nat) :
      AuthIdx x c i t auth ai →
      Emits x hw dur c i t (.send q p label channel released auth)
        (.send c ⟨t.reg q, joinLabel (joinLabel label (t.lab q)) (if released && t.rel p then 0 else t.lab p), t.reg p⟩
          channel (released && t.rel p) ai)
          t.next
  | ask (q : Reg) : Emits x hw dur c i t (.ask q) (.ask c (t.reg q)) t.next
  | grant (k dst : Reg) (auth : Option Reg) (ai : Option Nat) :
      AuthIdx x c i t auth ai →
      Emits x hw dur c i t (.grant k dst auth) (.grant c (t.reg dst) (t.cap k) ai) t.next
  | quarantine (k : Reg) : Emits x hw dur c i t (.quarantine k) (.quarantine c (t.cap k)) t.next
  | revoke (k : Reg) : Emits x hw dur c i t (.revoke k) (.revoke c (t.cap k)) t.next
  | erase (k : Reg) : Emits x hw dur c i t (.erase k) (.erase c (t.cap k)) t.next
  | persist (k : Reg) : Emits x hw dur c i t (.persist k) (.persist c (t.cap k)) t.next
  | protect (k : Reg) : Emits x hw dur c i t (.protect k) (.protect c (t.cap k)) t.next
  | spawn (r : Reg) (d : Nat) : Emits x hw dur c i t (.spawn r d) (.spawn c (t.reg r) d) t.next
  | join (r : Reg) : Emits x hw dur c i t (.join r) (.join c (t.reg r)) t.next
  | switchDomain (d : Nat) : Emits x hw dur c i t (.switchDomain d) (.switchDomain c d) t.cleared
  | clock (r : Reg) (v : Nat) :
      (∃ dm, x.DomainAt c i dm ∧ (hw.isolated dm = false → v = hw.wall (x.timelineBefore i)) ∧
        (hw.isolated dm = true → ∃ f : Nat → Nat,
          (∀ k c' d, k < i → x.event k = some (.tick c' d) → x.DomainAt c' k (f k)) ∧ v = x.elapsedWith f dm i)) →
      Emits x hw dur c i t (.clock r) (.clockRead c v) (t.put r v 0).next
  | crypto (key : Reg) (nonce : Option Reg) (purpose : Nat) (algo : Option Reg) (nv : Option (Loc × Nat))
      (ai : Option Nat) (nf : Option Nat) : AuthIdx x c i t algo ai →
      (match nonce, nv with
        | none, none => nf = none
        | some r, some (l, v) => l = t.reg r ∧ ReadsAt x i l nf v
        | _, _ => False) →
      Emits x hw dur c i t (.crypto key nonce purpose algo)
        (.crypto c (t.cap key) nv purpose ai (dur (.crypto key nonce purpose algo)) nf) t.next
  | wrap (key dest : Reg) : Emits x hw dur c i t (.wrap key dest) (.wrap c (t.cap key) (t.reg dest)) t.next
  | lock (l rank : Nat) : Emits x hw dur c i t (.lock l rank) (.lockAcquire c l rank) t.next
  | lockWait (l rank : Nat) : Emits x hw dur c i t (.lock l rank) (.lockWait c l) t
  | unlock (l : Nat) : Emits x hw dur c i t (.unlock l) (.lockRelease c l) t.next
  | ctEq (r a b : Reg) (va vb la lb : Nat) (fa fb : Option Nat) :
      x.CellLabel (t.cap a) la → x.CellLabel (t.cap b) lb →
      ReadsAt x i (t.cap a).base fa va → ReadsAt x i (t.cap b).base fb vb →
      Emits x hw dur c i t (.ctEq r a b) (.ctEq c (t.cap a) (t.cap b) (dur (.ctEq r a b)) fa fb)
        (t.putRel r (if va = vb then 1 else 0) (joinLabel la lb)).next
  | mark (p : Nat) : Emits x hw dur c i t (.mark p) (.mark c p) t.next
  | require (p : Nat) : Emits x hw dur c i t (.require p) (.require c p) t.next
  | assert (r : Reg) : Emits x hw dur c i t (.assert r) (.clause c (decide (t.reg r ≠ 0))) t.next
  | share (k dst : Reg) : Emits x hw dur c i t (.share k dst) (.share c (t.reg dst) (t.cap k)) t.next
  | mac (r key data : Reg) (purpose : Nat) :
      Emits x hw dur c i t (.mac r key data purpose)
        (.crypto c (t.cap key) none purpose none (dur (.mac r key data purpose)) none)
        (t.putRel r (hw.mac (hw.keyOf (t.cap key).base (t.cap key).gen) (t.reg data)) (t.lab data)).next
  /-- The handles that pass are those the context forced out holds there. -/
  | preempt (r : Reg) : t.reg r ≠ c →
      Emits x hw dur c i t (.preempt r) (.preempt c (t.reg r) (x.heldList (t.reg r) i))
        (t.put r (distinct (x.heldList (t.reg r) i)).length 0).next
  /-- An allocation no base admits at `i`: every aligned base within the address word overlaps a blocked
      cell there or holds one. Nothing is created; the handle register receives the empty handle. -/
  | allocFail (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) :
      (¬ ∃ base, (0 < t.reg size → t.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) ∧
        base + t.reg size ≤ 2 ^ 64 ∧
        (∀ b sz gen, x.BlockedAt b gen i → b + sz ≤ base ∨ base + t.reg size ≤ b) ∧
        (∀ gen, ¬ x.BlockedAt base gen i)) →
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout exec)
        { t with cap := fun r => if r = k then noHandle else t.cap r, pc := t.pc + 1 }
  /-- An allocation a base admits, reporting success in register `st`. -/
  | allocS (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
      (base gen owner : Nat) :
      x.DomainAt c i owner → (0 < t.reg size → t.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      base + t.reg size ≤ 2 ^ 64 →
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.alloc c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout)
        (({ t with cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r, pc := t.pc + 1 }).put st 1 0)
  /-- An allocation no base admits, reporting failure in register `st`. -/
  | allocSFail (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) :
      (¬ ∃ base, (0 < t.reg size → t.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) ∧
        base + t.reg size ≤ 2 ^ 64 ∧
        (∀ b sz gen, x.BlockedAt b gen i → b + sz ≤ base ∨ base + t.reg size ≤ b) ∧
        (∀ gen, ¬ x.BlockedAt base gen i)) →
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout exec)
        (({ t with cap := fun r => if r = k then noHandle else t.cap r, pc := t.pc + 1 }).put st 0 0)

/-- The failure form is inhabited on B too: one allocation covering the whole address word blocks every
    later allocation. -/
theorem Emits.allocFail_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (k size : Reg)
      (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout exec)
        { t with cap := fun r => if r = k then noHandle else t.cap r, pc := t.pc + 1 } := by
  refine ⟨Execution.ofList [.alloc 0 0 (2 ^ 64) 0 0 0 .data 0 0 (fun _ => none)] (fun _ => 0),
    { dur := fun _ _ _ => 0, timingCell := fun _ => 0, touch := fun _ _ _ => 0, wall := fun _ => 0,
            isolated := fun _ => false, hash := fun _ b => b, confined := fun _ => false, faults := false,
            cpuFaults := false, crashes := false, mca := false, outsideTouches := fun _ => true,
            specBarrier := false },
    fun _ => 0, 0, 1,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 },
    0, 0, 0, 0, 0, fun _ => none, false, ?_⟩
  refine Emits.allocFail 0 0 0 0 0 (fun _ => none) false ?_
  rintro ⟨base, -, hle, hdisj, -⟩
  have hb : (Execution.ofList [.alloc 0 0 (2 ^ 64) 0 0 0 .data 0 0 (fun _ => none)] (fun _ => 0)).BlockedAt 0 0 1 :=
    ⟨2 ^ 64, .live, rfl, by decide⟩
  have h1 := hdisj 0 (2 ^ 64) 0 hb
  dsimp only at h1 hle
  omega

/-- The success form is inhabited on B too: in the empty execution the first word admits an allocation. -/
theorem Emits.allocS_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (k st size : Reg)
      (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) (base gen owner : Nat),
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.alloc c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout)
        (({ t with cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r, pc := t.pc + 1 }).put st 1 0) := by
  refine ⟨Execution.ofList [] (fun _ => 0),
    { dur := fun _ _ _ => 0, timingCell := fun _ _ _ => 0, touch := fun _ _ _ => 0, wall := fun _ => 0,
            isolated := fun _ => false, hash := fun _ b => b, confined := fun _ => false, faults := false,
            cpuFaults := false, crashes := false, mca := false, outsideTouches := fun _ => true,
            specBarrier := false },
    fun _ => 0, 0, 0,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 },
    0, 0, 0, 0, 0, 0, fun _ => none, false, 0, 0, 0, ?_⟩
  refine Emits.allocS 0 0 0 0 0 0 (fun _ => none) false 0 0 0 ?_ ?_ ?_
  · exact Or.inr ⟨fun _ _ _ he => by cases he, Or.inr ⟨fun _ _ _ he => by cases he, rfl⟩⟩
  · intro _ h2
    exact absurd h2 (by decide)
  · decide

/-- The failure form of the reporting allocation is inhabited on B too: one allocation covering the whole
    address word blocks every later one. -/
theorem Emits.allocSFail_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (k st size : Reg)
      (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout exec)
        (({ t with cap := fun r => if r = k then noHandle else t.cap r, pc := t.pc + 1 }).put st 0 0) := by
  refine ⟨Execution.ofList [.alloc 0 0 (2 ^ 64) 0 0 0 .data 0 0 (fun _ => none)] (fun _ => 0),
    { dur := fun _ _ _ => 0, timingCell := fun _ _ _ => 0, touch := fun _ _ _ => 0, wall := fun _ => 0,
            isolated := fun _ => false, hash := fun _ b => b, confined := fun _ => false, faults := false,
            cpuFaults := false, crashes := false, mca := false, outsideTouches := fun _ => true,
            specBarrier := false },
    fun _ => 0, 0, 1,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 },
    0, 0, 0, 0, 0, 0, fun _ => none, false, ?_⟩
  refine Emits.allocSFail 0 0 0 0 0 0 (fun _ => none) false ?_
  rintro ⟨base, -, hle, hdisj, -⟩
  have hb : (Execution.ofList [.alloc 0 0 (2 ^ 64) 0 0 0 .data 0 0 (fun _ => none)] (fun _ => 0)).BlockedAt 0 0 1 :=
    ⟨2 ^ 64, .live, rfl, by decide⟩
  have h1 := hdisj 0 (2 ^ 64) 0 hb
  dsimp only at h1 hle
  omega

/-- The index of the next event of a list, or the size of the run when there is none. -/
def nextIndex (x : Execution) : List (Nat × Ev) → Nat
  | [] => x.size
  | (i, _) :: _ => i

/-- The choice `ch` of a transient run of context `c` at event `i` fits where the run stands, as A's
    `TChoice.Fits`, with the bypass B reads off its events. -/
def _root_.Gabbro.Core.Ref.TChoice.FitsB (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (i : Nat) (fw : List (Nat × Nat)) (t : TCtl) :
    TChoice → Prop
  | .step => ∃ ins, code.instr t.pc = some ins ∧ ins.transient hw.specBarrier hw.specFollowsCode = true ∧
      ins.passable = false
  | .stale idx => (∃ r k off order ty width, code.instr t.pc = some (.load r k off order ty width)) ∧
      ∃ c' l' j f, (x.bypassAt i)[idx]? = some (c', l', j, f) ∧
        ((c' = c ∧ hw.storeBypass = true ∧ (f = true → hw.specBarrier = false)) ∨ hw.bufferSampling = true)
  | .redirect pc' => hw.specFollowsCode = true →
      (∃ r tg, code.instr t.pc = some (.branch r tg) ∧ (pc' = tg ∨ pc' = t.pc + 1)) ∨
        ∃ tg, code.instr t.pc = some (.jump tg) ∧ pc' = t.pc + 1
  | .forward idx => ∃ r k off order ty width a' v, code.instr t.pc = some (.load r k off order ty width) ∧
      fw[idx]? = some (a', v) ∧ (a' = t.addr k off ∨ hw.storeBypass = true)
  | .pass => ∃ ins, code.instr t.pc = some ins ∧ ins.passable = true
  | .alloc _ => (∃ k size label kind purpose layout exec,
      code.instr t.pc = some (.alloc k size label kind purpose layout exec)) ∨
      ∃ k st size label kind purpose layout exec,
      code.instr t.pc = some (.allocS k st size label kind purpose layout exec)
  | .current _ => (∃ r k off order ty width, code.instr t.pc = some (.load r k off order ty width)) ∧
      (hw.bufferSampling = true ∨ hw.specFollowsCode = false)

/-- A transient run of context `c` at event `i` from control `t` along the script `sc` of the hardware's
    choices: `n` instructions of the code run with the context's registers and what the execution lets them read
    there, without any event, and change only the state `w` of the timing cell to `w'`, as in A (`Transient`);
    labels play no part in it. It passes a fence unless the hardware has a speculation barrier, and its accesses
    reach any word. A read of it sees the
    newest update that still holds (`Ev.RfVisible`), as A's reads see memory, unless the script lets it take an
    entry of the bypass; the script names every choice and no value. -/
inductive TransientB (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (i : Nat) :
    List (Nat × Nat) → Nat → TCtl → Nat → Nat → List TChoice → Prop where
  | done {fw : List (Nat × Nat)} {t : TCtl} {w : Nat} : TransientB x code hw c i fw 0 t w w []
  | silent {fw : List (Nat × Nat)} {n : Nat} {t t' : TCtl} {ins : Instr} {w w' : Nat} {sc : List TChoice}
      (lab : Reg → Nat) :
      code.instr t.pc = some ins → ins.transient hw.specBarrier hw.specFollowsCode = true → ins.passable = false →
      Silent x hw.hash c i t ins t' →
      TransientB x code hw c i fw n { t' with lab := lab } (hw.touch w ins (t.touchOf t' ins)) w' sc →
      TransientB x code hw c i fw (n + 1) t w w' (.step :: sc)
  | emit {fw : List (Nat × Nat)} {n : Nat} {t t' : TCtl} {ins : Instr} {e : Ev} {w w' : Nat} {sc : List TChoice}
      (dur : Instr → Nat) (lab : Reg → Nat) :
      code.instr t.pc = some ins → ins.transient hw.specBarrier hw.specFollowsCode = true → ins.passable = false →
      Emits x hw dur c i t ins e t' →
      (∀ w, e.ReadsFrom w → w < i) → e.RfVisible x.durRegion (x.upTo i) →
      TransientB x code hw c i (e.stores ++ fw) n { t' with lab := lab } (hw.touch w ins (t.touchOf t' ins)) w' sc →
      TransientB x code hw c i fw (n + 1) t w w' (.step :: sc)
  /-- A load that runs past newer stores sees the value a word held before an update of it by any context (a
      write, or a zeroing by an allocation or an erasure), the entry `idx` of the bypass (`Execution.bypassAt`):
      store bypass, forwarding to another address and buffer sampling, as in A; for the context's own bypass
      where fences are speculation barriers, only while no fence of it came since. -/
  | stale {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' : Nat} {r k off : Reg} {order : Order} {ty width v lb j : Nat}
      {f : Bool} {c' : Ctx} {l' : Nat} {sc : List TChoice} (idx : Nat) :
      code.instr t.pc = some (.load r k off order ty width) →
      ((c' = c ∧ hw.storeBypass = true ∧ (f = true → hw.specBarrier = false)) ∨ hw.bufferSampling = true) →
      (x.bypassAt i)[idx]? = some (c', l', j, f) → ReadValue x (visibleUpdate x.durRegion (x.upTo j) l') v →
      TransientB x code hw c i fw n (t.put r v lb).next
        (hw.touch w (.load r k off order ty width) (t.touchOf (t.put r v lb).next (.load r k off order ty width))) w' sc →
      TransientB x code hw c i fw (n + 1) t w w' (.stale idx :: sc)
  | halt {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' : Nat} {sc : List TChoice} :
      code.instr t.pc = some .stop →
      TransientB x code hw c i fw n t (hw.touch w .stop (t.touchOf t .stop)) w' sc →
      TransientB x code hw c i fw (n + 1) t w w' (.step :: sc)
  /-- The predictor sends the run to any address at any point, with the registers the run has, as in A. -/
  | redirect {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' : Nat} {sc : List TChoice} (pc' : Nat) :
      (hw.specFollowsCode = true → (∃ r tg, code.instr t.pc = some (.branch r tg) ∧ (pc' = tg ∨ pc' = t.pc + 1)) ∨
        ∃ tg, code.instr t.pc = some (.jump tg) ∧ pc' = t.pc + 1) →
      TransientB x code hw c i fw n { t with pc := pc' } w w' sc →
      TransientB x code hw c i fw n t w w' (.redirect pc' :: sc)
  /-- A load is fed a value a store of the run wrote, its entry `idx`: to its own word, or to another word where
      the hardware forwards by prediction, as in A. -/
  | forward {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' : Nat} {r k off : Reg} {order : Order}
      {ty width v lb a' : Nat} {sc : List TChoice} (idx : Nat) :
      code.instr t.pc = some (.load r k off order ty width) → fw[idx]? = some (a', v) →
      (a' = t.addr k off ∨ hw.storeBypass = true) →
      TransientB x code hw c i fw n (t.put r v lb).next
        (hw.touch w (.load r k off order ty width) (t.touchOf (t.put r v lb).next (.load r k off order ty width))) w' sc →
      TransientB x code hw c i fw (n + 1) t w w' (.forward idx :: sc)
  /-- A lock or a join is passed as if it had succeeded, as in A. -/
  | pass {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' : Nat} {ins : Instr} {sc : List TChoice} :
      code.instr t.pc = some ins → ins.passable = true →
      TransientB x code hw c i fw n t.next (hw.touch w ins (t.touchOf t.next ins)) w' sc →
      TransientB x code hw c i fw (n + 1) t w w' (.pass :: sc)
  /-- An allocation runs transiently and hands the handle register a cell at any base the script names, as in A. -/
  | alloc {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' : Nat} {k size : Reg} {label kind purpose : Nat}
      {layout : Nat → Option (Nat × Nat)} {exec : Bool} {sc : List TChoice} (base : Nat) :
      code.instr t.pc = some (.alloc k size label kind purpose layout exec) →
      TransientB x code hw c i fw n { t with cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r, pc := t.pc + 1 }
        (hw.touch w (.alloc k size label kind purpose layout exec)
          (t.touchOf { t with cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r, pc := t.pc + 1 }
            (.alloc k size label kind purpose layout exec))) w' sc →
      TransientB x code hw c i fw (n + 1) t w w' (.alloc base :: sc)
  /-- A reporting allocation runs transiently as an allocation, reporting success in its status register. -/
  | allocS {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' : Nat} {k st size : Reg} {label kind purpose : Nat}
      {layout : Nat → Option (Nat × Nat)} {exec : Bool} {sc : List TChoice} (base : Nat) :
      code.instr t.pc = some (.allocS k st size label kind purpose layout exec) →
      TransientB x code hw c i fw n (({ t with cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r, pc := t.pc + 1 }).put st 1 0)
        (hw.touch w (.allocS k st size label kind purpose layout exec)
          (t.touchOf (({ t with cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r, pc := t.pc + 1 }).put st 1 0)
            (.allocS k st size label kind purpose layout exec))) w' sc →
      TransientB x code hw c i fw (n + 1) t w w' (.alloc base :: sc)
  /-- A choice the run cannot take where it stands ends the run there, as in A. -/
  | squash {fw : List (Nat × Nat)} {t : TCtl} {w : Nat} {ch : TChoice} {sc : List TChoice} :
      ¬ ch.FitsB x code hw c i fw t → TransientB x code hw c i fw 0 t w w (ch :: sc)
  /-- A load takes the word memory holds now at any address, as in A. -/
  | current {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' : Nat} {r k off : Reg} {order : Order}
      {ty width v lb : Nat} {sc : List TChoice} (a : Nat) :
      code.instr t.pc = some (.load r k off order ty width) → (hw.bufferSampling = true ∨ hw.specFollowsCode = false) →
      ReadValue x (visibleUpdate x.durRegion (x.upTo i) a) v →
      TransientB x code hw c i fw n (t.put r v lb).next
        (hw.touch w (.load r k off order ty width) (t.touchOf (t.put r v lb).next (.load r k off order ty width))) w' sc →
      TransientB x code hw c i fw (n + 1) t w w' (.current a :: sc)

/-- What may follow the end of a context in domain `dm` from control `t` before a crash: the tick and the touch
    of its stop, once each, and answers that still arrive. -/
def StopTail (x : Execution) (hw : Hw) (c : Ctx) (dm : Nat) (t : TCtl) (evs : List (Nat × Ev)) : Prop :=
  (∀ p ∈ evs, (∃ m, p.2 = .recv c m) ∨
    p.2 = .tick c (hw.dur .stop (x.uarchAt p.1 (hw.timingCell dm)) (t.view .stop)) ∨
    p.2 = .touch c (hw.timingCell dm) (hw.touch (x.uarchAt p.1 (hw.timingCell dm)) .stop (t.touchOf t .stop))) ∧
  (∀ p ∈ evs, ∀ q ∈ evs, (∃ d, p.2 = .tick c d) → (∃ d, q.2 = .tick c d) → p.1 = q.1) ∧
  (∀ p ∈ evs, ∀ q ∈ evs, (∃ a b, p.2 = .touch c a b) → (∃ a b, q.2 = .touch c a b) → p.1 = q.1)

/-- Context `c` with control `t` follows the code through the indexed events `evs` on the hardware `hw`. -/
inductive Thread (x : Execution) (code : Code) (hw : Hw) (c : Ctx) : TCtl → List (Nat × Ev) → Prop where
  /-- A context may stop producing events at any point. -/
  | done (t : TCtl) : Thread x code hw c t []
  /-- An instruction without an event; it owes its tick and its touch of the timing cell `hw.timingCell dm`
      of its domain, which it finds in state `w`. -/
  | silent {t t' : TCtl} {ins : Instr} {evs : List (Nat × Ev)} (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins → Silent x hw.hash c (nextIndex x evs) t ins t' →
      x.DomainAt c (nextIndex x evs) dm →
      Thread x code hw c
        { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ } evs →
      Thread x code hw c t evs
  /-- An instruction with an event; it owes its tick and its touch. -/
  | emit {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev} {evs : List (Nat × Ev)} (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins →
      Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) c i t ins e t' → x.DomainAt c i dm →
      Thread x code hw c
        { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ } evs →
      Thread x code hw c t ((i, e) :: evs)
  /-- The tick of the last instruction charges its duration from the state its timing cell has there. -/
  | tick {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)} :
      t.owed = some p → p.ticked = false → x.uarchAt i p.cell = p.w →
      Thread x code hw c { t with owed := some { p with ticked := true } } evs →
      Thread x code hw c t ((i, .tick c (hw.dur p.ins p.w p.view)) :: evs)
  /-- The touch of the last instruction changes the state of its timing cell. -/
  | touch {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)} :
      t.owed = some p → p.ticked = true → Thread x code hw c { t with owed := none } evs →
      Thread x code hw c t ((i, .touch c p.cell (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs)
  /-- A transient run between two instructions, from where the context stands (the script sends it elsewhere),
      of the timing cell of its domain. -/
  | spec {t : TCtl} {i pc n w : Nat} {sc : List TChoice} {evs : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → x.DomainAt c i dm → pc = t.pc →
      TransientB x code hw c i [] n { t with pc := pc } (x.uarchAt i (hw.timingCell dm)) w sc →
      Thread x code hw c t evs → Thread x code hw c t ((i, .spec c pc n (hw.timingCell dm) w sc) :: evs)
  /-- The context ends; nothing of it follows but the tick and the touch of its stop and answers that still
      arrive, and no crash. -/
  | stop {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → StopTail x hw c dm t evs →
      Thread x code hw c t ((i, .endCtx c) :: evs)
  /-- The context ends, and after the tick and touch of its stop and answers a crash comes: the context starts
      again from its entry. -/
  | stopCrash {t : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → StopTail x hw c dm t evs →
      Thread x code hw c (TCtl.init code c) rest →
      Thread x code hw c t ((i, .endCtx c) :: (evs ++ (k, .crash) :: rest))
  /-- An answer arrives. -/
  | answer {t : TCtl} {i : Nat} {m : Message} {evs : List (Nat × Ev)} :
      Thread x code hw c t evs → Thread x code hw c t ((i, .recv c m) :: evs)
  /-- A crash: the context starts again from its entry. -/
  | crash {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} :
      Thread x code hw c (TCtl.init code c) evs → Thread x code hw c t ((i, .crash) :: evs)
  /-- On hardware whose registers may fail, a register changes by itself between two instructions, as an
      event that names the address the context is at: its number and its handle. -/
  | glitch {t : TCtl} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {evs : List (Nat × Ev)} :
      hw.cpuFaults = true → t.owed = none →
      Thread x code hw c
        { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q } evs →
      Thread x code hw c t ((i, .glitch c t.pc r v h) :: evs)

/-- `evs` lists the events of context `c` and the crashes with their indices, in happens-before order. -/
def Execution.EventsOf (x : Execution) (c : Ctx) (evs : List (Nat × Ev)) : Prop :=
  (∀ i e, x.event i = some e → ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash) → (i, e) ∈ evs) ∧
  (∀ p ∈ evs, x.event p.1 = some p.2 ∧ ((p.2.ctx = c ∧ p.2.ofHw = false) ∨ p.2 = .crash)) ∧
  evs.Pairwise fun p q => Hb x p.1 q.1

/-- Event `i` is a sequentially consistent access. -/
def Execution.IsSc (x : Execution) (i : Nat) : Prop :=
  ∃ h e a d, x.event i = some (.access h e a d) ∧ e.order = .sc

/-- `v` is the latest sequentially consistent write of the word `l` before event `j` in the order `S` that
    no crash lies after. -/
def Execution.LatestScWrite (x : Execution) (S : Nat → Nat → Prop) (l j v : Nat) : Prop :=
  x.IsSc v ∧ x.WritesAt v l ∧ S v j ∧ ¬ x.CrashBetween v j ∧
    ∀ v', x.IsSc v' → x.WritesAt v' l → S v v' → S v' j → x.CrashBetween v' j

/-- Event `i` is a sequentially consistent access or a write of an outside party. -/
def Execution.IsScOrOutside (x : Execution) (outside : Ctx → Bool) (i : Nat) : Prop :=
  x.IsSc i ∨ ∃ h e a d, x.event i = some (.access h e a d) ∧ e.kind = .write ∧ outside e.ctx = true

/-- `v` is the last write to `l` before `j` in the order `S` among the events `P`, with no crash after it. -/
def Execution.LatestWriteIn (x : Execution) (P : Nat → Prop) (S : Nat → Nat → Prop) (l j v : Nat) : Prop :=
  P v ∧ x.WritesAt v l ∧ S v j ∧ ¬ x.CrashBetween v j ∧
    ∀ v', P v' → x.WritesAt v' l → S v v' → S v' j → x.CrashBetween v' j

/-- Multi-copy atomicity: the sequentially consistent accesses and the writes of outside parties lie in one
    order that extends happens-before, and a sequentially consistent read of such a write reads the last
    one before it in that order, and a sequentially consistent read that reads no write has none of them
    before it since the last crash, so no two contexts see two writes in different orders and no context
    reads a location backwards. -/
def Execution.MultiCopyAtomic (x : Execution) (outside : Ctx → Bool) : Prop :=
  ∃ S : Nat → Nat → Prop, (∀ i, ¬ S i i) ∧ (∀ i j k, S i j → S j k → S i k) ∧
    (∀ i j, x.IsScOrOutside outside i → x.IsScOrOutside outside j → i ≠ j → S i j ∨ S j i) ∧
    (∀ i j, x.IsScOrOutside outside i → x.IsScOrOutside outside j → Hb x i j → S i j) ∧
    (∀ j h e a d w v, x.event j = some (.access h e a d) → e.order = .sc → e.kind ≠ .write → e.rf = some w →
      x.IsScOrOutside outside w → x.LatestWriteIn (x.IsScOrOutside outside) S e.loc j v → w = v) ∧
    ∀ j h e a d v, x.event j = some (.access h e a d) → e.order = .sc → e.kind ≠ .write → e.rf = none →
      x.IsScOrOutside outside v → x.WritesAt v e.loc → S v j → x.CrashBetween v j

/-- The runtime of the language as part of an execution: allocations are fresh in range and generation,
    a read returns an update that may still hold and sees none that certainly holds after it, a lock has
    one holder, a crash is ordered with every event, the
    waits for one lock are ordered, a lock goes to its waiters in the order they came, and the sequentially
    consistent accesses lie in one order that extends happens-before, in which a sequentially consistent read
    sees the latest sequentially consistent write of its word or a write that does not happen before it
    (C11 §29.3). -/
structure Runtime (x : Execution) : Prop where
  disjoint : Disjoint x
  freshGen : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂, a ≠ b →
    x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁) → x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂) →
      False
  readsFrom : ReadsFromReal x
  coherent : ∀ j h e a d w, x.event j = some (.access h e a d) → e.rf = some w →
    x.Survives w e.loc j ∧ ∀ u, x.Updates u e.loc → Hb x w u → Hb x u j → ¬ x.SurelySurvives u e.loc j
  lockExclusive : LockExclusive x
  fresh : ∀ j h e a d, x.event j = some (.access h e a d) → e.kind ≠ .write → e.rf = none →
    ∀ u, x.Updates u e.loc → Hb x u j → ¬ x.SurelySurvives u e.loc j
  crashTotal : ∀ k i, x.event k = some .crash → i < x.size → i ≠ k → Hb x i k ∨ Hb x k i
  waitsOrdered : ∀ i j c c' l, x.event i = some (.lockWait c l) → x.event j = some (.lockWait c' l) → i ≠ j →
    Hb x i j ∨ Hb x j i
  lockFifo : ∀ w₁ w₂ a₂ c₁ c₂ l r₂, x.event w₁ = some (.lockWait c₁ l) → x.event w₂ = some (.lockWait c₂ l) →
    c₁ ≠ c₂ → Hb x w₁ w₂ → x.event a₂ = some (.lockAcquire c₂ l r₂) → Hb x w₂ a₂ → ¬ x.CrashBetween w₁ a₂ →
    ∃ a₁ r₁, x.event a₁ = some (.lockAcquire c₁ l r₁) ∧ Hb x w₁ a₁ ∧ Hb x a₁ a₂
  scOrder : ∃ S : Nat → Nat → Prop, (∀ i, ¬ S i i) ∧ (∀ i j k, S i j → S j k → S i k) ∧
    (∀ i j, x.IsSc i → x.IsSc j → i ≠ j → S i j ∨ S j i) ∧ (∀ i j, x.IsSc i → x.IsSc j → Hb x i j → S i j) ∧
    ∀ j h e a d w v, x.event j = some (.access h e a d) → e.order = .sc → e.kind ≠ .write → e.rf = some w →
      x.LatestScWrite S e.loc j v → w = v ∨ ¬ Hb x w v
  /-- A context is joined only once it has ended in the same start: every join has an end or a forced exit of
      the joined context before it with no crash between (so it synchronises with the join, `Sw`). -/
  joinEnded : ∀ j c c', x.event j = some (.join c c') → ∃ e, (x.event e = some (.endCtx c') ∨
    ∃ c₀ hs, x.event e = some (.preempt c₀ c' hs)) ∧ e < j ∧ ∀ k, e < k → k < j → x.event k ≠ some .crash
  /-- A context acquires a lock only after waiting for it since its last acquisition and the last crash. -/
  waitBeforeAcquire : ∀ a c l r, x.event a = some (.lockAcquire c l r) →
    ∃ w, x.event w = some (.lockWait c l) ∧ Hb x w a ∧ ¬ x.CrashBetween w a ∧
      ∀ k r', x.event k = some (.lockAcquire c l r') → Hb x w k → ¬ Hb x k a
  /-- A context waits for a lock once per acquisition: between two of its waits lies an acquisition or a
      crash. -/
  waitOnce : ∀ w₁ w₂ c l, x.event w₁ = some (.lockWait c l) → x.event w₂ = some (.lockWait c l) → Hb x w₁ w₂ →
    x.CrashBetween w₁ w₂ ∨ ∃ a r, x.event a = some (.lockAcquire c l r) ∧ Hb x w₁ a ∧ Hb x a w₂

/-- `x` is an execution of the code `code` in B on the hardware `hw`, with outside parties `outside` and
    starting domains `dom0`: every context of the program follows the code from its entry, again after every
    crash (a context other than 0 acts only after a spawn of it since the last crash, and a context forced out
    does nothing until the next crash but receive answers: no instruction, no tick and no transient run; it is
    forced out between two of its instructions, so its last event before the exit, answers aside, ends an
    instruction with its touch, is a transient run, a change of a register by the hardware or a crash), outside
    parties write,
    a confined one only through writable handles it holds, on the pages the cell touches and inside the cell
    to a slot of its layout, an
    unconfined one any word, outside parties create cells outside the durable region and grant or share, never
    to a context of a declared device (`device`), only
    handles they hold of cells in use (as A's `Usable`), the memory has faults, the machine crashes and the
    outside touches a timing cell only when the hardware lets it, the runtime holds, and its handoff edges
    are exactly the canonical ones its events justify (`canonicalHandoff`). -/
def ExecutionOf (code : Code) (hw : Hw) (outside device : Ctx → Bool) (dom0 : Ctx → Nat) (x : Execution) : Prop :=
  x.WellFormed ∧ x.domain0 = dom0 ∧ Runtime x ∧ (∀ i l v, x.event i = some (.fault l v) → hw.faults = true) ∧
  (∀ i, x.event i = some .crash → hw.crashes = true) ∧ (hw.mca = true → x.MultiCopyAtomic outside) ∧
  (∀ i cell w, x.event i = some (.noise cell w) → hw.outsideTouches cell = true) ∧
  (∀ i l, x.event i = some (.writeBack l) → hw.crashes = true) ∧
  (∀ c, ∃ evs, x.EventsOf c evs ∧
    (outside c = false → Thread x code hw c (TCtl.init code c) evs ∧
      (c ≠ 0 → ∀ p ∈ evs, p.2 ≠ .crash → ∃ s c₀ d, x.event s = some (.spawn c₀ c d) ∧ Hb x s p.1 ∧
        ¬ x.CrashBetween s p.1) ∧
      (∀ j c₀ hs, x.event j = some (.preempt c₀ c hs) → ∀ p ∈ evs, j < p.1 →
        (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧ x.event k = some .crash) ∧
      ∀ j c₀ hs, x.event j = some (.preempt c₀ c hs) → ∀ p ∈ evs, p.1 < j →
        (∀ q ∈ evs, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
        (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch c cell w) ∨
        (∃ pc n cell w sc, p.2 = .spec c pc n cell w sc) ∨ ∃ pc r v h, p.2 = .glitch c pc r v h) ∧
    (outside c = true → ∀ p ∈ evs, (∃ m, p.2 = .recv c m) ∨ (∃ h e, p.2 = .access h e none 0 ∧
      e.kind = .write ∧ e.order = .rlx ∧ e.label = 0 ∧ (hw.confined c = true → x.Holds c h p.1 ∧ h.write = true ∧
        (∀ r c' h', r < p.1 → x.event r = some (.revoke c' h') → ¬ (h'.base = h.base ∧ h'.gen = h.gen)) ∧
        ∃ n c' size o lb k pu du ly, x.event n = some (.alloc c' h.base size h.gen o lb k pu du ly) ∧
          OnPages hw h.base size e.loc ∧
          (h.base ≤ e.loc → e.loc < h.base + size → ly (e.loc - h.base) = some (e.ty, e.width)))) ∨
        p.2 = .crash ∨
      (∃ base size gen owner label purpose, p.2 = .alloc c base size gen owner label .data purpose 0 (rawLayout size) ∧
        (∀ b n, x.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
        base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64) ∨
      (∃ d h, p.2 = .grant c d h none ∧ outside d = false ∧ device d = false ∧ x.Holds c h p.1 ∧
        x.LiveAt p.1 h.base h.gen) ∨
      (∃ d h, p.2 = .share c d h ∧ outside d = false ∧ device d = false ∧ x.Holds c h p.1 ∧
        x.LiveAt p.1 h.base h.gen))) ∧
  x.handoff = canonicalHandoff x.event

end Gabbro.Core.Axiomatic
