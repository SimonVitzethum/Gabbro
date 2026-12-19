module

public import Core.Trusted.Axiomatic.ThreadBase
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Code

/- Machine B executes code too, without machine A. An execution of a program is an event graph whose every context
follows the code from its entry: the events of a
   context, in program order, are the events its instructions produce, each instruction followed by its tick, which
   carries its duration as the state of its domain's
   timing cell gives it, and its touch, which changes that state, with every choice the code leaves open read off the
   graph — a load returns the value of the write
   it reads from (zero when it names none), a picked handle is the one at the picked position of the handles the context
   holds there, in the order machine A keeps
   them, a taken answer, and the answer an effect takes as its authority, is the newest answer of its question the
   context received since the last crash. Answers may
   arrive at any point. A crash may come at any point where the hardware or the host may stop the machine: it is ordered
   with every event, every context that has not
   ended starts again from its entry in its starting domain, every word falls back to its durable contents, every lock
   is free, and every earlier question and answer
   is forgotten. Outside parties write any word of any cell they hold and touch any timing cell they share. The hardware
   may run instructions transiently between two
   of a context; that changes only the timing cell of its domain. A clock shows the wall clock of the ticks before it,
   and in a time-partitioned domain the time of
the ticks charged to that domain, each tick to the domain its context is in there. The runtime of
the language is part of what an execution is: allocations take fresh ranges and the next generation
at their base, as A gives it, a read returns an update of its word that every crash since may have
kept (zero when there is none) and none that a later update,
   which certainly holds at the read, replaced along happens-before (writes to a word have no order beyond
   happens-before and the one order of sequentially
   consistent accesses; the rest is in `Runtime`), and a lock is held by one context at a time. Answers may arrive
   unasked, as in A; only an answer an effect cites
   is bound: `AuthIdx` gives it the newest answer to its question the context received since the last crash, and
   `AskProvenance` with `Current` check the cited
   answer. Nothing else is assumed: every guarantee is then a claim about the program. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

inductive Emits (x : Execution) (hw : Hw) (dur : Instr → Nat) (c : Ctx) (i : Nat) (t : TCtl) :
    Instr → Ev → TCtl → Prop where
  | alloc (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
      (base gen owner : Nat) :
      x.DomainAt c i owner → 0 < t.reg size →
      (0 < t.reg size → t.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      base + t.reg size ≤ 2 ^ 64 →
      (∀ b n, x.durRegion = some (b, n) → base + t.reg size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ t.reg size = n)) →
      gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) →
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.alloc c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout
          (joinLabel (t.lab size) t.ctlLab))
        { t with cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r, capLab := fun r => if r = k then
          joinLabel (joinLabel (t.lab size) t.ctlLab) (x.shapeAt i) else t.capLab r, pc := t.pc + 1 }
  | free (k : Reg) (lb : Nat) : x.CellLabel i (t.cap k) lb → Emits x hw dur c i t (.free k)
      (.free c (t.cap k) (dur (.free k)) (joinLabel (joinLabel lb (t.capLab k)) t.ctlLab)) t.next
  | load (r k off : Reg) (order : Order) (ty width : Nat) (rf : Option Nat) (v lb : Nat) :
      ReadValue x rf v → (∀ w, rf = some w → w < i) → x.CellLabel i (t.cap k) lb →
      Emits x hw dur c i t (.load r k off order ty width)
        (.access (t.cap k) ⟨c, .read, t.addr k off, order, v, rf, width, ty, 0⟩ none
          (dur (.load r k off order ty width)))
        (t.put r v (joinLabel (joinLabel (x.wordLabel i (t.addr k off) lb) (t.lab off)) (joinLabel (t.capLab k) t.ctlLab))).next
  | store (k off v : Reg) (order : Order) (ty width : Nat) (auth : Option Reg) (ai : Option Nat) :
      AuthIdx x c i t auth ai →
      Emits x hw dur c i t (.store k off v order ty width auth)
        (.access (t.cap k) ⟨c, .write, t.addr k off, order, t.reg v, none, width, ty, joinLabel (joinLabel (t.lab v)
          (t.lab off)) (joinLabel (t.capLab k) t.ctlLab)⟩
          ai (dur (.store k off v order ty width auth)))
        t.next
  | swap (r k off v : Reg) (order : Order) (ty width : Nat) (rf : Option Nat) (old lb : Nat) :
      ReadValue x rf old → (∀ w, rf = some w → w < i) → x.CellLabel i (t.cap k) lb →
      Emits x hw dur c i t (.swap r k off v order ty width)
        (.access (t.cap k) ⟨c, .rmw, t.addr k off, order, t.reg v, rf, width, ty, joinLabel (joinLabel (t.lab v) (t.lab
          off)) (joinLabel (t.capLab k) t.ctlLab)⟩ none
          (dur (.swap r k off v order ty width)))
        (t.put r old (joinLabel (joinLabel (x.wordLabel i (t.addr k off) lb) (t.lab off)) (joinLabel (t.capLab k) t.ctlLab))).next
  | fence (order : Order) : Emits x hw dur c i t (.fence order) (.fence c order) t.next
  | send (q p : Reg) (label channel : Nat) (released : Bool) (auth : Option Reg) (ai : Option Nat) :
      AuthIdx x c i t auth ai →
      Emits x hw dur c i t (.send q p label channel released auth)
        (.send c ⟨t.reg q, joinLabel (joinLabel (joinLabel label (t.lab q)) (if released && t.rel p then 0 else t.lab
          p)) t.ctlLab, t.reg p⟩
          channel (released && t.rel p) ai)
          t.next
  | ask (q : Reg) : Emits x hw dur c i t (.ask q) (.ask c (t.reg q)) t.next
  | grant (k dst : Reg) (auth : Option Reg) (ai : Option Nat) :
      AuthIdx x c i t auth ai →
      Emits x hw dur c i t (.grant k dst auth) (.grant c (t.reg dst) (t.cap k) ai (joinLabel (joinLabel
        (x.createdLabelAt (t.cap k) i) (t.capLab k)) t.ctlLab)) t.next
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
          (∀ k c' d rd, k < i → x.event k = some (.tick c' d rd) → x.DomainAt c' k (f k)) ∧ v = x.elapsedWith f dm i)) →
      Emits x hw dur c i t (.clock r) (.clockRead c v) (t.put r v (joinLabel (1 <<< 64) t.ctlLab)).next
  | crypto (key : Reg) (nonce : Option Reg) (purpose : Nat) (algo : Option Reg) (nv : Option (Loc × Nat))
      (ai : Option Nat) (nf : Option Nat) : AuthIdx x c i t algo ai →
      (match nonce, nv with
        | none, none => nf = none
        | some r, some (l, v) => l = (t.cap r).base ∧ ReadsAt x i l nf v
        | _, _ => False) →
      Emits x hw dur c i t (.crypto key nonce purpose algo)
        (.crypto c (t.cap key) nv purpose ai (dur (.crypto key nonce purpose algo)) nf) t.next
  | wrap (key dest : Reg) : Emits x hw dur c i t (.wrap key dest) (.wrap c (t.cap key) (t.cap dest).base) t.next
  | lock (l rank : Nat) : Emits x hw dur c i t (.lock l rank) (.lockAcquire c l rank) t.next
  | lockWait (l rank : Nat) : Emits x hw dur c i t (.lock l rank) (.lockWait c l) t
  | unlock (l : Nat) : Emits x hw dur c i t (.unlock l) (.lockRelease c l) t.next
  | ctEq (r a b : Reg) (va vb la lb : Nat) (fa fb : Option Nat) :
      x.CellLabel i (t.cap a) la → x.CellLabel i (t.cap b) lb →
      ReadsAt x i (t.cap a).base fa va → ReadsAt x i (t.cap b).base fb vb →
      Emits x hw dur c i t (.ctEq r a b) (.ctEq c (t.cap a) (t.cap b) (dur (.ctEq r a b)) fa fb)
        (t.putRel r (if va = vb then 1 else 0) (joinLabel (joinLabel (joinLabel (x.wordLabel i (t.cap a).base la)
          (x.wordLabel i (t.cap b).base lb)) (joinLabel (t.capLab a) (t.capLab
          b))) t.ctlLab)).next
  | mark (p : Nat) : Emits x hw dur c i t (.mark p) (.mark c p) t.next
  | require (p : Nat) : Emits x hw dur c i t (.require p) (.require c p) t.next
  | assert (r : Reg) : Emits x hw dur c i t (.assert r) (.clause c (decide (t.reg r ≠ 0))) t.next
  | share (k dst : Reg) : Emits x hw dur c i t (.share k dst) (.share c (t.reg dst) (t.cap k) (joinLabel
      (joinLabel (x.createdLabelAt (t.cap k) i) (t.capLab k)) t.ctlLab)) t.next
  | mac (r key data : Reg) (purpose : Nat) :
      Emits x hw dur c i t (.mac r key data purpose)
        (.crypto c (t.cap key) none purpose none (dur (.mac r key data purpose)) none)
        (t.putRel r (hw.mac (hw.keyOf (t.cap key).base (t.cap key).gen) (t.reg data)) (joinLabel (joinLabel (t.lab data)
          (t.capLab key)) t.ctlLab)).next
  /-- The handles that pass are those the context forced out holds there; a context that still holds a lock or a ticket
  in the folded record is not forced out. The fold clears a lock only on a release by the context the fold names as its
  holder, so a release by another context leaves the victim's entry standing, as `HoldsLock` and `NoLeak` read holding
  on the legs that judge the same point; on runs that keep lock discipline and lock exclusivity the folded record and
  those readings name the same holder. -/
  | preempt (r : Reg) : t.reg r ≠ c → (t.reg r = 0 ∨ ∃ s c₀ d, x.event s = some (.spawn c₀ (t.reg r) d) ∧ s < i ∧ ∀ k, s
    < k → k < i → x.event k ≠ some .crash) →
      (∀ e, e < i → (x.event e = some (.endCtx (t.reg r)) ∨ ∃ c₀ hs, x.event e = some (.preempt c₀ (t.reg r) hs)) → ∃ k,
        e ≤ k ∧ k < i ∧ x.event k = some .crash) →
      (∀ l rk, (x.locksAt i) l ≠ some (t.reg r, rk)) ∧ (∀ l, (x.ticketsAt i).1 (t.reg r) l = none) →
      Emits x hw dur c i t (.preempt r) (.preempt c (t.reg r) (x.heldList (t.reg r) i))
        (t.put r (distinct (x.heldList (t.reg r) i)).length (joinLabel (1 <<< 64) t.ctlLab)).next
    /-- A failed allocation at `i`: the provider may refuse any allocation, and one no base admits or of size zero
      always fails. Nothing is created; the handle register receives the empty handle. -/
  | allocFail (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) :
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout exec)
        { t with
          cap := fun r => if r = k then noHandle else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }
  /-- An allocation a base admits, reporting success in register `st`. The status carries the label of the size, of
    the open control and of the memory shape before it (`x.shapeAt i`); the allocation's own contribution to the
    memory shape is the label of its size joined with the open control. -/
  | allocS (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
      (base gen owner : Nat) :
      x.DomainAt c i owner → 0 < t.reg size →
      (0 < t.reg size → t.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      base + t.reg size ≤ 2 ^ 64 →
      (∀ b n, x.durRegion = some (b, n) → base + t.reg size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ t.reg size = n)) →
      gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) →
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.alloc c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout
          (joinLabel (t.lab size) t.ctlLab))
        (({ t with
          cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }).put st 1 (joinLabel (joinLabel (t.lab size) t.ctlLab) (x.shapeAt i)))
  /-- A failed allocation, reporting failure in register `st`: the provider may refuse any allocation, and one no base
      admits or of size zero always fails. The status carries the label of the size, of the open control and of the
      memory shape before it (`x.shapeAt i`). -/
  | allocSFail (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) :
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout exec)
        (({ t with
          cap := fun r => if r = k then noHandle else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }).put st 0 (joinLabel (joinLabel (t.lab size) t.ctlLab) (x.shapeAt i)))
  /-- An allocation of `pages` whole pages at a page-aligned base, reporting success in register `st`: a data cell of
  `pages` times the page size words with a raw layout, not executable. The status carries the label of the page
  count, of the open control and of the memory shape before it (`x.shapeAt i`); the allocation's own contribution
  to the memory shape is the label of its page count joined with the open control. -/
  | allocP (k st pages : Reg) (label purpose : Nat) (base gen owner : Nat) :
      x.DomainAt c i owner → 0 < t.reg pages → base % hw.pageWords = 0 →
      base + t.reg pages * hw.pageWords ≤ 2 ^ 64 →
      (∀ b n, x.durRegion = some (b, n) → base + t.reg pages * hw.pageWords ≤ b ∨ b + n ≤ base ∨
        (base = b ∧ t.reg pages * hw.pageWords = n)) →
      gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) →
      Emits x hw dur c i t (.allocP k st pages label purpose)
        (.alloc c base (t.reg pages * hw.pageWords) gen owner label ((cellKindOf 0).withExec false) purpose
          (dur (.allocP k st pages label purpose)) (rawLayout (t.reg pages * hw.pageWords))
          (joinLabel (t.lab pages) t.ctlLab))
        (({ t with
          cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }).put st 1 (joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i)))
  /-- A failed page allocation, reporting failure in register `st`: the provider may refuse any allocation, and one no
      page-aligned base admits or of zero pages always fails. The status carries the label of the page count, of the
      open control and of the memory shape before it (`x.shapeAt i`). -/
  | allocPFail (k st pages : Reg) (label purpose : Nat) :
      Emits x hw dur c i t (.allocP k st pages label purpose)
        (.allocFail c (t.reg pages * hw.pageWords) label ((cellKindOf 0).withExec false) purpose
          (dur (.allocP k st pages label purpose)) (rawLayout (t.reg pages * hw.pageWords)) false)
        (({ t with
          cap := fun r => if r = k then noHandle else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }).put st 0 (joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i)))

  /-- An allocation with free contents, on hardware without row 31 (`zeroesFresh`), of a cell that is not
      the durable region recreated with kept contents. -/
  | allocFresh (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
      (base gen owner : Nat) (content : Loc → Nat) :
      hw.zeroesFresh = false →
      x.DomainAt c i owner → 0 < t.reg size →
      (0 < t.reg size → t.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      base + t.reg size ≤ 2 ^ 64 →
      (∀ b n, x.durRegion = some (b, n) → base + t.reg size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ t.reg size = n)) →
      (∀ b n, x.durRegion = some (b, n) → base = b → t.reg size = n →
        ∀ a' o' l' k' p', a' ≠ i → x.Created a' base (t.reg size) (gen - 1) o' l' k' p' →
          ¬ (Flows l' label ∧ o' = owner ∧ k' = (cellKindOf kind).withExec exec)) →
      gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) →
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.allocFresh c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout
          (joinLabel (t.lab size) t.ctlLab) content)
        { t with cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r, capLab := fun r => if r = k then
          joinLabel (joinLabel (t.lab size) t.ctlLab) (x.shapeAt i) else t.capLab r, pc := t.pc + 1 }
  | allocSFresh (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
      (base gen owner : Nat) (content : Loc → Nat) :
      hw.zeroesFresh = false →
      x.DomainAt c i owner → 0 < t.reg size →
      (0 < t.reg size → t.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      base + t.reg size ≤ 2 ^ 64 →
      (∀ b n, x.durRegion = some (b, n) → base + t.reg size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ t.reg size = n)) →
      (∀ b n, x.durRegion = some (b, n) → base = b → t.reg size = n →
        ∀ a' o' l' k' p', a' ≠ i → x.Created a' base (t.reg size) (gen - 1) o' l' k' p' →
          ¬ (Flows l' label ∧ o' = owner ∧ k' = (cellKindOf kind).withExec exec)) →
      gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) →
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.allocFresh c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout
          (joinLabel (t.lab size) t.ctlLab) content)
        (({ t with
          cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }).put st 1 (joinLabel (joinLabel (t.lab size) t.ctlLab) (x.shapeAt i)))
  | allocPFresh (k st pages : Reg) (label purpose : Nat) (base gen owner : Nat) (content : Loc → Nat) :
      hw.zeroesFresh = false →
      x.DomainAt c i owner → 0 < t.reg pages → base % hw.pageWords = 0 →
      base + t.reg pages * hw.pageWords ≤ 2 ^ 64 →
      (∀ b n, x.durRegion = some (b, n) → base + t.reg pages * hw.pageWords ≤ b ∨ b + n ≤ base ∨
        (base = b ∧ t.reg pages * hw.pageWords = n)) →
      (∀ b n, x.durRegion = some (b, n) → base = b → t.reg pages * hw.pageWords = n →
        ∀ a' o' l' k' p', a' ≠ i → x.Created a' base (t.reg pages * hw.pageWords) (gen - 1) o' l' k' p' →
          ¬ (Flows l' label ∧ o' = owner ∧ k' = (cellKindOf 0).withExec false)) →
      gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) →
      Emits x hw dur c i t (.allocP k st pages label purpose)
        (.allocFresh c base (t.reg pages * hw.pageWords) gen owner label ((cellKindOf 0).withExec false) purpose
          (dur (.allocP k st pages label purpose)) (rawLayout (t.reg pages * hw.pageWords))
          (joinLabel (t.lab pages) t.ctlLab) content)
        (({ t with
          cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }).put st 1 (joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i)))

inductive TransientB (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (i : Nat) :
    List (Ctx × Nat) → List (Nat × Nat) → Nat → TCtl → Nat → Nat → Nat → List TChoice → Prop where
  | done {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {t : TCtl} {w : Nat} :
      TransientB x code hw c i done fw 0 t w w 0 []
  | silent {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t t' : TCtl} {ins : Instr} {w w' ds : Nat} {sc :
    List TChoice}
      (lab : Reg → Nat) :
      code.instr t.pc = some ins → ins.transient hw.specBarrier hw.specFollowsCode = true → ins.passable = false →
      Silent x hw.hash c i t ins t' →
      TransientB x code hw c i (done ++ [(c, hw.dur ins w (t.view ins))]) fw n { t' with lab := lab } (hw.touch w ins
        (t.touchOf t' ins)) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur ins w (t.view ins) + ds) (.step :: sc)
  | emit {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t t' : TCtl} {ins : Instr} {e : Ev} {w w' ds :
    Nat} {sc : List TChoice}
      (lab : Reg → Nat) :
      code.instr t.pc = some ins → ins.transient hw.specBarrier hw.specFollowsCode = true → ins.passable = false →
      (∀ cr, ins ≠ .clock cr) →
      Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) c i t ins e t' →
      (∀ w, e.ReadsFrom w → w < i) → e.RfVisible x.durRegion (x.upTo i) →
      TransientB x code hw c i (done ++ [(c, hw.dur ins w (t.view ins))]) (e.stores ++ fw) n { t' with lab := lab }
        (hw.touch w ins (t.touchOf t' ins)) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur ins w (t.view ins) + ds) (.step :: sc)
    /-- A clock read in the run shows the clock after the instructions before it: the wall time
      of the timeline before the transient event with the ticks run so far, and, for a
      time-partitioned domain, that domain's elapsed time with the durations run so far added. -/
  | clock {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {cr : Reg} {v : Nat}
    {sc : List TChoice}
      (lab : Reg → Nat) :
      code.instr t.pc = some (.clock cr) → (Instr.clock cr).transient hw.specBarrier hw.specFollowsCode = true →
      (Instr.clock cr).passable = false →
      (∃ dm, x.DomainAt c i dm ∧ (hw.isolated dm = false → v = hw.wall (x.timelineBefore i ++ done)) ∧
        (hw.isolated dm = true → ∃ f : Nat → Nat,
          (∀ k c' d rd, k < i → x.event k = some (.tick c' d rd) → x.DomainAt c' k (f k)) ∧
          v = x.elapsedWith f dm i + (done.map Prod.snd).sum)) →
      TransientB x code hw c i (done ++ [(c, hw.dur (.clock cr) w (t.view (.clock cr)))]) fw n
        { (t.put cr v 0).next with lab := lab }
        (hw.touch w (.clock cr) (t.touchOf (t.put cr v 0).next (.clock cr))) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.clock cr) w (t.view (.clock cr)) + ds) (.step :: sc)
    /-- A load that runs past newer stores sees the value a word held before an update of it by any context (a write, or
    a zeroing by an allocation or an erasure), the
      entry `idx` of the bypass (`Execution.bypassAt`): store bypass, forwarding to another address and buffer sampling,
      as in A; for the context's own bypass where
      fences are speculation barriers, only while no fence of it came since. -/
  | stale {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {r k off : Reg} {order
    : Order} {ty width v lb j : Nat}
      {f : Bool} {c' : Ctx} {l' : Nat} {sc : List TChoice} (idx : Nat) :
      code.instr t.pc = some (.load r k off order ty width) →
      ((c' = c ∧ l' = t.addr k off ∧ hw.storeBypass = true ∧ (f = true → hw.specBarrier = false)) ∨ hw.bufferSampling =
        true) →
      (x.bypassAt i)[idx]? = some (c', l', j, f) → ReadValue x (visibleUpdate x.durRegion (x.upTo j) l') v →
      TransientB x code hw c i (done ++ [(c, hw.dur (.load r k off order ty width) w (t.view (.load r k off order ty
        width)))]) fw n (t.put r v lb).next
        (hw.touch w (.load r k off order ty width) (t.touchOf (t.put r v lb).next (.load r k off order ty width))) w' ds
          sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.load r k off order ty width) w (t.view (.load r k off
        order ty width)) + ds) (.stale idx :: sc)
  | halt {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {sc : List TChoice} :
      code.instr t.pc = some .stop →
      TransientB x code hw c i (done ++ [(c, hw.dur .stop w (t.view .stop))]) fw n t (hw.touch w .stop (t.touchOf t
        .stop)) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur .stop w (t.view .stop) + ds) (.step :: sc)
  /-- The predictor sends the run to any address at any point, with the registers the run has, as in A. -/
  | redirect {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {sc : List TChoice}
    (pc' : Nat) :
      (hw.specFollowsCode = true → (∃ r tg, code.instr t.pc = some (.branch r tg) ∧ (pc' = tg ∨ pc' = t.pc + 1)) ∨
        ∃ tg, code.instr t.pc = some (.jump tg) ∧ pc' = t.pc + 1) →
      TransientB x code hw c i done fw n { t with pc := pc' } w w' ds sc →
      TransientB x code hw c i done fw n t w w' ds (.redirect pc' :: sc)
    /-- A load is fed a value a store of the run wrote, its entry `idx`: to its own word, or to another word where the
    hardware forwards by prediction, as in A. -/
  | forward {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {r k off : Reg}
    {order : Order}
      {ty width v lb a' : Nat} {sc : List TChoice} (idx : Nat) :
      code.instr t.pc = some (.load r k off order ty width) → fw[idx]? = some (a', v) →
      (a' = t.addr k off ∨ hw.storeBypass = true) →
      TransientB x code hw c i (done ++ [(c, hw.dur (.load r k off order ty width) w (t.view (.load r k off order ty
        width)))]) fw n (t.put r v lb).next
        (hw.touch w (.load r k off order ty width) (t.touchOf (t.put r v lb).next (.load r k off order ty width))) w' ds
          sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.load r k off order ty width) w (t.view (.load r k off
        order ty width)) + ds) (.forward idx :: sc)
  /-- A lock or a join is passed as if it had succeeded, as in A. -/
  | pass {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {ins : Instr} {sc : List
    TChoice} :
      code.instr t.pc = some ins → ins.passable = true →
      TransientB x code hw c i (done ++ [(c, hw.dur ins w (t.view ins))]) fw n t.next (hw.touch w ins (t.touchOf t.next
        ins)) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur ins w (t.view ins) + ds) (.pass :: sc)
  /-- An allocation runs transiently and hands the handle register a cell at any base the script names, as in A. -/
  | alloc {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {k size : Reg} {label
    kind purpose : Nat}
      {layout : Nat → Option (Nat × Nat)} {exec : Bool} {sc : List TChoice} (base : Nat) :
      code.instr t.pc = some (.alloc k size label kind purpose layout exec) →
      TransientB x code hw c i (done ++ [(c, hw.dur (.alloc k size label kind purpose layout exec) w (t.view (.alloc k
        size label kind purpose layout exec)))]) fw n { t with
        cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r,
        pc := t.pc + 1 }
        (hw.touch w (.alloc k size label kind purpose layout exec)
          (t.touchOf { t with cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r, pc := t.pc + 1 }
            (.alloc k size label kind purpose layout exec))) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.alloc k size label kind purpose layout exec) w (t.view
        (.alloc k size label kind purpose layout exec)) + ds) (.alloc base :: sc)
  /-- A reporting allocation runs transiently as an allocation, reporting success in its status register. -/
  | allocS {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {k st size : Reg}
    {label kind purpose : Nat}
      {layout : Nat → Option (Nat × Nat)} {exec : Bool} {sc : List TChoice} (base : Nat) :
      code.instr t.pc = some (.allocS k st size label kind purpose layout exec) →
      TransientB x code hw c i (done ++ [(c, hw.dur (.allocS k st size label kind purpose layout exec) w (t.view
        (.allocS k st size label kind purpose layout exec)))]) fw n (({ t with
        cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r,
        pc := t.pc + 1 }).put st 1 0)
        (hw.touch w (.allocS k st size label kind purpose layout exec)
          (t.touchOf (({ t with cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r, pc := t.pc + 1 }).put st 1
            0)
            (.allocS k st size label kind purpose layout exec))) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.allocS k st size label kind purpose layout exec) w
        (t.view (.allocS k st size label kind purpose layout exec)) + ds) (.alloc base :: sc)
  /-- A choice the run cannot take where it stands ends the run there, as in A. -/
  | squash {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {t : TCtl} {w : Nat} {ch : TChoice} {sc : List TChoice} :
      ¬ ch.FitsB x code hw c i fw t → TransientB x code hw c i done fw 0 t w w 0 (ch :: sc)
  /-- A load takes the word memory holds now at any address, as in A. -/
  | current {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {r k off : Reg}
    {order : Order}
      {ty width v lb : Nat} {sc : List TChoice} (a : Nat) :
      code.instr t.pc = some (.load r k off order ty width) → (hw.bufferSampling = true ∨ hw.specFollowsCode = false) →
      ReadValue x (visibleUpdate x.durRegion (x.upTo i) a) v →
      TransientB x code hw c i (done ++ [(c, hw.dur (.load r k off order ty width) w (t.view (.load r k off order ty
        width)))]) fw n (t.put r v lb).next
        (hw.touch w (.load r k off order ty width) (t.touchOf (t.put r v lb).next (.load r k off order ty width))) w' ds
          sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.load r k off order ty width) w (t.view (.load r k off
        order ty width)) + ds) (.current a :: sc)
  /-- A page allocation runs transiently as a reporting allocation. -/
  | allocP {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {k st pages : Reg}
    {label purpose : Nat} {sc : List TChoice} (base : Nat) :
      code.instr t.pc = some (.allocP k st pages label purpose) →
      TransientB x code hw c i (done ++ [(c, hw.dur (.allocP k st pages label purpose) w (t.view
        (.allocP k st pages label purpose)))]) fw n (({ t with
        cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r,
        pc := t.pc + 1 }).put st 1 0)
        (hw.touch w (.allocP k st pages label purpose)
          (t.touchOf (({ t with cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r, pc := t.pc + 1 }).put st 1
            0) (.allocP k st pages label purpose))) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.allocP k st pages label purpose) w
        (t.view (.allocP k st pages label purpose)) + ds) (.alloc base :: sc)

inductive Thread (x : Execution) (code : Code) (hw : Hw) (c : Ctx) : TCtl → List (Nat × Ev) → Prop where
  /-- A context may stop producing events at any point. -/
  | done (t : TCtl) : Thread x code hw c t []
    /-- An instruction without an event; it owes its tick and its touch of the timing cell `hw.timingCell dm` of its
    domain, which it finds in state `w`. -/
  | silent {t t' : TCtl} {ins : Instr} {evs : List (Nat × Ev)} (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins → Silent x hw.hash c (nextIndex x evs) (t.atJoin code.joinAt) ins t' →
      x.DomainAt c (nextIndex x evs) dm →
      Thread x code hw c
        { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ } evs →
      Thread x code hw c t evs
  /-- An instruction with an event; it owes its tick and its touch. -/
  | emit {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev} {evs : List (Nat × Ev)} (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins →
      Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) c i (t.atJoin code.joinAt) ins e t' → x.DomainAt c i dm →
      Thread x code hw c
        { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ } evs →
      Thread x code hw c t ((i, e) :: evs)
  /-- The tick of the last instruction charges its duration from the state its timing cell has there. -/
  | tick {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)} :
      t.owed = some p → p.ticked = false → x.uarchAt i p.cell = p.w →
      Thread x code hw c { t with owed := some { p with ticked := true } } evs →
      Thread x code hw c t ((i, .tick c (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs)
  /-- The touch of the last instruction changes the state of its timing cell. -/
  | touch {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)} :
      t.owed = some p → p.ticked = true → Thread x code hw c { t with owed := none } evs →
      Thread x code hw c t ((i, .touch c p.cell (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs)
    /-- A transient run between two instructions, from where the context stands (the script sends it elsewhere), of the
    timing cell of its domain. -/
  | spec {t : TCtl} {i pc n w ds : Nat} {sc : List TChoice} {evs : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → x.DomainAt c i dm → pc = t.pc → n ≤ hw.specWindow →
      (TransientB x code hw c i [] [] n { t with pc := pc } (x.uarchAt i (hw.timingCell dm)) w ds sc ∨
      (hw.stableHw = false ∧ TransientB x code
        { hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true }
        c i [] [] n { t with pc := pc } (x.uarchAt i (hw.timingCell dm)) w ds sc)) →
      Thread x code hw c t evs → Thread x code hw c t ((i, .spec c pc n (hw.timingCell dm) w sc ds) :: evs)
    /-- The context ends; nothing of it follows but the tick and the touch of its stop and answers that still arrive,
    and no crash. -/
  | stop {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → StopTail x hw c dm t evs →
      Thread x code hw c t ((i, .endCtx c) :: evs)
    /-- The context ends, and after the tick and touch of its stop and answers a crash comes: the context starts again
    from its entry. -/
  | stopCrash {t : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → StopTail x hw c dm t evs →
      Thread x code hw c (TCtl.init code c) rest →
      Thread x code hw c t ((i, .endCtx c) :: (evs ++ (k, .crash) :: rest))
  | stopResetDev {t : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → StopTail x hw c dm t evs →
      Thread x code hw c (TCtl.init code c) rest →
      Thread x code hw c t ((i, .endCtx c) :: (evs ++ (k, .resetDev c) :: rest))
  /-- An answer arrives. -/
  | answer {t : TCtl} {i : Nat} {m : Message} {evs : List (Nat × Ev)} :
      Thread x code hw c t evs → Thread x code hw c t ((i, .recv c m) :: evs)
    /-- A crash: the context starts again from its entry. -/
  | crash {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} :
      Thread x code hw c (TCtl.init code c) evs → Thread x code hw c t ((i, .crash) :: evs)
    /-- A partial reset of this context (a device): it starts again from its entry, the rest runs on. -/
  | resetDev {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} :
      Thread x code hw c (TCtl.init code c) evs → Thread x code hw c t ((i, .resetDev c) :: evs)
    /-- On hardware whose registers may fail, a register changes by itself between two instructions, as an event that
    names the address the context is at: its number
      and its handle. -/
  | glitch {t : TCtl} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {evs : List (Nat × Ev)} :
      (hw.cpuFaults = true ∨ hw.stableHw = false) → t.owed = none →
      Thread x code hw c
        { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q } evs →
      Thread x code hw c t ((i, .glitch c t.pc r v h) :: evs)

/-- `x` is an execution of the code `code` in B on the hardware `hw`, with outside parties `outside` and starting
domains `dom0`: every context of the program
    follows the code from its entry, again after every crash (a context other than 0 acts only after a spawn of it since
    the last crash, and a context forced out
    does nothing until the next crash but receive answers: no instruction, no tick and no transient run; it is forced
    out between two of its instructions, so its
     last event before the exit, answers aside, ends an instruction with its touch, is a transient run, a change of a
     register by the hardware or a crash), outside
     parties write, a confined one only through writable handles it holds, on the pages the cell touches. The value
     written and the address reached are free; the event's `ty` and `width` are no capability of the party but the
     recording of the access: where it lands inside a live (unrevoked) cell, the recorded pair is the layout slot
     it hits (`ly (e.loc - h.base) = some (e.ty, e.width)`), as in A; on the rest of the page, and after a revocation
     through the cached translation, the recording stays free. An unconfined
     one writes any word, outside parties create cells outside the durable region and grant or share, never to a
     context of a
    declared device (`device`), only handles they
     hold of cells in use (as A's `Usable`), an outside party preempts a context of the program only
     when row 22 does not hold (`hw.noSignals = false`: under row 22 the host stops no single context
     and lets no handler run in one), the memory has faults, the machine crashes and the outside touches a timing
     cell only when the hardware lets it, the
    runtime holds, and its handoff edges are exactly the canonical ones its events justify (`canonicalHandoff`). -/
def ExecutionOf (code : Code) (hw : Hw) (outside device : Ctx → Bool) (dom0 : Ctx → Nat) (x : Execution) : Prop :=
  x.WellFormed ∧ x.domain0 = dom0 ∧ Runtime x ∧ (∀ i l v, x.event i = some (.fault l v) →
    hw.faults = true ∨ hw.stableHw = false) ∧
  (∀ i, x.event i = some .crash → hw.crashes = true ∨ hw.stableHw = false) ∧ (hw.mca = true → x.MultiCopyAtomic outside) ∧
  (∀ i cell w, x.event i = some (.noise cell w) → hw.outsideTouches cell = true ∨
    (∃ d, hw.timingCell d = cell ∧ hw.memPartitioned d = false) ∨ hw.stableHw = false) ∧
  (∀ i c d, x.event i = some (.clockJump c d) →
    hw.wall (x.timelineBefore i ++ [(c, d)]) < hw.wall (x.timelineBefore i) + d) ∧
  (∀ i d, x.event i = some (.resetDev d) → device d = true ∧ hw.noPartialReset = false) ∧
  (∀ i l, x.event i = some (.writeBack l) → hw.crashes = true ∨ hw.stableHw = false) ∧
  (∀ i l, x.event i = some (.drainDev l) → hw.dmaCoherent = false) ∧
  (∀ i h e, x.event i = some (.devWrite h e) → hw.dmaCoherent = false) ∧
  (∀ c, ∃ evs, x.EventsOf c evs ∧
    (outside c = false → Thread x code hw c (TCtl.init code c) evs ∧
      (c ≠ 0 → ∀ p ∈ evs, p.2 ≠ .crash → ∃ s c₀ d, x.event s = some (.spawn c₀ c d) ∧ Hb x s p.1 ∧
        ¬ x.CrashBetween s p.1) ∧
      (∀ j c₀ hs, x.event j = some (.preempt c₀ c hs) → ∀ p ∈ evs, j < p.1 →
        (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ (∃ k, j < k ∧ k < p.1 ∧ x.event k = some .crash) ∨
        ∃ c' d, p.2 = .clockJump c' d) ∧
      ∀ j c₀ hs, x.event j = some (.preempt c₀ c hs) → ∀ p ∈ evs, p.1 < j →
        (∀ q ∈ evs, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
        (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch c cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨ (∃ pc r v h, p.2 = .glitch c pc r v h) ∨
        p.2 = .resetDev c ∨ ∃ c' d, p.2 = .clockJump c' d) ∧
    (outside c = true → ∀ p ∈ evs, (∃ m, p.2 = .recv c m) ∨ (∃ h e, p.2 = .access h e none 0 ∧
      (e.kind = .write ∨ e.kind = .read) ∧ e.order = .rlx ∧ e.label = 0 ∧
        (hw.confined c = true → x.Holds c h p.1 ∧ (e.kind = .write → h.write = true) ∧
        ((∀ r c' h', r < p.1 → x.event r = some (.revoke c' h') → ¬ (h'.base = h.base ∧ h'.gen = h.gen)) ∨
        (hw.iommuFlushOnRevoke = false ∧ ∃ r c' h', r < p.1 ∧ x.event r = some (.revoke c' h') ∧ h'.base = h.base ∧
          h'.gen = h.gen ∧
          ∀ f, r < f → f < p.1 → x.event f ≠ some (.flushDev c h.base h.gen))) ∧
        ∃ n c' size o lb k pu du ly shp, (x.event n = some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∨
          ∃ content, x.event n = some (.allocFresh c' h.base size h.gen o lb k pu du ly shp content)) ∧
          OnPages hw h.base size e.loc ∧
          ((∀ r c' h', r < p.1 → x.event r = some (.revoke c' h') → ¬ (h'.base = h.base ∧ h'.gen = h.gen)) →
            h.base ≤ e.loc → e.loc < h.base + size → ly (e.loc - h.base) = some (e.ty, e.width)))) ∨
      (∃ h e, p.2 = .devWrite h e ∧ e.kind = .write ∧ hw.dmaCoherent = false ∧ e.order = .rlx ∧ e.label = 0 ∧
        (hw.confined c = true → x.Holds c h p.1 ∧ h.write = true ∧
        ((∀ r c' h', r < p.1 → x.event r = some (.revoke c' h') → ¬ (h'.base = h.base ∧ h'.gen = h.gen)) ∨
        (hw.iommuFlushOnRevoke = false ∧ ∃ r c' h', r < p.1 ∧ x.event r = some (.revoke c' h') ∧ h'.base = h.base ∧
          h'.gen = h.gen ∧
          ∀ f, r < f → f < p.1 → x.event f ≠ some (.flushDev c h.base h.gen))) ∧
        ∃ n c' size o lb k pu du ly shp, (x.event n = some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∨
          ∃ content, x.event n = some (.allocFresh c' h.base size h.gen o lb k pu du ly shp content)) ∧
          OnPages hw h.base size e.loc ∧
          ((∀ r c' h', r < p.1 → x.event r = some (.revoke c' h') → ¬ (h'.base = h.base ∧ h'.gen = h.gen)) →
            h.base ≤ e.loc → e.loc < h.base + size → ly (e.loc - h.base) = some (e.ty, e.width)))) ∨
        p.2 = .crash ∨
      (∃ base size gen owner label purpose,
        p.2 = .alloc c base size gen owner label .data purpose 0 (rawLayout size) label ∧
        (∀ b n, x.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
        0 < size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64 ∧
        gen = ((x.cellsAt p.1 base).elim 0 fun c => c.2.1 + 1)) ∨
      (∃ base size gen owner label purpose content,
        p.2 = .allocFresh c base size gen owner label .data purpose 0 (rawLayout size) label content ∧
        hw.zeroesFresh = false ∧
        (∀ b n, x.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
        0 < size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64 ∧
        gen = ((x.cellsAt p.1 base).elim 0 fun c => c.2.1 + 1)) ∨
      (∃ d h shp, p.2 = .grant c d h none shp ∧ outside d = false ∧ device d = false ∧ x.Holds c h p.1 ∧
        x.LiveAt p.1 h.base h.gen) ∨
      (∃ d h shp, p.2 = .share c d h shp ∧ outside d = false ∧ device d = false ∧ x.Holds c h p.1 ∧
        x.LiveAt p.1 h.base h.gen) ∨
      (∃ c' hs, p.2 = .preempt c c' hs ∧ outside c' = false ∧ hw.noSignals = false) ∨
      (∃ l g, p.2 = .flushDev c l g) ∨ (∃ d, p.2 = .resetDev d))) ∧
  x.handoff = canonicalHandoff x.event

end Gabbro.Core.Axiomatic
