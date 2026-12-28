module

public import Core.Trusted.Axiomatic.Thread.Base2
public import Core.Trusted.Axiomatic.OfEvents

/- Machine B's per-instruction effects (`Emits`), its silent steps' forward reading of one
   context's events (`CtrlStep`) and the fold of those readings (`CtrlFold`), split out of
   `Thread` for its size guard. -/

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
      hw.InPool x.durRegion (x.sizesAt i) base (t.reg size) →
      gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) →
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.alloc c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout
          (joinLabel (t.lab size) t.ctlLab))
        { t with cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r, capLab := fun r => if r = k then
          joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i) else t.capLab r, pc := t.pc + 1 }
  | free (k : Reg) (lb : Nat) : x.CellLabel i (t.cap k) lb → Emits x hw dur c i t (.free k)
      (.free c (t.cap k) (dur (.free k)) (joinLabel (joinLabel lb (t.capLab k)) t.ctlLab)) t.next
  | load (r k off : Reg) (order : Order) (ty : Nat) (width : Width) (rf : Option Nat) (v lb : Nat) :
      ReadValue x (t.addr k off) rf v → (∀ w, rf = some w → w < i) → x.CellLabel i (t.cap k) lb →
      Emits x hw dur c i t (.load r k off order ty width)
        (.access (t.cap k)
          { ctx := c, kind := .read, loc := t.addr k off, order := order,
            value := (width.bytes t.reg).keep v, rf := rf, width := width.words, ty := ty,
            part := width.bytes t.reg } none
          (dur (.load r k off order ty width)))
        (t.put r ((width.bytes t.reg).get v) (joinLabel (joinLabel (x.wordLabel i (t.addr k off) lb)
          (width.label t.lab off))
          (joinLabel (t.capLab k) t.ctlLab))).next
  | store (k off v : Reg) (order : Order) (ty : Nat) (width : Width) (auth : Option Reg) (ai : Option Nat)
      (b : Option Nat) (old : Nat) :
      AuthIdx x c i t auth ai → x.IntoWord i (t.addr k off) (width.bytes t.reg) b old →
      Emits x hw dur c i t (.store k off v order ty width auth)
        (.access (t.cap k)
          { ctx := c, kind := .write, loc := t.addr k off, order := order,
            value := (width.bytes t.reg).set old (t.reg v), rf := none, width := width.words, ty := ty,
            label := joinLabel (joinLabel (t.lab v) (width.label t.lab off)) (joinLabel (t.capLab k) t.ctlLab),
            part := width.bytes t.reg, base := b }
          ai (dur (.store k off v order ty width auth)))
        t.next
  | rmw (op : RmwOp Reg) (r k off v : Reg) (order : Order) (ty : Nat) (width : Width) (rf : Option Nat) (old lb : Nat)
      (b : Option Nat) (into n : Nat) :
      ReadValue x (t.addr k off) rf old → (∀ w, rf = some w → w < i) → x.CellLabel i (t.cap k) lb →
      x.IntoWord i (t.addr k off) (width.bytes t.reg) b into →
      (width.bytes t.reg ≠ {} → (width.bytes t.reg).get old = (width.bytes t.reg).get into) →
      op.eval (width.bytes t.reg) t.reg ((width.bytes t.reg).get old) (t.reg v) = some n →
      Emits x hw dur c i t (.rmw op r k off v order ty width)
        (.access (t.cap k)
          { ctx := c, kind := .rmw, loc := t.addr k off, order := order,
            value := (width.bytes t.reg).set into n, rf := rf, width := width.words, ty := ty,
            label := joinLabel (joinLabel (joinLabel (t.lab v) (op.label t.lab (x.wordLabel i (t.addr k off) lb)))
              (width.label t.lab off)) (joinLabel (t.capLab k) t.ctlLab),
            part := width.bytes t.reg, base := b, exch := op.exch false } none
          (dur (.rmw op r k off v order ty width)))
        (t.found op r ((width.bytes t.reg).get old) (joinLabel (joinLabel (x.wordLabel i (t.addr k off) lb)
          (width.label t.lab off)) (joinLabel (t.capLab k) t.ctlLab)) true).next
  /-- An exchange that fails is one load, which may find a value held before; a weak one also by a choice of the
      hardware (`gaveUp`). -/
  | rmwFail (op : RmwOp Reg) (r k off v : Reg) (order : Order) (ty : Nat) (width : Width) (rf : Option Nat)
      (old lb : Nat) (gaveUp : Bool) :
      ReadValue x (t.addr k off) rf old → (∀ w, rf = some w → w < i) → x.CellLabel i (t.cap k) lb →
      (if gaveUp then op.exch true = some (some true) else
        op.eval (width.bytes t.reg) t.reg ((width.bytes t.reg).get old) (t.reg v) = none) →
      Emits x hw dur c i t (.rmw op r k off v order ty width)
        (.access (t.cap k)
          { ctx := c, kind := .read, loc := t.addr k off, order := order.failed,
            value := (width.bytes t.reg).keep old, rf := rf, width := width.words, ty := ty,
            part := width.bytes t.reg, exch := op.exch gaveUp } none
          (dur (.rmw op r k off v order ty width)))
        (t.found op r ((width.bytes t.reg).get old) (joinLabel (joinLabel (x.wordLabel i (t.addr k off) lb)
          (width.label t.lab off)) (joinLabel (t.capLab k) t.ctlLab)) false).next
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
  | quarantine (k : Reg) : Emits x hw dur c i t (.quarantine k) (.quarantine c (t.cap k)
      (joinLabel (joinLabel (x.createdLabelAt (t.cap k) i) (t.capLab k)) t.ctlLab)) t.next
  | revoke (k : Reg) : Emits x hw dur c i t (.revoke k) (.revoke c (t.cap k)
      (joinLabel (joinLabel (x.createdLabelAt (t.cap k) i) (t.capLab k)) t.ctlLab)) t.next
  | erase (k : Reg) : Emits x hw dur c i t (.erase k) (.erase c (t.cap k)) t.next
  | persist (k : Reg) : Emits x hw dur c i t (.persist k) (.persist c (t.cap k)) t.next
  | protect (k : Reg) : Emits x hw dur c i t (.protect k) (.protect c (t.cap k)
      (joinLabel (joinLabel (x.createdLabelAt (t.cap k) i) (t.capLab k)) t.ctlLab)) (t.protectNext k)
  /-- A start and its refusal, reported in `st` with the label of an allocation's status, as in `Code`. -/
  | spawn (st r : Reg) (d : Nat) : Emits x hw dur c i t (.spawn st r d) (.spawn c (t.reg r) d)
      (t.put st 1 (joinLabel (joinLabel (t.lab r) t.ctlLab) (x.shapeAt i))).next
  | spawnFail (st r : Reg) (d : Nat) : Emits x hw dur c i t (.spawn st r d) (.spawnFail c (t.reg r) d)
      (t.put st 0 (joinLabel (joinLabel (t.lab r) t.ctlLab) (x.shapeAt i))).next
  | join (r : Reg) : Emits x hw dur c i t (.join r) (.join c (t.reg r)) t.next
  | switchDomain (d : Nat) : Emits x hw dur c i t (.switchDomain d)
      (.switchDomain c d t.ctlLab) t.cleared
  | clock (r : Reg) (v : Nat) :
      v = hw.clock (x.startNo i) (x.clockTicks hw.isolated c i) →
      Emits x hw dur c i t (.clock r) (.clockRead c v) (t.put r v (joinLabel (hw.domLevel (x.domainAtDet c i))
        t.ctlLab)).next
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
  | ctEq (r a b : Reg) (va vb la lb v : Nat) (fa fb : Option Nat) : v ≤ 1 →
      (hw.freeTold = false ∨ hw.reveals c = 0 → v = if va = vb then 1 else 0) →
      x.CellLabel i (t.cap a) la → x.CellLabel i (t.cap b) lb →
      ReadsAt x i (t.cap a).base fa va → ReadsAt x i (t.cap b).base fb vb →
      Emits x hw dur c i t (.ctEq r a b) (.ctEq c (t.cap a) (t.cap b) (dur (.ctEq r a b)) fa fb
          (if hw.reveals c = 0 then none else some v))
        (t.putRel r v (joinLabel (joinLabel (if hw.reveals c = 0 then joinLabel (x.wordLabel i (t.cap a).base la)
          (x.wordLabel i (t.cap b).base lb) else 0) (joinLabel (t.capLab a) (t.capLab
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
          (t.capLab key)) t.ctlLab) (decide (¬ TagPurpose purpose))).next
  /-- Passing handles are those the forced-out context holds there; a context still holding a lock/ticket in the
  folded record is not forced out (the fold clears a lock only on its named holder's release, so another
  context's release leaves the victim's entry standing, as `HoldsLock`/`NoLeak` read holding; under lock
  discipline+exclusivity the readings agree). -/
  | preempt (r : Reg) : t.reg r ≠ c → (t.reg r = 0 ∨ ∃ s c₀ d, x.event s = some (.spawn c₀ (t.reg r) d) ∧ s < i ∧ ∀ k, s
    < k → k < i → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) →
      (∀ e, e < i → ((∃ shp, x.event e = some (.endCtx (t.reg r) shp)) ∨ ∃ c₀ hs shp, x.event e =
        some (.preempt c₀ (t.reg r) hs shp)) → ∃ k,
        e ≤ k ∧ k < i ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm)) →
      (∀ l rk, (x.locksAt i) l ≠ some (t.reg r, rk)) ∧ (∀ l, (x.ticketsAt i).1 (t.reg r) l = none) →
      Emits x hw dur c i t (.preempt r) (.preempt c (t.reg r) (x.heldList (t.reg r) i)
        (joinLabel (joinLabel ((x.heldList (t.reg r) i).foldl
          (fun a h => joinLabel a (x.createdLabelAt h i)) 0) (t.lab r)) t.ctlLab))
        (t.put r (distinct (x.heldList (t.reg r) i)).length
          (joinLabel (joinLabel (joinLabel (hw.domLevel (x.domainAtDet c i)) (x.shapeAt i)) (joinLabel
            ((x.heldList (t.reg r) i).foldl (fun a h => joinLabel a (x.createdLabelAt h i)) 0) (t.lab r)))
              t.ctlLab)).next
    /-- Failed allocation at `i` (as in A, `Code`): refused as `Hw.Refuses` allows; nothing created, handle register
      gets the empty handle. -/
  | allocFail (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
      (owner : Nat) :
      x.DomainAt c i owner →
      hw.Refuses x.durRegion (x.sizesAt i) (t.reg size) →
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout exec owner
          (joinLabel (t.lab size) t.ctlLab))
        { t with
          cap := fun r => if r = k then noHandle else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i) else t.capLab r,
          pc := t.pc + 1 }
  /-- Admitted allocation reporting success in `st` (as in `Code`): status label = size's, open control's and
    pre-allocation shape's (`x.shapeAt i`); its own shape contribution is size label joined with open control. -/
  | allocS (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
      (base gen owner : Nat) :
      x.DomainAt c i owner → 0 < t.reg size →
      (0 < t.reg size → t.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      base + t.reg size ≤ 2 ^ 64 →
      (∀ b n, x.durRegion = some (b, n) → base + t.reg size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ t.reg size = n)) →
      hw.InPool x.durRegion (x.sizesAt i) base (t.reg size) →
      gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) →
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.alloc c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout
          (joinLabel (t.lab size) t.ctlLab))
        (({ t with
          cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i) else t.capLab r,
          pc := t.pc + 1 }).put st 1 (joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i)))
  /-- Failed allocation reporting failure in `st` (as in `Code`): refusal as `allocFail`; status label as in
    `allocS` (size, open control, `x.shapeAt i`). -/
  | allocSFail (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
      (owner : Nat) :
      x.DomainAt c i owner →
      hw.Refuses x.durRegion (x.sizesAt i) (t.reg size) →
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout exec owner
          (joinLabel (t.lab size) t.ctlLab))
        (({ t with
          cap := fun r => if r = k then noHandle else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i) else t.capLab r,
          pc := t.pc + 1 }).put st 0 (joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i)))
  /-- `pages` whole pages at a page-aligned base, success in `st` (as in `Code`): data cell of `pages` × page
    size words, raw layout, not executable; status label = page count's, open control's, `x.shapeAt i`'s; own
    shape contribution is page-count label joined with open control. -/
  | allocP (k st pages : Reg) (label : Nat) (use : PageUse) (base gen owner : Nat) :
      x.DomainAt c i owner → 0 < t.reg pages → base % hw.pageWords = 0 →
      base + t.reg pages * hw.pageWords ≤ 2 ^ 64 →
      (∀ b n, x.durRegion = some (b, n) → base + t.reg pages * hw.pageWords ≤ b ∨ b + n ≤ base ∨
        (base = b ∧ t.reg pages * hw.pageWords = n)) →
      hw.OffPool base (t.reg pages * hw.pageWords) →
      gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) →
      Emits x hw dur c i t (.allocP k st pages label use)
        (.alloc c base (t.reg pages * hw.pageWords) gen owner label ((cellKindOf use.kind).withExec false)
          use.purpose
          (dur (.allocP k st pages label use)) (rawLayout (t.reg pages * hw.pageWords))
          (joinLabel (t.lab pages) t.ctlLab))
        (({ t with
          cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }).put st 1 (joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i)))
  /-- Failed page allocation, failure in `st` (as in `Code`): provider may refuse any allocation; one no page-aligned
  base admits or of zero pages always fails; status label as in `allocP` (page count, open control, `x.shapeAt i`). -/
  | allocPFail (k st pages : Reg) (label : Nat) (use : PageUse) (owner : Nat) :
      x.DomainAt c i owner →
      Emits x hw dur c i t (.allocP k st pages label use)
        (.allocFail c (t.reg pages * hw.pageWords) label ((cellKindOf use.kind).withExec false)
          use.purpose
          (dur (.allocP k st pages label use)) (rawLayout (t.reg pages * hw.pageWords)) false owner
          (joinLabel (t.lab pages) t.ctlLab))
        (({ t with
          cap := fun r => if r = k then noHandle else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }).put st 0 (joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i)))

  /-- An allocation with free contents, without row 31, of a cell not recreated with kept contents. -/
  | allocFresh (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
      (base gen owner : Nat) (content : Loc → Nat) :
      hw.zeroesFresh = false →
      x.DomainAt c i owner → 0 < t.reg size →
      (0 < t.reg size → t.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      base + t.reg size ≤ 2 ^ 64 →
      (∀ b n, x.durRegion = some (b, n) → base + t.reg size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ t.reg size = n)) →
      hw.InPool x.durRegion (x.sizesAt i) base (t.reg size) →
      (∀ b n, x.durRegion = some (b, n) → base = b → t.reg size = n →
        ∀ a' o' l' k' p', a' ≠ i → x.Created a' base (t.reg size) (gen - 1) o' l' k' p' →
          ¬ (Flows l' label ∧ o' = owner ∧ k' = (cellKindOf kind).withExec exec)) →
      (∀ l, content l < 2 ^ 64) →
      gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) →
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.allocFresh c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout
          (joinLabel (t.lab size) t.ctlLab) content)
        { t with cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r, capLab := fun r => if r = k then
          joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i) else t.capLab r, pc := t.pc + 1 }
  | allocSFresh (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
      (base gen owner : Nat) (content : Loc → Nat) :
      hw.zeroesFresh = false →
      x.DomainAt c i owner → 0 < t.reg size →
      (0 < t.reg size → t.reg size % hw.pageWords = 0 → base % hw.pageWords = 0) →
      base + t.reg size ≤ 2 ^ 64 →
      (∀ b n, x.durRegion = some (b, n) → base + t.reg size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ t.reg size = n)) →
      hw.InPool x.durRegion (x.sizesAt i) base (t.reg size) →
      (∀ b n, x.durRegion = some (b, n) → base = b → t.reg size = n →
        ∀ a' o' l' k' p', a' ≠ i → x.Created a' base (t.reg size) (gen - 1) o' l' k' p' →
          ¬ (Flows l' label ∧ o' = owner ∧ k' = (cellKindOf kind).withExec exec)) →
      (∀ l, content l < 2 ^ 64) →
      gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) →
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.allocFresh c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout
          (joinLabel (t.lab size) t.ctlLab) content)
        (({ t with
          cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i) else t.capLab r,
          pc := t.pc + 1 }).put st 1 (joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i)))
  | allocPFresh (k st pages : Reg) (label : Nat) (use : PageUse) (base gen owner : Nat) (content : Loc → Nat) :
      hw.zeroesFresh = false →
      x.DomainAt c i owner → 0 < t.reg pages → base % hw.pageWords = 0 →
      base + t.reg pages * hw.pageWords ≤ 2 ^ 64 →
      (∀ b n, x.durRegion = some (b, n) → base + t.reg pages * hw.pageWords ≤ b ∨ b + n ≤ base ∨
        (base = b ∧ t.reg pages * hw.pageWords = n)) →
      hw.OffPool base (t.reg pages * hw.pageWords) →
      (∀ b n, x.durRegion = some (b, n) → base = b → t.reg pages * hw.pageWords = n →
        ∀ a' o' l' k' p', a' ≠ i → x.Created a' base (t.reg pages * hw.pageWords) (gen - 1) o' l' k' p' →
          ¬ (Flows l' label ∧ o' = owner ∧ k' = (cellKindOf use.kind).withExec false)) →
      (∀ l, content l < 2 ^ 64) →
      gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) →
      Emits x hw dur c i t (.allocP k st pages label use)
        (.allocFresh c base (t.reg pages * hw.pageWords) gen owner label ((cellKindOf use.kind).withExec false)
          use.purpose
          (dur (.allocP k st pages label use)) (rawLayout (t.reg pages * hw.pageWords))
          (joinLabel (t.lab pages) t.ctlLab) content)
        (({ t with
          cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }).put st 1 (joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i)))

/-- One event of context `c` at index `j` read forward from control `t` to `t'`, as `Thread` reads its events backward:
    an answering message leaves the control; a tick discharges the owed instruction (a silent one first, as
    `Thread.silent`, or the owed one as `Thread.tick`); a touch discharges the owed touch and leaves nothing owed; an
    instruction with an event runs as `Emits` and owes its tick and touch; a transient run, a clock jump and an answer
    change no register; a glitch sets a register (and with it the address, `glitchPc`), an undeclared set a register at
    the top label with its address; a crash or warm restart starts again at an admissible entry control; a partial reset
    at the canonical entry; a stop clears the control. The register transitions are exactly `Thread`'s; the catch-all
    tick and touch (`tickAny`/`touchAny`) leave the whole control, owed included, unchanged — they read events `Thread`
    has already discharged past, for register reconstruction only. -/
inductive CtrlStep (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (j : Nat) (t : TCtl) : Ev → TCtl → Prop where
  | recv (m : Message) : CtrlStep x code hw c j t (.recv c m) t
  | tickOwed {p : Pending} :
      t.owed = some p → p.ticked = false →
      CtrlStep x code hw c j t (.tick c (hw.dur p.ins p.w p.view) p.ins.readsArrival)
        { t with owed := some { p with ticked := true } }
  | tickSilent {dm w : Nat} {ins : Instr} {t1 : TCtl} :
      t.owed = none → code.instr (t.atJoin code.joinAt).pc = some ins →
      Silent x hw.hash c j (t.atJoin code.joinAt) ins t1 → x.DomainAt c j dm →
      CtrlStep x code hw c j t (.tick c (hw.dur ins w ((t.atJoin code.joinAt).view x j ins)) ins.readsArrival)
        { t1 with owed := some ⟨ins, t.view x j ins, t.touchOf x j t1 ins, hw.timingCell dm, w, true⟩ }
  | tickAny {d : Nat} {rd : Bool} :
      CtrlStep x code hw c j t (.tick c d rd) t
  | touchOwed {p : Pending} :
      t.owed = some p → p.ticked = true →
      CtrlStep x code hw c j t (.touch c p.cell (hw.touch (x.uarchAt j p.cell) p.ins p.touch))
        { t with owed := none }
  | touchAny {cell w : Nat} :
      CtrlStep x code hw c j t (.touch c cell w) t
  | emit {dm w : Nat} {ins : Instr} {e : Ev} {t1 : TCtl} :
      t.owed = none → code.instr (t.atJoin code.joinAt).pc = some ins →
      Emits x hw (fun ins' => hw.dur ins' w ((t.atJoin code.joinAt).view x j ins')) c j (t.atJoin code.joinAt) ins e t1
        →
      x.DomainAt c j dm →
      CtrlStep x code hw c j t e
        { t1 with owed := some ⟨ins, t.view x j ins, t.touchOf x j t1 ins, hw.timingCell dm, w, false⟩ }
  | specStep {pc n cell w ds : Nat} {sc : List TChoice} :
      t.owed = none → pc = t.pc →
      CtrlStep x code hw c j t (.spec c pc n cell w sc ds) t
  | glitch {r : Reg} {v : Nat} {h : Handle} :
      t.owed = none →
      CtrlStep x code hw c j t (.glitch c t.pc r v h)
        { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q }
  | glitchPc {r : Reg} {v : Nat} {h : Handle} {npc : Nat} :
      t.owed = none → npc < 2 ^ 64 →
      CtrlStep x code hw c j t (.glitchPc c t.pc r v h npc)
        { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q, pc := npc }
  | undSet {r : Reg} {v : Nat} {h : Handle} {npc : Nat} :
      hw.noUndeclaredAccess = false → t.owed = none →
      CtrlStep x code hw c j t (.undSet c t.pc r v h npc)
        { t.put r v (1 <<< 64) with cap := fun q => if q = r then h else t.cap q, pc := npc }
  | crash {t' : TCtl} : RestartTCtlOk code c t' → CtrlStep x code hw c j t .crash t'
  | crashWarm {t' : TCtl} : RestartTCtlOk code c t' → CtrlStep x code hw c j t .crashWarm t'
  | resetDev : CtrlStep x code hw c j t (.resetDev c) (TCtl.init code c)
  | clockJump {c' d : Nat} : CtrlStep x code hw c j t (.clockJump c' d) t
  | endCtx {shp : Nat} :
      code.instr t.pc = some .stop → shp = (t.atJoin code.joinAt).ctlLab →
      CtrlStep x code hw c j t (.endCtx c shp) t.cleared
  /-- Any non-hardware event of `c` read forward with the control unchanged — including a program instruction event of
  `c` that this reading does not run as `Emits` or `Silent`, and any event of a context that never started. With the
  fold's start any admissible entry control (as in `TransientB.regSample`'s and `TransientB.divStale`'s premises), B's
  register reconstruction therefore over-approximates A's: a fold may skip a register-changing event of `c`, or start
  from an entry control whose registers differ from A's, so B may sample registers A does not hold there (stopped or
  never-started registers at their entry labels included). This is the safe direction: the premise is existential, so
  more folds only admit more B runs, and B's legs quantify over all of them. -/
  | envAct {e : Ev} : e.ctx = c → e.ofHw = false → CtrlStep x code hw c j t e t

/-- The control of context `c` after its events `evs` read forward from control `t` (in
    increasing index order): a silent instruction may stand between two events. The
    reconstruction of the control a transient `regSample` or `divStale` of another context samples. -/
inductive CtrlFold (x : Execution) (code : Code) (hw : Hw) (c : Ctx) : TCtl → List (Nat × Ev) → TCtl → Prop where
  | nil {t : TCtl} : CtrlFold x code hw c t [] t
  | silent {j dm w : Nat} {ins : Instr} {t1 u : TCtl} {evs : List (Nat × Ev)} {t : TCtl} :
      t.owed = none → code.instr (t.atJoin code.joinAt).pc = some ins →
      Silent x hw.hash c j (t.atJoin code.joinAt) ins t1 → x.DomainAt c j dm →
      CtrlFold x code hw c { t1 with owed := some ⟨ins, t.view x j ins, t.touchOf x j t1 ins,
        hw.timingCell dm, w, false⟩ } evs u →
      CtrlFold x code hw c t evs u
  | cons {t t' u : TCtl} {j : Nat} {e : Ev} {evs : List (Nat × Ev)} :
      CtrlStep x code hw c j t e t' → CtrlFold x code hw c t' evs u →
      CtrlFold x code hw c t ((j, e) :: evs) u

end Gabbro.Core.Axiomatic
