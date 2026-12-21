module

public import Core.Trusted.Axiomatic.Thread.Base
public import Core.Trusted.Axiomatic.Thread.Base2
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Code

/- Machine B executes code too, without machine A (per-step effects as in `Code`): an execution is an event graph whose
  every context follows the code from its entry — its events in program order are those its instructions produce, each
  followed by its tick and touch (the domain timing cell's state gives both); open choices are read off the graph: a
  load returns its read-from write's value (zero if none), a picked handle is at the picked position among held handles
  in A's order, a taken answer is the newest answer to its question since the last crash (only answers an effect cites
  are bound, `AuthIdx`). A crash restarts every unended context from its entry in its starting domain, falls back to
  durable contents, frees every lock and forgets earlier questions/answers. Outside parties write held cells (row 13,
  else queued `devWrite`) and touch shared timing cells; transient runs change only the acting domain's timing cell;
  a clock shows wall time, or charged ticks in a time-partitioned domain. Runtime is `Runtime` in `Thread.Base`. -/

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
      ReadValue x (t.addr k off) rf v → (∀ w, rf = some w → w < i) → x.CellLabel i (t.cap k) lb →
      Emits x hw dur c i t (.load r k off order ty width)
        (.access (t.cap k) ⟨c, .read, t.addr k off, order, v, rf, width, ty, 0⟩ none
          (dur (.load r k off order ty width)))
        (t.put r v (joinLabel (joinLabel (x.wordLabel i (t.addr k off) lb) (t.lab off))
          (joinLabel (t.capLab k) t.ctlLab))).next
  | store (k off v : Reg) (order : Order) (ty width : Nat) (auth : Option Reg) (ai : Option Nat) :
      AuthIdx x c i t auth ai →
      Emits x hw dur c i t (.store k off v order ty width auth)
        (.access (t.cap k) ⟨c, .write, t.addr k off, order, t.reg v, none, width, ty, joinLabel (joinLabel (t.lab v)
          (t.lab off)) (joinLabel (t.capLab k) t.ctlLab)⟩
          ai (dur (.store k off v order ty width auth)))
        t.next
  | swap (r k off v : Reg) (order : Order) (ty width : Nat) (rf : Option Nat) (old lb : Nat) :
      ReadValue x (t.addr k off) rf old → (∀ w, rf = some w → w < i) → x.CellLabel i (t.cap k) lb →
      Emits x hw dur c i t (.swap r k off v order ty width)
        (.access (t.cap k) ⟨c, .rmw, t.addr k off, order, t.reg v, rf, width, ty, joinLabel (joinLabel (t.lab v) (t.lab
          off)) (joinLabel (t.capLab k) t.ctlLab)⟩ none
          (dur (.swap r k off v order ty width)))
        (t.put r old (joinLabel (joinLabel (x.wordLabel i (t.addr k off) lb) (t.lab off))
          (joinLabel (t.capLab k) t.ctlLab))).next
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
  | spawn (r : Reg) (d : Nat) : Emits x hw dur c i t (.spawn r d) (.spawn c (t.reg r) d) t.next
  | join (r : Reg) : Emits x hw dur c i t (.join r) (.join c (t.reg r)) t.next
  | switchDomain (d : Nat) : Emits x hw dur c i t (.switchDomain d)
      (.switchDomain c d t.ctlLab) t.cleared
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
        (t.put r (distinct (x.heldList (t.reg r) i)).length (joinLabel (1 <<< 64) t.ctlLab)).next
    /-- Failed allocation at `i` (as in A, `Code`): any allocation may be refused, one no base admits or of
      size zero always is; nothing created, handle register gets the empty handle. -/
  | allocFail (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
      (owner : Nat) :
      x.DomainAt c i owner →
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout exec owner
          (joinLabel (t.lab size) t.ctlLab))
        { t with
          cap := fun r => if r = k then noHandle else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }
  /-- Admitted allocation reporting success in `st` (as in `Code`): status label = size's, open control's and
    pre-allocation shape's (`x.shapeAt i`); its own shape contribution is size label joined with open control. -/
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
  /-- Failed allocation reporting failure in `st` (as in `Code`): refusal as `allocFail`; status label as in
    `allocS` (size, open control, `x.shapeAt i`). -/
  | allocSFail (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool)
      (owner : Nat) :
      x.DomainAt c i owner →
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout exec owner
          (joinLabel (t.lab size) t.ctlLab))
        (({ t with
          cap := fun r => if r = k then noHandle else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }).put st 0 (joinLabel (joinLabel (t.lab size) t.ctlLab) (x.shapeAt i)))
  /-- `pages` whole pages at a page-aligned base, success in `st` (as in `Code`): data cell of `pages` × page
    size words, raw layout, not executable; status label = page count's, open control's, `x.shapeAt i`'s; own
    shape contribution is page-count label joined with open control. -/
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
  /-- Failed page allocation, failure in `st` (as in `Code`): provider may refuse any allocation; one no
    page-aligned base admits or of zero pages always fails; status label as in `allocP` (page count,
    open control, `x.shapeAt i`). -/
  | allocPFail (k st pages : Reg) (label purpose : Nat) (owner : Nat) :
      x.DomainAt c i owner →
      Emits x hw dur c i t (.allocP k st pages label purpose)
        (.allocFail c (t.reg pages * hw.pageWords) label ((cellKindOf 0).withExec false) purpose
          (dur (.allocP k st pages label purpose)) (rawLayout (t.reg pages * hw.pageWords)) false owner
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
      (∀ l, content l < 2 ^ 64) →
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
      (∀ l, content l < 2 ^ 64) →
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
    /-- Transient clock: wall time of pre-event timeline + ticks run so far; time-partitioned: that domain's
      elapsed + durations run so far. -/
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
    /-- Stale load past newer stores: value before any context's update (write/allocation-zeroing/erasure),
      bypass entry `idx` (`Execution.bypassAt`): store bypass, other-address forwarding, buffer sampling,
      as in A; own bypass with fence-barriers only while no fence of its came since. -/
  | stale {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {r k off : Reg} {order
    : Order} {ty width v lb j : Nat}
      {f : Bool} {c' : Ctx} {l' : Nat} {sc : List TChoice} (idx : Nat) :
      code.instr t.pc = some (.load r k off order ty width) →
      ((c' = c ∧ l' = t.addr k off ∧ hw.storeBypass = true ∧ (f = true → hw.specBarrier = false)) ∨ hw.bufferSampling =
        true) →
      (x.bypassAt i)[idx]? = some (c', l', j, f) → ReadValue x l' (visibleUpdate x.durRegion (x.upTo j) l') v →
      TransientB x code hw c i (done ++ [(c, hw.dur (.load r k off order ty width) w (t.view (.load r k off order ty
        width)))]) fw n (t.put r v lb).next
        (hw.touch w (.load r k off order ty width) (t.touchOf (t.put r v lb).next (.load r k off order ty width))) w' ds
          sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.load r k off order ty width) w (t.view (.load r k off
        order ty width)) + ds) (.stale idx :: sc)
  | halt {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {sc : List TChoice} :
      code.instr t.pc = some .stop →
      TransientB x code hw c i (done ++ [(c, hw.dur .stop w (t.view .stop))]) fw n t.cleared
        (hw.touch w .stop (t.touchOf t.cleared .stop)) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur .stop w (t.view .stop) + ds) (.step :: sc)
  /-- The predictor sends the run to any address at any point, with the registers the run has, as in A. -/
  | redirect {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {sc : List TChoice}
    (pc' : Nat) :
      (hw.specFollowsCode = true → (∃ r tg, code.instr t.pc = some (.branch r tg) ∧ (pc' = tg ∨ pc' = t.pc + 1)) ∨
        ∃ tg, code.instr t.pc = some (.jump tg) ∧ pc' = t.pc + 1) →
      TransientB x code hw c i done fw n { t with pc := pc' } w w' ds sc →
      TransientB x code hw c i done fw n t w w' ds (.redirect pc' :: sc)
    /-- Load fed a store's value (entry `idx`): own word, or another where hardware forwards by prediction, as in A. -/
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
      ReadValue x a (visibleUpdate x.durRegion (x.upTo i) a) v →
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
    /-- Eventless instruction; owes tick + touch of `hw.timingCell dm`, found in state `w`. -/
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
    /-- Transient run between instructions from where it stands (script sends it elsewhere), domain timing cell. -/
  | spec {t : TCtl} {i pc n w ds : Nat} {sc : List TChoice} {evs : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → x.DomainAt c i dm → pc = t.pc → n ≤ hw.specWindow →
      (TransientB x code hw c i [] [] n { t with pc := pc } (x.uarchAt i (hw.timingCell dm)) w ds sc ∨
      (hw.stableHw = false ∧ TransientB x code
        { hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true }
        c i [] [] n { t with pc := pc } (x.uarchAt i (hw.timingCell dm)) w ds sc)) →
      Thread x code hw c t evs → Thread x code hw c t ((i, .spec c pc n (hw.timingCell dm) w sc ds) :: evs)
    /-- Context ends; only stop's tick/touch and still-arriving answers follow, no crash. -/
  | stop {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → Ended x hw c dm t evs →
      Thread x code hw c t ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: evs)
    /-- Context ends; after stop tick/touch + answers a crash: restart from a `RestartTCtlOk` control. -/
  | stopCrash {t t' : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → Ended x hw c dm t evs →
      RestartTCtlOk code c t' → Thread x code hw c t' rest →
      Thread x code hw c t ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) ::
        (evs ++ (k, .crash) :: rest))
  /-- An answer arrives. -/
  | answer {t : TCtl} {i : Nat} {m : Message} {evs : List (Nat × Ev)} :
      Thread x code hw c t evs → Thread x code hw c t ((i, .recv c m) :: evs)
    /-- A crash: the context starts again from an admissible free entry control. -/
  | crash {t t' : TCtl} {i : Nat} {evs : List (Nat × Ev)} :
      RestartTCtlOk code c t' → Thread x code hw c t' evs → Thread x code hw c t ((i, .crash) :: evs)
    /-- Register-faulting hw: a register changes by itself between instructions; event names pc, register, handle. -/
  | glitch {t : TCtl} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {evs : List (Nat × Ev)} :
      (hw.cpuFaults = true ∨ hw.stableHw = false) → t.owed = none →
      Thread x code hw c
        { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q } evs →
      Thread x code hw c t ((i, .glitch c t.pc r v h) :: evs)
  /-- An undeclared party sets a register (handle and IP too, value labelled top) from outside (row 24);
      only hardware without row 24 (`Hw.noUndeclaredAccess = false`) takes this step. -/
  | undSet {t : TCtl} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {npc : Nat}
      {evs : List (Nat × Ev)} :
      hw.noUndeclaredAccess = false → t.owed = none →
      Thread x code hw c
        { t.put r v (1 <<< 64) with cap := fun q => if q = r then h else t.cap q, pc := npc } evs →
      Thread x code hw c t ((i, .undSet c t.pc r v h npc) :: evs)
    /-- Context ends; after stop tick/touch + answers a partial reset of this device context:
      it starts again at its entry. -/
  | stopResetDev {t : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → Ended x hw c dm t evs →
      Thread x code hw c (TCtl.init code c) rest →
      Thread x code hw c t ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ (k, .resetDev c) :: rest))
    /-- A partial reset of this context, program or device: it starts again from its entry, the rest runs on. -/
  | resetDev {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} :
      Thread x code hw c (TCtl.init code c) evs → Thread x code hw c t ((i, .resetDev c) :: evs)
    /-- A warm restart: the context starts again from an admissible free entry control. -/
  | crashWarm {t t' : TCtl} {i : Nat} {evs : List (Nat × Ev)} :
      RestartTCtlOk code c t' → Thread x code hw c t' evs → Thread x code hw c t ((i, .crashWarm) :: evs)
    /-- Context ends; after stop tick/touch + answers a warm restart, then on from an entry. -/
  | stopCrashWarm {t t' : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → Ended x hw c dm t evs →
      RestartTCtlOk code c t' → Thread x code hw c t' rest →
      Thread x code hw c t ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ (k, .crashWarm) :: rest))
    /-- Register-faulting hw: a glitch sets a register and the address (`npc < 2 ^ 64`). -/
  | glitchPc {t : TCtl} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {npc : Nat} {evs : List (Nat × Ev)} :
      (hw.cpuFaults = true ∨ hw.stableHw = false) → t.owed = none → npc < 2 ^ 64 →
      Thread x code hw c { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q, pc := npc } evs →
      Thread x code hw c t ((i, .glitchPc c t.pc r v h npc) :: evs)

end Gabbro.Core.Axiomatic
