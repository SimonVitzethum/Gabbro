module
public import Core.Trusted.Instr
public import Core.Trusted.Platform.Hardware
public import Core.Trusted.Axiomatic.Consistent
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.Timing
/- The control state of a context of machine B and what its steps read: what an executed instruction still owes, the
registers and handles of the control, the values reads return, the handles a
  context holds in the order machine A keeps them.
-/
@[expose] public section
namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref
/-- The handle an empty handle register holds. -/
def noHandle : Handle := ⟨0, 0, false⟩
/-- The control after a domain switch, as A's `Ctl.cleared`: the next instruction, with every register empty. -/
def TCtl.cleared (t : TCtl) : TCtl :=
  ⟨t.pc + 1, fun _ => 0, fun _ => noHandle, fun _ => none, fun _ => 0, fun _ => 0, fun _ => 0, [],
    fun _ => false, t.owed⟩
/-- The control of context `c` at its entry. -/
def TCtl.init (code : Code) (c : Ctx) : TCtl :=
  ⟨code.entry c, fun _ => 0, fun _ => noHandle, fun _ => none, fun _ => 0, fun _ => 0, fun _ => 0, [],
    fun _ => false, none⟩
/-- As A's `Ctl.freeInit`: the entry control at the top label, values zero. -/
def TCtl.freeInit (code : Code) (c : Ctx) : TCtl :=
  { TCtl.init code c with lab := fun _ => 1 <<< 64, capLab := fun _ => 1 <<< 64 }
/-- The entry control of context `c` a loader may hand over at a start on B, mirroring A's
    `AdmissibleCtl`: entry address, any word values in number registers and any handle bases
    below `2 ^ 64` at the top label (handle generations are unbounded, as on A), canonical
    remaining bookkeeping and nothing owed. -/
def AdmissibleTCtlOne (code : Code) (c : Ctx) (t : TCtl) : Prop :=
  t.pc = code.entry c ∧ (∀ r, t.lab r = 1 <<< 64 ∧ t.capLab r = 1 <<< 64 ∧
    t.msgLab r = 0 ∧ t.rel r = false ∧ t.msg r = none ∧ t.reg r < 2 ^ 64 ∧
    ((t.cap r).base < 2 ^ 64)) ∧ t.ctl = [] ∧ t.owed = none
/-- The controls a loader may hand over at a start on B: every context's entry control
    admissible (`AdmissibleTCtlOne`). -/
def AdmissibleTCtl (code : Code) (ctl : Ctx → TCtl) : Prop :=
  ∀ c, AdmissibleTCtlOne code c (ctl c)
/-- A control B may restart context `c` with after a crash: an admissible free entry control
    or the canonical entry control. -/
def RestartTCtlOk (code : Code) (c : Ctx) (t : TCtl) : Prop :=
  AdmissibleTCtlOne code c t ∨ t = TCtl.init code c
/-- The control context `c` starts again with at the crash `i`: one it may restart with, the recorded one where the
    execution records what the environment left (`Execution.free`). -/
def Execution.RestartsAt (x : Execution) (code : Code) (c : Ctx) (i : Nat) (t : TCtl) : Prop :=
  RestartTCtlOk code c t ∧ ∀ f, x.free i = some f → t = f.ctl c
/-- An instruction without an event runs where the next event of its context is the first of `evs`: where the
    execution records how many answers came between it and its tick, that many come first in `evs`. -/
def Execution.LateAt (x : Execution) (evs : List (Nat × Ev)) : Prop :=
  ∀ as j c d rd rest f, evs = as ++ (j, .tick c d rd) :: rest → (∀ p ∈ as, ∃ c' m, p.2 = .recv c' m) →
    x.free j = some f → f.late = as.length
/-- The address an access through handle register `k` and offset register `off` names, modulo `2 ^ 64`, as
    in A. -/
def TCtl.addr (t : TCtl) (k off : Reg) : Nat := wrapLoc ((t.cap k).base + t.reg off)
/-- The memory address an instruction accesses from the control `t`, or zero. -/
def TCtl.touchAddr (t : TCtl) : Instr → Nat
  | .load _ k off .. => t.addr k off
  | .store k off .. => t.addr k off
  | .rmw _ _ k off .. => t.addr k off
  | _ => 0
/-- How the event `e` changes the handles context `c` holds, kept in the order machine A keeps them: the
    handle of a cell it creates and a handle the program (`own`) passes to it come first, one an outside party
    passes to it comes last, so it moves no handle the program picks by its place, a handle it loses is dropped,
    a handle it protects changes in place, its end or a crash drops every handle, and a context that forces another
    out takes its handles before its own. -/
def heldStep (c : Ctx) (own : List Ctx) (hs : List Handle) : Ev → List Handle
  | .alloc c' base _ gen .. => if c' = c then ⟨base, gen, true⟩ :: hs else hs
  | .allocFresh c' base _ gen .. => if c' = c then ⟨base, gen, true⟩ :: hs else hs
  | .resetDev c' => if c' = c then [] else hs
  | .free c' h _ _ => if c' = c then hs.filter fun h' => h' ≠ h else hs
  | .grant c' d h _ _ => if d = c then if c' ∈ own then h :: hs else hs ++ [h] else if c' = c then hs.filter fun h' =>
    h' ≠ h else hs
  | .quarantine c' h .. => if c' = c then hs.filter fun h' => h' ≠ h else hs
  | .revoke c' h .. => if c' = c then hs.filter fun h' => h' ≠ h else hs
  | .protect c' h .. => if c' = c then hs.map fun h' =>
      if h'.base = h.base ∧ h'.gen = h.gen then { h' with write := false } else h'
      else hs
  | .share c' d h _ => if d = c then if c' ∈ own then h :: hs else hs ++ [h] else hs
  | .endCtx c' .. => if c' = c then [] else hs
  | .switchDomain c' _ .. => if c' = c then [] else hs
  | .crash => []
  | .crashWarm => []
  | .preempt c₀ c' hs' .. => if c' = c then [] else if c₀ = c then hs' ++ hs else hs
  | _ => hs
/-- The contexts of the program after `e`: context `0` and every context spawned since the last crash. -/
def ownStep (own : List Ctx) : Ev → List Ctx
  | .spawn _ c _ => c :: own
  | .crash | .crashWarm => [0]
  | _ => own
/-- The handles context `c` holds before event `n`, in order: the events before `n` applied in the order of
    their indices, the order in which the run takes them. A `pick` reads its handle from this list. -/
def Execution.heldList (x : Execution) (c : Ctx) (n : Nat) : List Handle :=
  (((List.range n).filterMap x.event).foldl (fun p e => (ownStep p.1 e, heldStep c p.1 p.2 e)) ([0], [])).2
/-- What an instruction reaches besides its memory access, as in A: cell bases by handle (a nonce cell and a wrap
destination included), the extent it works on as recorded before event `i`, and bookkeeping entries by number. -/
def TCtl.cellBases (t : TCtl) (x : Execution) (i : Nat) : Instr → List Nat
  | .free k | .quarantine k | .revoke k | .erase k | .persist k | .protect k =>
      [(t.cap k).base, (x.cellsAt i (t.cap k).base).elim 0 Prod.fst]
  | .grant k dst _ | .share k dst => [(t.cap k).base, (x.cellsAt i (t.cap k).base).elim 0 Prod.fst, t.reg dst]
  | .preempt c => [t.reg c, (x.heldList (t.reg c) i).length]
  | .pick _ r => [t.reg r]
  | .load _ k .. | .store k .. | .rmw _ _ k .. => [(t.cap k).base]
  | .ctEq _ a b => [(t.cap a).base, (t.cap b).base]
  | .crypto key nonce _ _ => (t.cap key).base :: nonce.toList.map fun n => (t.cap n).base
  | .wrap key dest => [(t.cap key).base, (t.cap dest).base]
  | .mac _ key _ _ => [(t.cap key).base]
  | .ask q | .take _ q => [t.reg q]
  | .spawn _ c _ | .join c => [t.reg c]
  | _ => []
/-- The payload of the answer an instruction took, seen from the control after it, as in A. -/
def TCtl.takenPayload (t' : TCtl) : Instr → Nat
  | .take m _ => ((t'.msg m).map (·.2.payload)).getD 0
  | _ => 0
/-- What an instruction at event `i` shows the hardware before it executes from the control `t`. -/
def TCtl.view (t : TCtl) (x : Execution) (i : Nat) (ins : Instr) : View :=
  ⟨t.pc, t.reg, t.touchAddr ins, t.cellBases x i ins⟩
/-- What an instruction executed from `t` to `t'` shows the timing state. -/
def TCtl.touchOf (t : TCtl) (x : Execution) (i : Nat) (t' : TCtl) (ins : Instr) : Touch :=
  ⟨t.pc, t'.pc, t.touchAddr ins, t.reg, t'.reg, t.cellBases x i ins, t'.takenPayload ins⟩
/-- The next address. -/
def TCtl.next (t : TCtl) : TCtl := { t with pc := t.pc + 1 }
/-- The control after protecting handle register `k`: continue at the next address, and every
    register of this context holding a copy of the same cell (same `base` and `gen`) now
    holds its read-only copy, as A's `Ctl.protectNext` does; handles other contexts hold
    by grant or share are untouched. -/
def TCtl.protectNext (t : TCtl) (k : Reg) : TCtl :=
  { t.next with cap := fun r =>
      if (t.cap r).base = (t.cap k).base ∧ (t.cap r).gen = (t.cap k).gen
        then { t.cap r with write := false } else t.cap r }
/-- Set a number register to a value of label `lb`, a word: it keeps the low 64 bits, as A's `Ctl.set`. -/
def TCtl.put (t : TCtl) (r : Reg) (v lb : Nat) : TCtl :=
  { t with reg := fun q => if q = r then v % 2 ^ 64 else t.reg q, lab := fun q => if q = r then lb else t.lab q,
           rel := fun q => if q = r then false else t.rel q }
/-- The control after a read-modify-write, as A's `Ctl.found`. -/
def TCtl.found (t : TCtl) (op : RmwOp Reg) (r : Reg) (v lb : Nat) (made : Bool) : TCtl := match op with
  | .cas e _ => (t.put r v lb).put e made.toNat (joinLabel lb (t.lab e))
  | _ => t.put r v lb
/-- Put the result `v` of a release function (where `rel` says so) into a number register. -/
def TCtl.putRel (t : TCtl) (r : Reg) (v lb : Nat) (rel : Bool := true) : TCtl :=
  { t.put r v lb with rel := fun q => if q = r then rel else t.rel q }
/-- The label of the open control: every branch not yet joined. -/
def TCtl.ctlLab (t : TCtl) : Nat := t.ctl.foldl (fun a e => a ||| e.1) 0
/-- The control after a branch on `r` to `k`: the branch's label opens on the control. -/
def TCtl.branched (t : TCtl) (r : Reg) (k : Nat) : TCtl :=
  { t with pc := k, ctl := (t.lab r ||| ((t.ctl.find? fun e => e.2 == t.pc).map Prod.fst).getD 0, t.pc) ::
      t.ctl.filter fun e => e.2 != t.pc }
/-- The control at its address with the branches that join there closed. -/
def TCtl.atJoin (joinAt : Nat → Option Nat) (t : TCtl) : TCtl :=
  { t with ctl := t.ctl.filter fun e => joinAt e.2 != some t.pc }
/-- The cell kind of an allocation from its number. -/
def cellKindOf : Nat → CellKind
  | 0 => .data
  | 1 => .key
  | 3 => .device
  | _ => .nonce
/-- The answer index an event at `i` of context `c` names for the authorising question register `a`: none
    when no register is named; otherwise the newest answer to `a`'s question received before `i` since the
    last crash, taken by the event itself, or the phantom index `i + 1` when there is no such answer (every
    receipt before `i` has a crash between it and `i`), so an effect citing a missing answer fails currency
    visibly: `Current` there would need `Hb x (i + 1) i`, which is impossible. One index, as the reading takes it: a
    choice of the index would be one that no event of A has and that no adversary is seen to make. The phantom
    form is stable under extension. An answer is used where it is read. -/
def AuthIdx (x : Execution) (c : Ctx) (i : Nat) (t : TCtl) (a : Option Reg) (j : Option Nat) : Prop :=
  match a with
  | none => j = none
  | some q =>
    (∃ k msg, j = some k ∧ x.event k = some (.recv c msg) ∧ msg.qid = t.reg q ∧ Hb x k i ∧ ¬ x.CrashBetween k i ∧
      ∀ k' msg', x.event k' = some (.recv c msg') → msg'.qid = t.reg q → Hb x k' i → ¬ x.CrashBetween k' i →
        k' = k ∨ Hb x k' k) ∨
    (j = some (i + 1) ∧ ∀ k' msg, x.event k' = some (.recv c msg) → msg.qid = t.reg q → Hb x k' i →
      x.CrashBetween k' i)
/-- The value a read of word `l` returns: the value of the update it reads from (zero for an allocation or
    erasure), or the start word `x.seedVal l` when it names none. -/
def ReadValue (x : Execution) (l : Nat) (rf : Option Nat) (v : Nat) : Prop :=
  match rf with
  | none => v = x.seedVal l
  | some w => x.UpdateValue w l v
/-- The word a write event writes, with its value: what a later load of a transient run may be forwarded. -/
def Ev.stores : Ev → List (Nat × Nat)
  | .access _ e _ _ => if e.kind.writes then [(e.loc, e.value)] else []
  | _ => []
/-- The event `e` names the update `w` as a source of what it reads: a read access, a comparison or a nonce. -/
def Ev.ReadsFrom : Ev → Nat → Prop
  | .access _ ev _ _, w => ev.rf = some w ∨ ev.base = some w
  | .ctEq _ _ _ _ fa fb _, w => fa = some w ∨ fb = some w
  | .crypto _ _ _ _ _ _ nf, w => nf = some w
  | _, _ => False
/-- The value `v` of the word `l` read at event `i` from the update `w` the event records, by an instruction
    that reads it besides an access (a nonce, a comparison): the value of that update of `l`, which occurs
    before `i` and does not happen after it, may still hold at `i` and has no update that certainly holds between it and
    `i`; or, when it records none, the start word `x.seedVal l` and no update of `l` that certainly holds
    happens before `i`. This is the coherence a read of B has (`Runtime.coherent`, `Runtime.fresh`). -/
def ReadsAt (x : Execution) (i l : Nat) : Option Nat → Nat → Prop
  | some w, v => x.Updates w l ∧ x.UpdateValue w l v ∧ w < i ∧ ¬ Hb x i w ∧ x.Survives w l i ∧
      ∀ u, x.Updates u l → Hb x w u → Hb x u i → ¬ x.SurelySurvives u l i
  | none, v => v = x.seedVal l ∧ ∀ u, x.Updates u l → Hb x u i → ¬ x.SurelySurvives u l i
/-- The update `u` touches a byte of `p`, the range a read covers: a write of a part touches its bytes, every other
    update the whole word. -/
def Execution.Meets (x : Execution) (u : Nat) (p : Bytes) : Prop :=
  ∀ h e a d, x.event u = some (.access h e a d) → e.part.meets p = true
/-- A write at event `i` of the bytes `p` of the word `l` leaves the other bytes as it finds them: it goes into the word
    `old` of the update `b`, an earlier one (the start word when it names none). A write of the whole word names none.
    -/
def Execution.IntoWord (x : Execution) (i l : Nat) (p : Bytes) (b : Option Nat) (old : Nat) : Prop :=
  if p = {} then b = none else ReadValue x l b old ∧ ∀ w, b = some w → w < i
/-- The update `u` of the word `l` was made into the word of the update `w`, directly or through others. -/
inductive Execution.MadeInto (x : Execution) (l w : Nat) : Nat → Prop where
  | here {u h e a d} : x.event u = some (.access h e a d) → e.kind.writes = true → e.loc = l → e.base = some w →
      x.MadeInto l w u
  | next {v u h e a d} : x.MadeInto l w v → x.event u = some (.access h e a d) → e.kind.writes = true → e.loc = l →
      e.base = some v → x.MadeInto l w u
/-- The writes of parts of a word form one line, as the memory of every machine keeps the bytes of a word: each leaves
    the other bytes of the update it goes into, which may still hold and is not overwritten before it; two of them never
    go into the same update, unless a crash lies between; and what reads an update, or goes into it, misses no update
    made into that one that touches its bytes and happened before. -/
structure Execution.PartsInLine (x : Execution) : Prop where
  into : ∀ j h e a d, x.event j = some (.access h e a d) → e.kind.writes = true → e.part ≠ {} →
    ∃ old, ReadsAt x j e.loc e.base old ∧ e.part.set e.value (e.part.get old) = old
  one : ∀ i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂, x.event i = some (.access h₁ e₁ a₁ d₁) → x.event j = some (.access h₂ e₂ a₂ d₂) →
    e₁.kind.writes = true → e₂.kind.writes = true → e₁.part ≠ {} → e₂.part ≠ {} → e₁.loc = e₂.loc → e₁.base = e₂.base →
      i = j ∨ x.CrashBetween i j ∨ x.CrashBetween j i
  seen : ∀ j h e a d w u, x.event j = some (.access h e a d) →
    (e.rf = some w ∧ x.Meets u e.part ∨ e.base = some w) → x.MadeInto e.loc w u → Hb x u j →
      ¬ x.SurelySurvives u e.loc j
/-- The event reads the bytes `p` of the word `l` and names the update `r` it finds there, the start word when `r` is
none. A write of a part of a word reads the word it goes into. -/
def Ev.Takes : Ev → Nat → Option Nat → Bytes → Prop
  | .access _ e _ _, l, r, p => l = e.loc ∧ (r = e.rf ∧ p = e.part ∧ (e.kind = .write → r ≠ none) ∨
      r = e.base ∧ p = {} ∧ (e.kind.writes = false ∨ e.part = {} → r ≠ none))
  | .ctEq _ a b _ fa fb _, l, r, p => p = {} ∧ (l = a.base ∧ r = fa ∨ l = b.base ∧ r = fb)
  | .crypto _ _ n _ _ _ nf, l, r, p => p = {} ∧ r = nf ∧ ∃ v, n = some (l, v)
  | _, _, _, _ => False
/-- A crash leaves one memory: there are durable contents it may fall back to, each word whole as A writes it back, of
which is all that is read after it from the start or from an update before it. -/
def Execution.LeavesOne (x : Execution) : Prop :=
  ∀ k, (x.event k = some .crash ∨ x.event k = some .crashWarm) → ∃ img, x.DurableImage k img true ∧
    ∀ j e l r p, x.event j = some e → e.Takes l r p → Hb x k j → (∀ w, r = some w → Hb x w k) →
      ∃ v, ReadValue x l r v ∧ p.keep v = p.keep (img l)
/-- How an event changes the locks held (the first fold) and the tickets with their next numbers (the second), as A
records them. A release clears a lock only when the releasing context is the one the fold holds for that lock. -/
def lockStep (lk : Nat → Option (Ctx × Nat)) : Ev → Nat → Option (Ctx × Nat)
  | .lockAcquire c l rank => fun l' => if l' = l then some (c, rank) else lk l'
  | .lockRelease c l => fun l' => if l' = l ∧ (lk l).map Prod.fst = some c then none else lk l'
  | .crash => fun _ => none
  | .crashWarm => fun _ => none
  | _ => lk
def ticketStep (tk : (Ctx → Nat → Option Nat) × (Nat → Nat)) : Ev → (Ctx → Nat → Option Nat) × (Nat → Nat)
  | .lockAcquire c l _ => ((fun c' => if c' = c then (fun l' => if l' = l then none else tk.1 c l') else tk.1 c'), tk.2)
  | .lockWait c l => ((fun c' => if c' = c then (fun l' => if l' = l then some (tk.2 l) else tk.1 c l') else tk.1 c'),
    (fun l' => if l' = l then tk.2 l + 1 else tk.2 l'))
  | .crash => (fun _ _ => none, tk.2)
  | .crashWarm => (fun _ _ => none, tk.2)
  | _ => tk
/-- The locks held before event `i` and the tickets outstanding with their next numbers before it, folded from the
events before it. -/
def Execution.locksAt (x : Execution) (i : Nat) : Nat → Option (Ctx × Nat) := ((List.range i).filterMap x.event).foldl
  lockStep (fun _ => none)
def Execution.ticketsAt (x : Execution) (i : Nat) : (Ctx → Nat → Option Nat) × (Nat → Nat) := ((List.range i).filterMap
  x.event).foldl ticketStep (fun _ _ => none, fun _ => 0)
/-! What a read sees in a list of events: the newest update of a word that still holds. -/
/-- The size of the cell an event allocates, if it allocates the cell of the handle `h`. -/
def allocSize (h : Handle) : Ev → Option Nat
  | .alloc _ base size gen _ _ _ _ _ _ _ => if base = h.base ∧ gen = h.gen then some size else none
  | .allocFresh _ base size gen _ _ _ _ _ _ _ _ => if base = h.base ∧ gen = h.gen then some size else none
  | _ => none
/-- The size of the cell of the handle `h`, from the allocation among the events read so far that created it. -/
def cellSizeIn (evs : List Ev) (h : Handle) : Option Nat := evs.findSome? (allocSize h)
/-- The cell of the handle `h` covers the word `l`, as the events read so far created it. -/
def coversIn (evs : List Ev) (h : Handle) (l : Nat) : Bool :=
  match cellSizeIn evs h with
  | some size => decide (h.base ≤ l) && decide (l < h.base + size)
  | none => false
/-- The last creation at base `b` among the first `u` events, as its context and extent, if any. -/
def lastCreationAt (evs : List Ev) (b : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | u + 1 => match evs[u]? with
    | some (.alloc c b' size ..) => if b' = b then some (c, size) else lastCreationAt evs b u
    | some (.allocFresh c b' size ..) => if b' = b then some (c, size) else lastCreationAt evs b u
    | _ => lastCreationAt evs b u
/-- The partial reset at `u` of device `d` zeroes the word `l`: some base `b ≤ l` whose last creation
    before `u` is `d`'s and covers `l`. -/
def resetZeroes (evs : List Ev) (d l u : Nat) : Bool :=
  (List.range (l + 1)).any fun b => match lastCreationAt evs b u with
    | some (c, size) => decide (c = d) && decide (l < b + size)
    | none => false
/-- Event `u` sets the word `l` to zero: an allocation or an erasure of a cell that covers it, or a
    partial reset of the device whose current cell covers it. -/
def zeroesIn (evs : List Ev) (l u : Nat) : Bool :=
  match evs[u]? with
  | some (.alloc _ base size _ _ _ _ _ _ _ _) => decide (base ≤ l) && decide (l < base + size)
  | some (.allocFresh _ base size _ _ _ _ _ _ _ _ _) => decide (base ≤ l) && decide (l < base + size)
  | some (.resetDev d) => resetZeroes evs d l u
  | some (.erase _ h) => coversIn evs h l
  | _ => false
/-- Event `u` is a fault of the word `l`. -/
def faultsIn (evs : List Ev) (l u : Nat) : Bool :=
  match evs[u]? with
  | some (.fault l' _) => decide (l' = l)
  | _ => false
/-- Event `u` is an undeclared write of the word `l`. -/
def undWritesIn (evs : List Ev) (l u : Nat) : Bool :=
  match evs[u]? with
  | some (.undWrite l' _) => decide (l' = l)
  | _ => false
/-- Event `u` sets the word `l` and its durable contents at once: a zeroing, a fault or an
undeclared write. -/
def setsIn (evs : List Ev) (l u : Nat) : Bool :=
  zeroesIn evs l u || faultsIn evs l u || undWritesIn evs l u
/-- Event `u` updates the word `l`: it writes `l`, or sets it with its durable contents. -/
def updatesIn (evs : List Ev) (l u : Nat) : Bool :=
  match evs[u]? with
  | some (.access _ e _ _) => e.kind.writes && decide (e.loc = l)
  | some (.devWrite _ _) => false
  | some (.undWrite l' _) => decide (l' = l)
  | _ => setsIn evs l u
/-- The event `e` makes the word `l` durable: a persist of a cell that covers it. -/
def persistsIn (evs : List Ev) (l : Nat) : Option Ev → Bool
  | some (.persist _ h) => coversIn evs h l
  | some (.writeBack l') => decide (l' = l)
  | _ => false
/-- Whether the event `e` is a crash. -/
def isCrash : Option Ev → Bool
  | some .crash => true
  | some .crashWarm => true
  | _ => false
/-- The update at `u` of the word `l` still holds after the events read so far: it set the word to zero,
    or every crash after it comes after a persist of the word after it. -/
def survivesIn (evs : List Ev) (l : Nat) (u : Nat) : Bool :=
  setsIn evs l u ||
    (List.range evs.length).all fun k => !(decide (u < k) && isCrash evs[k]?) ||
      (List.range k).any fun p => decide (u < p) && persistsIn evs l evs[p]?

end Gabbro.Core.Axiomatic
