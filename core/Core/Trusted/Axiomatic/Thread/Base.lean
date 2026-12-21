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
/-- What an executed instruction still owes: its tick, which charges the duration the instruction takes from
    the state `w` of the timing cell `cell` of its context's domain (the state the cell has when the tick
    comes), and then its touch, which changes that state; `ticked` once the tick has come. -/
structure Pending where
  ins : Instr
  view : View
  touch : Touch
  cell : Nat
  w : Nat
  ticked : Bool
/-- The control of one context in B: its address and registers; a message register holds the event
    index of an answer together with the answer. -/
structure TCtl where
  pc : Nat
  reg : Reg → Nat
  cap : Reg → Handle
  msg : Reg → Option (Nat × Message)
  /-- The label of the value in each number register. -/
  lab : Reg → Nat
  capLab : Reg → Nat := fun _ => 0
  msgLab : Reg → Nat := fun _ => 0
  ctl : List (Nat × Nat) := []
  /-- The number register holds the direct result of a release function. -/
  rel : Reg → Bool
  /-- What the last instruction owes while its tick or its touch has not come yet. -/
  owed : Option Pending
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
/-- The address an access through handle register `k` and offset register `off` names, modulo `2 ^ 64`, as
    in A. -/
def TCtl.addr (t : TCtl) (k off : Reg) : Nat := wrapLoc ((t.cap k).base + t.reg off)
/-- The memory address an instruction accesses from the control `t`, or zero. -/
def TCtl.touchAddr (t : TCtl) : Instr → Nat
  | .load _ k off .. => t.addr k off
  | .store k off .. => t.addr k off
  | .swap _ k off .. => t.addr k off
  | _ => 0
/-- What an instruction reaches besides its memory access, as in A: cell bases by handle (a nonce cell and a wrap
destination included) and entries of the bookkeeping by number. -/
def TCtl.cellBases (t : TCtl) : Instr → List Nat
  | .free k | .quarantine k | .revoke k | .erase k | .persist k => [(t.cap k).base]
  | .protect k => [(t.cap k).base]
  | .grant k dst _ | .share k dst => [(t.cap k).base, t.reg dst]
  | .pick _ i => [t.reg i]
  | .load _ k .. | .store k .. | .swap _ k .. => [(t.cap k).base]
  | .ctEq _ a b => [(t.cap a).base, (t.cap b).base]
  | .crypto key nonce _ _ => (t.cap key).base :: nonce.toList.map fun n => (t.cap n).base
  | .wrap key dest => [(t.cap key).base, (t.cap dest).base]
  | .mac _ key _ _ => [(t.cap key).base]
  | .ask q | .take _ q => [t.reg q]
  | .spawn c _ | .join c | .preempt c => [t.reg c]
  | _ => []
/-- The payload of the answer an instruction took, seen from the control after it, as in A. -/
def TCtl.takenPayload (t' : TCtl) : Instr → Nat
  | .take m _ => ((t'.msg m).map (·.2.payload)).getD 0
  | _ => 0
/-- What an instruction shows the hardware before it executes from the control `t`. -/
def TCtl.view (t : TCtl) (ins : Instr) : View := ⟨t.pc, t.reg, t.touchAddr ins, t.cellBases ins⟩
/-- What an instruction executed from `t` to `t'` shows the timing state. -/
def TCtl.touchOf (t t' : TCtl) (ins : Instr) : Touch :=
  ⟨t.pc, t'.pc, t.touchAddr ins, t.reg, t'.reg, t.cellBases ins, t'.takenPayload ins⟩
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
/-- Put the result `v` of a release function into a number register. -/
def TCtl.putRel (t : TCtl) (r : Reg) (v lb : Nat) : TCtl :=
  { t.put r v lb with rel := fun q => if q = r then true else t.rel q }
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
  | _ => .nonce
/-- The answer index an event at `i` of context `c` names for the authorising question register `a`: none
    when no register is named; otherwise the newest answer to `a`'s question received before `i` since the
    last crash, taken by the event itself, or a phantom index `k > i` when there is no such answer (every
    receipt before `i` has a crash between it and `i`), so an effect citing a missing answer fails currency
    visibly: `Current` at `k` would need `Hb x k i`, impossible for `k > i`. Any `k > i` qualifies (the
    reading takes the index just past the citing event), and the phantom form is stable under extension.
    An answer is used where it is read. -/
def AuthIdx (x : Execution) (c : Ctx) (i : Nat) (t : TCtl) (a : Option Reg) (j : Option Nat) : Prop :=
  match a with
  | none => j = none
  | some q =>
    (∃ k msg, j = some k ∧ x.event k = some (.recv c msg) ∧ msg.qid = t.reg q ∧ Hb x k i ∧ ¬ x.CrashBetween k i ∧
      ∀ k' msg', x.event k' = some (.recv c msg') → msg'.qid = t.reg q → Hb x k' i → ¬ x.CrashBetween k' i →
        k' = k ∨ Hb x k' k) ∨
    (∃ k, j = some k ∧ i < k ∧ ∀ k' msg, x.event k' = some (.recv c msg) → msg.qid = t.reg q → Hb x k' i →
      x.CrashBetween k' i)
/-- The value a read of word `l` returns: the value of the update it reads from (zero for an allocation or
    erasure), or the start word `x.seedVal l` when it names none. -/
def ReadValue (x : Execution) (l : Nat) (rf : Option Nat) (v : Nat) : Prop :=
  match rf with
  | none => v = x.seedVal l
  | some w => x.UpdateValue w v
/-- The word a write event writes, with its value: what a later load of a transient run may be forwarded. -/
def Ev.stores : Ev → List (Nat × Nat)
  | .access _ e _ _ => if e.kind.writes then [(e.loc, e.value)] else []
  | _ => []
/-- The event `e` names the update `w` as a source of what it reads: a read access, a comparison or a nonce. -/
def Ev.ReadsFrom : Ev → Nat → Prop
  | .access _ ev _ _, w => ev.rf = some w
  | .ctEq _ _ _ _ fa fb, w => fa = some w ∨ fb = some w
  | .crypto _ _ _ _ _ _ nf, w => nf = some w
  | _, _ => False
/-- The value `v` of the word `l` read at event `i` from the update `w` the event records, by an instruction
    that reads it besides an access (a nonce, a comparison): the value of that update of `l`, which occurs
    before `i` and does not happen after it, may still hold at `i` and has no update that certainly holds between it and
    `i`; or, when it records none, the start word `x.seedVal l` and no update of `l` that certainly holds
    happens before `i`. This is the coherence a read of B has (`Runtime.coherent`, `Runtime.fresh`). -/
def ReadsAt (x : Execution) (i l : Nat) : Option Nat → Nat → Prop
  | some w, v => x.Updates w l ∧ x.UpdateValue w v ∧ w < i ∧ ¬ Hb x i w ∧ x.Survives w l i ∧
      ∀ u, x.Updates u l → Hb x w u → Hb x u i → ¬ x.SurelySurvives u l i
  | none, v => v = x.seedVal l ∧ ∀ u, x.Updates u l → Hb x u i → ¬ x.SurelySurvives u l i
/-- How the event `e` changes the handles context `c` holds, kept in the order machine A keeps them: the
    handle of a cell it creates and a handle granted or shared to it come first, a handle it loses is dropped,
    a handle it protects changes in place, its end or a crash drops every handle, and a context that forces another
    out takes its handles after its own. -/
def heldStep (c : Ctx) (hs : List Handle) : Ev → List Handle
  | .alloc c' base _ gen .. => if c' = c then ⟨base, gen, true⟩ :: hs else hs
  | .allocFresh c' base _ gen .. => if c' = c then ⟨base, gen, true⟩ :: hs else hs
  | .resetDev c' => if c' = c then [] else hs
  | .free c' h _ _ => if c' = c then hs.filter fun h' => h' ≠ h else hs
  | .grant c' d h _ _ => if d = c then h :: hs else if c' = c then hs.filter fun h' => h' ≠ h else hs
  | .quarantine c' h .. => if c' = c then hs.filter fun h' => h' ≠ h else hs
  | .revoke c' h .. => if c' = c then hs.filter fun h' => h' ≠ h else hs
  | .protect c' h .. => if c' = c then hs.map fun h' =>
      if h'.base = h.base ∧ h'.gen = h.gen then { h' with write := false } else h'
      else hs
  | .share _ d h _ => if d = c then h :: hs else hs
  | .endCtx c' .. => if c' = c then [] else hs
  | .switchDomain c' _ .. => if c' = c then [] else hs
  | .crash => []
  | .crashWarm => []
  | .preempt c₀ c' hs' .. => if c' = c then [] else if c₀ = c then hs ++ hs' else hs
  | _ => hs
/-- The handles context `c` holds before event `n`, in order: the events before `n` applied in the order of
    their indices, the order in which the run takes them. A `pick` reads its handle from this list. -/
def Execution.heldList (x : Execution) (c : Ctx) (n : Nat) : List Handle := ((List.range n).filterMap x.event).foldl
  (heldStep c) []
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
/-- No creation at `b` in `(a, u)` then the last creation at `b` before `u` is the one at `a`. -/
theorem lastCreationAt_stable {evs : List Ev} {b a c size : Nat} :
    ∀ {u : Nat}, a < u → lastCreationAt evs b (a + 1) = some (c, size) →
      (∀ i, a < i → i < u → ∀ c' sz' g' o' l' k' p' d' y' q',
        evs[i]? ≠ some (.alloc c' b sz' g' o' l' k' p' d' y' q') ∧
        ∀ content, evs[i]? ≠ some (.allocFresh c' b sz' g' o' l' k' p' d' y' q' content)) →
      lastCreationAt evs b u = some (c, size) := by
  intro u
  induction u with
  | zero => intro ha; omega
  | succ u ih =>
    intro ha hcrea hno
    by_cases hau : u = a
    · subst hau
      exact hcrea
    · have hau' : a < u := by omega
      have h1 : lastCreationAt evs b u = some (c, size) :=
        ih hau' hcrea (fun i h1 h2 => hno i h1 (by omega))
      show lastCreationAt evs b (u + 1) = some (c, size)
      simp only [lastCreationAt]
      cases hev : evs[u]? with
      | none => exact h1
      | some e =>
        cases e with
        | alloc c' b' sz' g' o' l' k' p' d' y' q' =>
          by_cases hb : b' = b
          · subst hb
            exact absurd hev (hno u hau' (by omega) c' sz' g' o' l' k' p' d' y' q').1
          · simp only [hb, ↓reduceIte]
            exact h1
        | allocFresh c' b' sz' g' o' l' k' p' d' y' q' content =>
          by_cases hb : b' = b
          · subst hb
            exact absurd hev ((hno u hau' (by omega) c' sz' g' o' l' k' p' d' y' q').2 content)
          · simp only [hb, ↓reduceIte]
            exact h1
        | _ => exact h1

/-- The last creation at `b` before `u` is at some index `a < u` with no later creation at `b` before `u`. -/
theorem lastCreationAt_spec {evs : List Ev} {b u c size : Nat}
    (h : lastCreationAt evs b u = some (c, size)) :
    ∃ a, a < u ∧ lastCreationAt evs b (a + 1) = some (c, size) ∧
      ((∃ gen owner label kind purpose dur ly shp,
        evs[a]? = some (.alloc c b size gen owner label kind purpose dur ly shp)) ∨
        (∃ gen owner label kind purpose dur ly shp content,
          evs[a]? = some (.allocFresh c b size gen owner label kind purpose dur ly shp content))) ∧
      (∀ i, a < i → i < u → ∀ c' sz' g' o' l' k' p' d' y' q',
        evs[i]? ≠ some (.alloc c' b sz' g' o' l' k' p' d' y' q') ∧
        ∀ content, evs[i]? ≠ some (.allocFresh c' b sz' g' o' l' k' p' d' y' q' content)) := by
  induction u generalizing c size with
  | zero => cases h
  | succ u ih =>
    by_cases hu0 : u = 0
    · subst hu0
      simp only [lastCreationAt] at h
      cases hev0 : evs[0]? with
      | none =>
        rw [hev0] at h
        simp only [↓reduceIte] at h
        cases h
      | some e =>
        cases e with
        | alloc c' b' sz' g' o' l' k' p' d' y' q' =>
          by_cases hb : b' = b
          · simp only [hev0, hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨0, by omega, by simp only [lastCreationAt, hev0, hb, ↓reduceIte],
              Or.inl ⟨g', o', l', k', p', d', y', q', by rw [hev0, hb]⟩, (fun i h1 h2 => absurd h2 (by omega))⟩
          · simp only [hev0, hb, ↓reduceIte] at h
            cases h
        | allocFresh c' b' sz' g' o' l' k' p' d' y' q' content =>
          by_cases hb : b' = b
          · simp only [hev0, hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨0, by omega, by simp only [lastCreationAt, hev0, hb, ↓reduceIte],
              Or.inr ⟨g', o', l', k', p', d', y', q', content, by rw [hev0, hb]⟩, (fun i h1 h2 => absurd h2 (by omega))⟩
          · simp only [hev0, hb, ↓reduceIte] at h
            cases h
        | _ =>
          simp only [hev0] at h
          cases h
    · simp only [lastCreationAt] at h
      cases hev : evs[u]? with
      | none =>
        simp only [hev] at h
        obtain ⟨a, ha, hcrea, hcreation, hno⟩ := ih h
        refine ⟨a, by omega, hcrea, hcreation, fun i h1 h2 => ?_⟩
        intro c' sz' g' o' l' k' p' d' y' q'
        by_cases hiu : i = u
        · subst hiu
          exact ⟨(fun heq => by rw [hev] at heq; cases heq),
            (fun content heq => by rw [hev] at heq; cases heq)⟩
        · exact hno i h1 (by omega) c' sz' g' o' l' k' p' d' y' q'
      | some e =>
        cases e with
        | alloc c' b' sz' g' o' l' k' p' d' y' q' =>
          by_cases hb : b' = b
          · simp only [hev, hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨u, by omega, ?_, Or.inl ⟨g', o', l', k', p', d', y',
              q', by rw [hev, hb]⟩, (fun i h1 h2 => absurd h2 (by omega))⟩
            simp only [lastCreationAt, hev]
            rw [if_pos hb]
          · simp only [hev, hb, ↓reduceIte] at h
            obtain ⟨a, ha, hcrea, hcreation, hno⟩ := ih h
            refine ⟨a, by omega, hcrea, hcreation, fun i h1 h2 => ?_⟩
            intro c'' sz'' g'' o'' l'' k'' p'' d'' y'' q''
            by_cases hiu : i = u
            · subst hiu
              exact ⟨(fun heq => by rw [hev] at heq; cases heq <;> exact hb rfl),
                (fun content heq => by rw [hev] at heq; cases heq <;> exact hb rfl)⟩
            · exact hno i h1 (by omega) c'' sz'' g'' o'' l'' k'' p'' d'' y'' q''
        | allocFresh c' b' sz' g' o' l' k' p' d' y' q' content =>
          by_cases hb : b' = b
          · simp only [hev, hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨u, by omega, ?_, Or.inr ⟨g', o', l', k', p', d', y', q',
              content, by rw [hev, hb]⟩, (fun i h1 h2 => absurd h2 (by omega))⟩
            simp only [lastCreationAt, hev]
            rw [if_pos hb]
          · simp only [hev, hb, ↓reduceIte] at h
            obtain ⟨a, ha, hcrea, hcreation, hno⟩ := ih h
            refine ⟨a, by omega, hcrea, hcreation, fun i h1 h2 => ?_⟩
            intro c'' sz'' g'' o'' l'' k'' p'' d'' y'' q''
            by_cases hiu : i = u
            · subst hiu
              exact ⟨(fun heq => by rw [hev] at heq; cases heq <;> exact hb rfl),
                (fun content2 heq => by rw [hev] at heq; cases heq <;> exact hb rfl)⟩
            · exact hno i h1 (by omega) c'' sz'' g'' o'' l'' k'' p'' d'' y'' q''
        | _ =>
          simp only [hev] at h
          obtain ⟨a, ha, hcrea, hcreation, hno⟩ := ih h
          refine ⟨a, by omega, hcrea, hcreation, fun i h1 h2 => ?_⟩
          intro c'' sz'' g'' o'' l'' k'' p'' d'' y'' q''
          by_cases hiu : i = u
          · subst hiu
            exact ⟨(fun heq => by rw [hev] at heq; cases heq),
              (fun content heq => by rw [hev] at heq; cases heq)⟩
          · exact hno i h1 (by omega) c'' sz'' g'' o'' l'' k'' p'' d'' y'' q''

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
