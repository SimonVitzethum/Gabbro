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
/-- The answer index an event at `i` of context `c` names for the authorising question register `a`: none when
    no register is named; otherwise the newest answer to the question in `a` that `c` received before `i`
    since the last crash, taken by the event itself, or a phantom index `k > i` when there is no such
    answer (every receipt of the question before `i` has a crash between it and `i`), so an effect citing
    a missing answer fails currency visibly instead of passing unauthorised: `Current` at `k` would need
    `Hb x k i`, impossible for `k > i`. Any `k > i` qualifies (the reading takes the index just past the
    citing event; `x.size + 1` also qualifies), and the phantom form is stable under extension: it speaks
    only of receipts before `i` and crashes between them and `i`, which `Extends` preserves, and `i < k`
    does not change, whereas `x.size + 1` alone would move under every extension. An answer is used where
    it is read, never kept for a later decision. -/
def AuthIdx (x : Execution) (c : Ctx) (i : Nat) (t : TCtl) (a : Option Reg) (j : Option Nat) : Prop :=
  match a with
  | none => j = none
  | some q =>
    (∃ k msg, j = some k ∧ x.event k = some (.recv c msg) ∧ msg.qid = t.reg q ∧ Hb x k i ∧ ¬ x.CrashBetween k i ∧
      ∀ k' msg', x.event k' = some (.recv c msg') → msg'.qid = t.reg q → Hb x k' i → ¬ x.CrashBetween k' i →
        k' = k ∨ Hb x k' k) ∨
    (∃ k, j = some k ∧ i < k ∧ ∀ k' msg, x.event k' = some (.recv c msg) → msg.qid = t.reg q → Hb x k' i →
      x.CrashBetween k' i)
/-- The value a read event returns: the value of the update it reads from (zero for an allocation or
    erasure), or zero when it names none. -/
def ReadValue (x : Execution) (rf : Option Nat) (v : Nat) : Prop :=
  match rf with
  | none => v = 0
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
    `i`; or, when
    it records none, zero, and no update of `l` that certainly holds happens before `i`. This is the coherence
    a read of B has (`Runtime.coherent`, `Runtime.fresh`). -/
def ReadsAt (x : Execution) (i l : Nat) : Option Nat → Nat → Prop
  | some w, v => x.Updates w l ∧ x.UpdateValue w v ∧ w < i ∧ ¬ Hb x i w ∧ x.Survives w l i ∧
      ∀ u, x.Updates u l → Hb x w u → Hb x u i → ¬ x.SurelySurvives u l i
  | none, v => v = 0 ∧ ∀ u, x.Updates u l → Hb x u i → ¬ x.SurelySurvives u l i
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
  | .quarantine c' h => if c' = c then hs.filter fun h' => h' ≠ h else hs
  | .revoke c' h => if c' = c then hs.filter fun h' => h' ≠ h else hs
  | .protect c' h => if c' = c then hs.map fun h' => if h' = h then { h' with write := false } else h'
      else hs
  | .share _ d h _ => if d = c then h :: hs else hs
  | .endCtx c' => if c' = c then [] else hs
  | .switchDomain c' _ => if c' = c then [] else hs
  | .crash => []
  | .preempt c₀ c' hs' => if c' = c then [] else if c₀ = c then hs ++ hs' else hs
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
  | _ => lk
def ticketStep (tk : (Ctx → Nat → Option Nat) × (Nat → Nat)) : Ev → (Ctx → Nat → Option Nat) × (Nat → Nat)
  | .lockAcquire c l _ => ((fun c' => if c' = c then (fun l' => if l' = l then none else tk.1 c l') else tk.1 c'), tk.2)
  | .lockWait c l => ((fun c' => if c' = c then (fun l' => if l' = l then some (tk.2 l) else tk.1 c l') else tk.1 c'),
    (fun l' => if l' = l then tk.2 l + 1 else tk.2 l'))
  | .crash => (fun _ _ => none, tk.2)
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
      ((∃ gen owner label kind purpose dur ly shp, evs[a]? = some (.alloc c b size gen owner label kind purpose dur ly shp)) ∨
        (∃ gen owner label kind purpose dur ly shp content, evs[a]? = some (.allocFresh c b size gen owner label kind purpose dur ly shp content))) ∧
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
            refine ⟨u, by omega, ?_, Or.inl ⟨g', o', l', k', p', d', y', q', by rw [hev, hb]⟩, (fun i h1 h2 => absurd h2 (by omega))⟩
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
            refine ⟨u, by omega, ?_, Or.inr ⟨g', o', l', k', p', d', y', q', content, by rw [hev, hb]⟩, (fun i h1 h2 => absurd h2 (by omega))⟩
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
/-- Event `u` sets the word `l` and its durable contents at once: a zeroing or a fault. -/
def setsIn (evs : List Ev) (l u : Nat) : Bool := zeroesIn evs l u || faultsIn evs l u
/-- Event `u` updates the word `l`: it writes `l`, or sets it with its durable contents. -/
def updatesIn (evs : List Ev) (l u : Nat) : Bool :=
  match evs[u]? with
  | some (.access _ e _ _) => e.kind.writes && decide (e.loc = l)
  | some (.devWrite _ _) => false
  | _ => setsIn evs l u
/-- The event `e` makes the word `l` durable: a persist of a cell that covers it. -/
def persistsIn (evs : List Ev) (l : Nat) : Option Ev → Bool
  | some (.persist _ h) => coversIn evs h l
  | some (.writeBack l') => decide (l' = l)
  | _ => false
/-- Whether the event `e` is a crash. -/
def isCrash : Option Ev → Bool
  | some .crash => true
  | _ => false
/-- The update at `u` of the word `l` still holds after the events read so far: it set the word to zero,
    or every crash after it comes after a persist of the word after it. -/
def survivesIn (evs : List Ev) (l : Nat) (u : Nat) : Bool :=
  setsIn evs l u ||
    (List.range evs.length).all fun k => !(decide (u < k) && isCrash evs[k]?) ||
      (List.range k).any fun p => decide (u < p) && persistsIn evs l evs[p]?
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
    flows, and owner and kind are the same (as A's `Cell.keepsFor`). -/
def keyFlowsInto : Option (Nat × Nat × CellKind) → Option (Nat × Nat × CellKind) → Bool
  | some a, some b => decide (Flows a.1 b.1) && decide (a.2 = b.2) && decide (a.2.2 = b.2.2)
  | _, _ => false
/-- The event at `u` creates the cell of the durable region `dur` again and keeps its contents, as A does
    (`State.keeps`): it creates the region, and the last cell created at its base before it has the same owner
    and kind and a label that flows into its label. -/
def keepsIn (dur : Option (Nat × Nat)) (evs : List Ev) (u : Nat) : Bool :=
  match dur with
  | some (b, n) => allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
      keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?)
  | none => false
/-- The B index of the update a read of the word `l` reads from after the events read so far: the latest
    update of `l` that still holds, skipping a creation of the durable cell that keeps its contents (under the
    durable region `dur`); none when there is none and the word holds zero. -/
def drainedAt (evs : List Ev) (l : Nat) (u : Nat) : Bool :=
  match evs[u]? with
  | some (.drainDev l') => decide (l' = l) && (List.range u).any fun w => match evs[w]? with
      | some (.devWrite _ e) => e.kind.writes && decide (e.loc = l)
      | _ => false
  | _ => false
/-- `keepsIn` at `u` reads only the first `u + 1` events. -/
theorem keepsIn_take_succ (dR : Option (Nat × Nat)) (evs : List Ev) (u : Nat) :
    keepsIn dR evs u = keepsIn dR (evs.take (u + 1)) u := by
  have htake : ∀ a, a < u + 1 → (evs.take (u + 1))[a]? = evs[a]? := by
    intro a ha
    rw [List.getElem?_take]
    simp only [ha, ↓reduceIte]
  rcases dR with _ | ⟨b, n⟩
  · rfl
  · have hfindgen : ∀ (l : List Nat), (∀ a ∈ l, a < u) →
        l.find? (fun a => allocAt b evs[a]?) = l.find? (fun a => allocAt b (evs.take (u + 1))[a]?) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have hx : x < u := hl x (by simp)
        have hxs : ∀ a ∈ xs, a < u := fun a ha => hl a (List.mem_cons_of_mem x ha)
        rw [List.find?_cons, List.find?_cons, htake x (by omega), ih hxs]
    have hlast : lastKeyAt evs b u = lastKeyAt (evs.take (u + 1)) b u := by
      unfold lastKeyAt
      rw [hfindgen _ (fun a ha => by
        rw [List.mem_reverse, List.mem_range] at ha
        exact ha)]
      cases hf : (List.range u).reverse.find? (fun a => allocAt b (evs.take (u + 1))[a]?) with
      | none => rfl
      | some a0 =>
        have ha0 : a0 < u := by
          have hmem : a0 ∈ (List.range u).reverse := List.mem_of_find?_eq_some hf
          rwa [List.mem_reverse, List.mem_range] at hmem
        simp only [Option.bind_some, htake a0 (by omega)]
    show (allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
        keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?)) =
      (allocAt b (evs.take (u + 1))[u]? && decide (allocExtent (evs.take (u + 1))[u]? = some n) &&
        keyFlowsInto (lastKeyAt (evs.take (u + 1)) b u) (allocKey (evs.take (u + 1))[u]?))
    rw [hlast]
    simp only [List.getElem?_take, show u < u + 1 by omega, ↓reduceIte]

/-- The update a read of `l` reads from: a queued device write counts only once drained. -/
def visibleUpdate (dur : Option (Nat × Nat)) (evs : List Ev) (l : Nat) : Option Nat :=
  (List.range evs.length).reverse.find? fun u =>
    (updatesIn evs l u || drainedAt evs l u) && !keepsIn dur evs u && survivesIn evs l u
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
        | some (.devWrite _ e) => e.kind.writes && decide (e.loc = l)
        | _ => false).elim L fun u =>
        match x.event u with
        | some (.devWrite _ e) => (e.ctx, l, i, false) :: L
        | _ => L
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
  | .access _ ev _ _ => ev.kind ≠ .write → ev.rf = visibleUpdate dur pre ev.loc
  | .ctEq _ a b _ fa fb => fa = visibleUpdate dur pre a.base ∧ fb = visibleUpdate dur pre b.base
  | .crypto _ _ nonce _ _ _ nf => nf = nonce.bind fun p => visibleUpdate dur pre p.1
  | _ => True
/-- An instruction step of context `c` that produces no event but its tick; `n` is the index of the
    context's next event, which is that tick in a run of A (or the size of the run). -/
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
        j' = j ∨ Hb x j' j) →
      Silent x hashf c n t (.take m q) { t with
        msg := fun r => if r = m then some (j, msg) else t.msg r,
        msgLab := fun r => if r = m then joinLabel (joinLabel (t.lab q) msg.label) t.ctlLab else t.msgLab r,
        pc := t.pc + 1 }
  | takeNone (m q : Reg) :
      (∀ j msg, x.event j = some (.recv c msg) → msg.qid = t.reg q → Hb x j n → x.CrashBetween j n) →
      Silent x hashf c n t (.take m q) { t with
        msg := fun r => if r = m then none else t.msg r,
        msgLab := fun r => if r = m then joinLabel (joinLabel (t.lab q) 0) t.ctlLab else t.msgLab r,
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
  | pick (k i : Reg) :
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
  | .redirect pc' => hw.specFollowsCode = true →
      (∃ r tg, code.instr t.pc = some (.branch r tg) ∧ (pc' = tg ∨ pc' = t.pc + 1)) ∨
        ∃ tg, code.instr t.pc = some (.jump tg) ∧ pc' = t.pc + 1
  | .forward idx => ∃ r k off order ty width a' v, code.instr t.pc = some (.load r k off order ty width) ∧
      fw[idx]? = some (a', v) ∧ (a' = t.addr k off ∨ hw.storeBypass = true)
  | .pass => ∃ ins, code.instr t.pc = some ins ∧ ins.passable = true
  | .alloc _ => (∃ k size label kind purpose layout exec,
      code.instr t.pc = some (.alloc k size label kind purpose layout exec)) ∨
      (∃ k st size label kind purpose layout exec,
        code.instr t.pc = some (.allocS k st size label kind purpose layout exec)) ∨
      ∃ k st pages label purpose, code.instr t.pc = some (.allocP k st pages label purpose)
  | .current _ => (∃ r k off order ty width, code.instr t.pc = some (.load r k off order ty width)) ∧
      (hw.bufferSampling = true ∨ hw.specFollowsCode = false)
/-- What may follow the end of a context in domain `dm` from control `t` before a crash: the tick and the touch
    of its stop, once each, and answers that still arrive. -/
def StopTail (x : Execution) (hw : Hw) (c : Ctx) (dm : Nat) (t : TCtl) (evs : List (Nat × Ev)) : Prop :=
  (∀ p ∈ evs, (∃ m, p.2 = .recv c m) ∨
    p.2 = .tick c (hw.dur .stop (x.uarchAt p.1 (hw.timingCell dm)) (t.view .stop)) false ∨
    p.2 = .touch c (hw.timingCell dm) (hw.touch (x.uarchAt p.1 (hw.timingCell dm)) .stop (t.touchOf t .stop))) ∧
  (∀ p ∈ evs, ∀ q ∈ evs, (∃ d r, p.2 = .tick c d r) → (∃ d r, q.2 = .tick c d r) → p.1 = q.1) ∧
  (∀ p ∈ evs, ∀ q ∈ evs, (∃ a b, p.2 = .touch c a b) → (∃ a b, q.2 = .touch c a b) → p.1 = q.1)

/-- `evs` lists the events of context `c` and the crashes with their indices, in happens-before order. -/
def Execution.EventsOf (x : Execution) (c : Ctx) (evs : List (Nat × Ev)) : Prop :=
  (∀ i e, x.event i = some e → ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash) → (i, e) ∈ evs) ∧
  (∀ p ∈ evs, x.event p.1 = some p.2 ∧ ((p.2.ctx = c ∧ p.2.ofHw = false) ∨ p.2 = .crash)) ∧
  evs.Pairwise fun p q => Hb x p.1 q.1

/-- Event `i` is a sequentially consistent access. -/
def Execution.IsSc (x : Execution) (i : Nat) : Prop :=
  ∃ h e a d, x.event i = some (.access h e a d) ∧ e.order = .sc

/-- `v` is the latest sequentially consistent write of the word `l` before event `j` in the order `S` that no crash lies
after. -/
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

/-- Multi-copy atomicity: the sequentially consistent accesses and the writes of outside parties lie in one order that
extends happens-before, and a sequentially
    consistent read of such a write reads the last one before it in that order, and a sequentially consistent read that
    reads no write has none of them before it
    since the last crash, so no two contexts see two writes in different orders and no context reads a location
    backwards. -/
def Execution.MultiCopyAtomic (x : Execution) (outside : Ctx → Bool) : Prop :=
  ∃ S : Nat → Nat → Prop, (∀ i, ¬ S i i) ∧ (∀ i j k, S i j → S j k → S i k) ∧
    (∀ i j, x.IsScOrOutside outside i → x.IsScOrOutside outside j → i ≠ j → S i j ∨ S j i) ∧
    (∀ i j, x.IsScOrOutside outside i → x.IsScOrOutside outside j → Hb x i j → S i j) ∧
    (∀ j h e a d w v, x.event j = some (.access h e a d) → e.order = .sc → e.kind ≠ .write → e.rf = some w →
      x.IsScOrOutside outside w → x.LatestWriteIn (x.IsScOrOutside outside) S e.loc j v → w = v) ∧
    ∀ j h e a d v, x.event j = some (.access h e a d) → e.order = .sc → e.kind ≠ .write → e.rf = none →
      x.IsScOrOutside outside v → x.WritesAt v e.loc → S v j → x.CrashBetween v j

/-- The runtime of the language as part of an execution: allocations are fresh in range and generation, a read returns
an update that may still hold and sees none
    that certainly holds after it, a lock has one holder, a crash is ordered with every event, the waits for one lock
    are ordered, a lock goes to its waiters in the
    order they came, and the sequentially consistent accesses lie in one order that extends happens-before, in which a
    sequentially consistent read sees the latest
    sequentially consistent write of its word or a write that does not happen before it (C11 §29.3). -/
structure Runtime (x : Execution) : Prop where
  disjoint : Disjoint x
  freshGen : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
    x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂)
      →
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
    /-- A context is joined only once it has ended in the same start: every join has an end or a forced exit of the
    joined context before it with no crash between (so
      it synchronises with the join, `Sw`). -/
  joinEnded : ∀ j c c', x.event j = some (.join c c') → ∃ e, (x.event e = some (.endCtx c') ∨
    ∃ c₀ hs, x.event e = some (.preempt c₀ c' hs)) ∧ e < j ∧ ∀ k, e < k → k < j → x.event k ≠ some .crash
  /-- A context acquires a lock only after waiting for it since its last acquisition and the last crash. -/
  waitBeforeAcquire : ∀ a c l r, x.event a = some (.lockAcquire c l r) →
    ∃ w, x.event w = some (.lockWait c l) ∧ Hb x w a ∧ ¬ x.CrashBetween w a ∧
      ∀ k r', x.event k = some (.lockAcquire c l r') → Hb x w k → ¬ Hb x k a
    /-- A context waits for a lock once per acquisition: between two of its waits lies an acquisition or a crash. -/
  waitOnce : ∀ w₁ w₂ c l, x.event w₁ = some (.lockWait c l) → x.event w₂ = some (.lockWait c l) → Hb x w₁ w₂ →
    x.CrashBetween w₁ w₂ ∨ ∃ a r, x.event a = some (.lockAcquire c l r) ∧ Hb x w₁ a ∧ Hb x a w₂

end Gabbro.Core.Axiomatic
