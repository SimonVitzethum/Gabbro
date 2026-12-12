module

public import Core.Trusted.Platform.S.Live

/-
  Machine S read as an implementation of the ideal run: which steps another thread or the outside can see,
  and the refinement of the ideal run on S. A label is the event with the words the step touched (from the
  state before it): for an executed instruction the records `SInstr.micro` shows a party sharing the core
  (addresses and values), for a drained or called store its address and word, for a call that stops another
  thread also the stores of that thread the call drains into memory.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Whether a mark makes a plain access shared. -/
def isSharedMark : Option SOp → Bool
  | some .shared => true
  | _ => false

/-- The word a buffered store `p` writes, as `read64` reads it. -/
def Pending.word (p : Pending) : Nat := read64 (fun i => p.bytes.getD i 0) 0

/-- The words the step `e` from state `u` touches, as records `(kind, address, value)`: what an executed
    instruction shows a party sharing the core (`SInstr.micro`), the address and word of a store reaching
    memory (drained, or made by a system call), and, for a call that stops another thread, also the stores
    of that thread the call drains into memory. -/
def touchedWords (img : SImage) (os : Os) (u : SState) (e : SEv) : List (Nat × Nat × Nat) :=
  match e with
  | .exec k rip => match u.threads k with
      | some t => match img.code rip with
        | some i => i.micro t u.mem
        | none => []
      | none => []
  | .drain _ p => [(0, p.addr, p.word)]
  | .call k n args _ ps => ps.map (fun p => (0, p.addr, p.word)) ++
      match os.stops n args with
      | some j => if j = k then [] else match u.threads j with
          | some t => t.buf.map (fun p => (0, p.addr, p.word))
          | none => []
      | none => []
  | _ => []

/-- The implementation machine S of an image for the ideal run: its steps are the steps of S, made by their
    thread or, for drains, evictions, flush completions, crashes, faults, transient runs, outside writes and
    reads and samples, by the environment; a step is visible when another
    thread or the outside can see it: a system call, a flush, a store reaching memory, a locked instruction, an
    access marked atomic (as A and B show atomic accesses) or shared (as A shows an access to a shared cell;
    `SharedMarked` asks every access others also make to carry the mark), a write-back, a crash, a sample a
    co-resident party takes of a key, of zero, of a value it planted, or of the quotient or remainder of the
    last division (these do not change); a sample of memory or of a stale entry is a peek, shown where it was
    taken (the words memory and the stale entries hold change only through visible steps and faults, which
    strike inside units; a fence changes only which entries a fence covers); a sample of a thread's register,
    flags or a store still in its buffer, and a transient run of a thread, are probes of that thread, shown
    where they were taken, inside a unit of the thread where the thread stood inside one; a fault is an error
    step of the environment, which may strike inside a unit (the ideal run takes the same); a system call
    that stops another thread forces it out, inside a unit (as `preempt` on A and B), and a crash or a trap
    ends every thread, inside a unit too: the ideal run suspends such a thread where it stood. -/
def implS (img : SImage) (os : Os) (hw : SHw) : IdealRun.Impl where
  State := SState
  Label := SEv × List (Nat × Nat × Nat)
  step u l v := ∃ e, l = some (e, touchedWords img os u e) ∧ SStep img.code os hw u e v
  actor _ l := l.bind fun p => p.1.thread
  visible l := match l with
    | some (.exec _ rip, _) => match img.code rip with
      | some (.xchg ..) => true
      | some (.cmpxchg ..) => true
      | some (.load ..) => isAtomicMark (img.ann rip) || isSharedMark (img.ann rip)
      | some (.store ..) => isAtomicMark (img.ann rip) || isSharedMark (img.ann rip)
      | _ => false
    | some (.sampled (.key ..) _, _) | some (.sampled (.env _) _, _) | some (.sampled .zero _, _) |
        some (.sampled .quot _, _) | some (.sampled .rem _, _) => true
    | some (.fault .., _) | some (.glitch .., _) | some (.spec .., _) | some (.sampled .., _) => false
    | some (_, _) => true
    | none => false
  error l := match l with
    | some (.fault .., _) | some (.glitch .., _) => true
    | _ => false
  probe l := match l with
    | some (.spec k .., _) => some k
    | some (.sampled (.reg j _) _, _) => some j
    | some (.sampled (.buf j _ _) _, _) => some j
    | some (.sampled (.flags j) _, _) => some j
    | _ => none
  equiv_refl _ := rfl
  faultLoc l := match l with
    | some (.fault a _, _) => some a
    | _ => none
  touches l a := match l with
    | some (_, ws) => ws.any fun w => w.1 == 0 && w.2.1 == a
    | none => false
  strikes l := match l with
    | some (.glitch k .., _) => some k
    | _ => none
  forces l := match l with
    | some (.call k n args .., _) => match os.stops n args with
      | some j => if j = k then none else some j
      | none => none
    | _ => none
  endsAll l := match l with
    | some (.crash, _) | some (.trap _, _) => true
    | _ => false
  forces_visible := by
    intro l c h
    cases l with
    | none => cases h
    | some p =>
        obtain ⟨e, ws⟩ := p
        cases e <;> first | rfl | cases h
  endsAll_visible := by
    intro l h
    cases l with
    | none => cases h
    | some p =>
        obtain ⟨e, ws⟩ := p
        cases e <;> first | rfl | cases h
  peek l := match l with
    | some (.sampled (.mem _) _, _) | some (.sampled (.stale _) _, _) => true
    | _ => false

/-- Refinement on S: every run of the code from its start along which the host keeps its contract shows the
    visible steps of an ideal run built from S that leaves suspended only threads the run leaves inside a
    unit, which takes
    the same faults, each in the unit it struck in (never across a step of the thread it strikes nor across a
    crash), the same samples of registers, flags and
    buffers, each inside a unit of the thread it read where that thread stood inside one, and the same
    samples of memory and stale entries. -/
def RefinesIdealS (img : SImage) (os : Os) (hw : SHw) : Prop :=
  ∀ tr s, SRun img os hw (SState.start os) tr s → FreshMaps img.io img.decl.durable tr → OutsideKeeps tr img hw hw.confined →
    ∃ t' obs, IdealRun.IRun (implS img os hw) (fun c => ¬ IdealRun.Done (implS img os hw) c t') []
        (SState.start os) obs t' ∧ (implS img os hw).equiv t' s ∧
      IdealRun.Hoist (implS img os hw) obs
        ((tr.map fun p => some (p.2, touchedWords img os p.1 p.2)).filter (implS img os hw).shown)

end Gabbro.Core.S
