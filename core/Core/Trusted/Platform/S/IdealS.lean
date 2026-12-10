module

public import Core.Trusted.Platform.S.Live

/-
  Machine S read as an implementation of the ideal run: which steps another thread or the outside can see,
  and the refinement of the ideal run on S.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Whether a mark makes a plain access shared. -/
def isSharedMark : Option SOp → Bool
  | some .shared => true
  | _ => false

/-- The implementation machine S of an image for the ideal run: its steps are the steps of S, made by their
    thread or, for drains, evictions, flush completions, crashes, faults, transient runs, outside writes and
    reads and samples, by the environment; a step is visible when another
    thread or the outside can see it: a system call, a flush, a store reaching memory, a locked instruction, an
    access marked atomic (as A and B show atomic accesses) or shared (as A shows an access to a shared cell;
    `SharedMarked` asks every access others also make to carry the mark), a write-back, a crash or a sample a
    co-resident party takes of a key, of zero or of a value it planted (these do not change); a sample of
    memory or of a stale entry is a peek, shown where it was taken and taken inside a unit where it fell
    inside one (the words memory and the stale entries hold change only through visible steps and faults,
    which strike inside units; a fence changes only which entries a fence covers); a sample of a thread's register, flags or a store still in its buffer is a probe of that
    thread, shown where it was taken,
    inside a unit of the thread where the thread stood inside one; a fault is an error step of the
    environment, which may strike inside a unit (the ideal run takes the same); a system call that stops
    another thread forces it out, inside a unit (as `preempt` on A and B), and a crash or a trap ends every
    thread, inside a unit too: the ideal run suspends such a thread where it stood; a transient run is invisible, as
    on A and B. A sample of the quotient the core keeps is not shown. -/
def implS (img : SImage) (os : Os) (hw : SHw) : IdealRun.Impl where
  State := SState
  Label := SEv
  step u l v := ∃ e, l = some e ∧ SStep img.code os hw u e v
  actor _ l := l.bind SEv.thread
  visible l := match l with
    | some (.exec _ rip) => match img.code rip with
      | some (.xchg ..) => true
      | some (.cmpxchg ..) => true
      | some (.load ..) => isAtomicMark (img.ann rip) || isSharedMark (img.ann rip)
      | some (.store ..) => isAtomicMark (img.ann rip) || isSharedMark (img.ann rip)
      | _ => false
    | some (.sampled (.key ..) _) | some (.sampled (.env _) _) | some (.sampled .zero _) => true
    | some (.fault ..) | some (.glitch ..) | some (.spec ..) | some (.sampled ..) => false
    | some _ => true
    | none => false
  error l := match l with
    | some (.fault ..) | some (.glitch ..) => true
    | _ => false
  probe l := match l with
    | some (.sampled (.reg j _) _) => some j
    | some (.sampled (.buf j _ _) _) => some j
    | some (.sampled (.flags j) _) => some j
    | _ => none
  strikes l := match l with
    | some (.glitch k ..) => some k
    | _ => none
  forces l := match l with
    | some (.call k n args ..) => match os.stops n args with
      | some j => if j = k then none else some j
      | none => none
    | _ => none
  endsAll l := match l with
    | some .crash | some (.trap _) => true
    | _ => false
  peek l := match l with
    | some (.sampled (.mem _) _) | some (.sampled (.stale _) _) => true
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
    ∃ t' obs, IdealRun.IRun (implS img os hw) (fun c => ¬ IdealRun.Done (implS img os hw) c s) []
        (SState.start os) obs t' ∧
      IdealRun.Hoist (implS img os hw) obs ((tr.map fun p => some p.2).filter (implS img os hw).shown)

end Gabbro.Core.S
