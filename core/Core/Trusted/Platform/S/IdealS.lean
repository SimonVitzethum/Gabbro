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
    thread or, for drains, evictions, flush completions, crashes and faults, by the environment; a step is visible when another
    thread or the outside can see it: a system call, a flush, a store reaching memory, a locked instruction, an
    access marked atomic (as A and B show atomic accesses) or shared (as A shows an access to a shared cell;
    `SharedMarked` asks every access others also make to carry the mark), a write-back, a crash or a sample of
    memory a co-resident party takes (memory changes only through visible steps, so the ideal run shows the
    same word there); a sample of a thread's register is a probe of that thread, shown where it was taken,
    inside a unit of the thread where the thread stood inside one; a fault is an error step of the
    environment, which may strike inside a unit (the ideal run takes the same); a transient run is
    invisible, as on A and B. -/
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
    | some (.sampled (.mem _) _) => true
    | some (.fault ..) | some (.glitch ..) | some (.spec ..) | some (.sampled ..) => false
    | some _ => true
    | none => false
  error l := match l with
    | some (.fault ..) | some (.glitch ..) => true
    | _ => false
  probe l := match l with
    | some (.sampled (.reg j _) _) => some j
    | _ => none

/-- Refinement on S: every run of the code from its start along which the host keeps its contract and that
    ends where no thread is inside a unit shows the visible steps of an ideal run built from S, which takes
    the same faults, each no later (one may strike inside a unit). -/
def RefinesIdealS (img : SImage) (os : Os) (hw : SHw) : Prop :=
  ∀ tr s, SRun img os hw (SState.start os) tr s → FreshMaps img.io img.decl.durable tr → OutsideKeeps tr img hw.confined →
    (∀ c, IdealRun.Done (implS img os hw) c s) →
    ∃ t' obs, IdealRun.IRun (implS img os hw) (SState.start os) obs t' ∧
      IdealRun.Hoist (implS img os hw) obs ((tr.map fun p => some p.2).filter (implS img os hw).shown)

end Gabbro.Core.S
