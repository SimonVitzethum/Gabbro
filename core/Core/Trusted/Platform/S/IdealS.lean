module

public import Core.Trusted.Platform.S.Live

/-
  Machine S read as an implementation of the ideal run. A label is the event with the words the step touched
  from the state before it (`SInstr.micro` records; address and word of drained/called stores; for a call
  stopping a thread also its drained stores).
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Whether a mark makes a plain access shared. -/
def isSharedMark : Option SOp → Bool
  | some .shared => true
  | _ => false

/-- The word a buffered store `p` writes, as `read64` reads it. -/
def Pending.word (p : Pending) : Nat := read64 (fun i => p.bytes.getD i 0) 0

/-- The words step `e` from `u` touches, as `(kind, address, value)` records. -/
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

/-- The implementation machine S for the ideal run: steps are S steps with their touched words; drains,
    evictions, crashes, faults, transient runs, outside writes and reads and samples are the environment's.
    Visible: a system call, a flush, a store reaching memory, a locked instruction, an atomic or shared
    access (`SharedMarked`), a write-back, a crash, and a sample of a key, of zero, of a planted value, or
    of the last quotient or remainder. Peeks: samples of memory and stale entries (shared state changes only
    through visible steps and faults). Probes of a thread: samples of its registers, flags and buffer, and
    its transient runs. A call stopping another thread forces it out; a crash or trap ends every thread. -/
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
    intro l c h; cases l with
    | none => cases h
    | some p => obtain ⟨e, ws⟩ := p; cases e <;> first | rfl | cases h
  endsAll_visible := by
    intro l h; cases l with
    | none => cases h
    | some p => obtain ⟨e, ws⟩ := p; cases e <;> first | rfl | cases h
  peek l := match l with
    | some (.sampled (.mem _) _, _) | some (.sampled (.stale _) _, _) => true
    | _ => false

/-- Refinement on S: every run from the start along which the host keeps its contract (`FreshMaps`,
    `OutsideKeeps`) shows the visible steps of an ideal run that ends in the run's end state and leaves
    suspended only threads the run leaves inside a unit, taking the same faults, probes and peeks. -/
def RefinesIdealS (img : SImage) (os : Os) (hw : SHw) : Prop :=
  ∀ tr s, SRun img os hw (SState.start os) tr s → FreshMaps img.io img.decl.durable tr → OutsideKeeps tr img hw hw.confined →
    ∃ t' obs, IdealRun.IRun (implS img os hw) (fun c => ¬ IdealRun.Done (implS img os hw) c t') []
        (SState.start os) obs t' ∧ (implS img os hw).equiv t' s ∧
      IdealRun.Hoist (implS img os hw) obs
        ((tr.map fun p => some (p.2, touchedWords img os p.1 p.2)).filter (implS img os hw).shown)

end Gabbro.Core.S
