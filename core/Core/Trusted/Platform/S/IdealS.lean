module
public import Core.Trusted.Platform.S.Live
/- Machine S read as an implementation of the ideal run; a label is the event with the words it touched. -/
@[expose] public section
namespace Gabbro.Core.S
/-- Whether a mark makes a plain access shared. -/
def isSharedMark : Option SOp → Bool
  | some .shared => true
  | _ => false

/-- The bytes a buffered store writes, as `(0, address, byte)` records. -/
def Pending.toWords (p : Pending) : List (Nat × Nat × Nat) :=
  (List.range p.bytes.length).map fun i => (0, p.addr + i, p.bytes.getD i 0)
/-- The words step `e` from `u` touches, as `(kind, address, value)` records: per byte for a `drain`'s store,
    a `call`'s drained stores (the caller's buffer and the answer's stores when the call maps, the stopped
    thread's), the zeroed fresh range of a mapping call, a `trap`'s buffer, a sampled buffer or stale entry,
    the word an `outsideRead` reads and the bytes a `flushDone` or an `evict` writes back; an `exec` gives
    the micro words of its instruction. -/
def touchedWords (img : SImage) (os : Os) (u : SState) (e : SEv) : List (Nat × Nat × Nat) :=
  match e with
  | .exec k rip => ((u.threads k).bind fun t => (img.code rip).map fun i => i.micro t u.mem).getD []
  | .drain _ p => p.toWords
  | .call k n args r ps => ps.flatMap Pending.toWords ++
      (match os.maps n args r with
      | some (aa, len) => (((u.threads k).map fun t => t.buf.flatMap Pending.toWords).getD [] ++
          (List.range len).map fun i => (0, aa + i, 0))
      | none => []) ++
      match os.stops n args with
      | some j => if j = k then [] else ((u.threads j).map fun t => t.buf.flatMap Pending.toWords).getD []
      | none => []
  | .trap k => ((u.threads k).map fun t => t.buf.flatMap Pending.toWords).getD []
  | .sampled (.buf j p _) _ => (((u.threads j).bind fun t => t.buf.reverse[p]?).map Pending.toWords).getD []
  | .sampled (.stale i) _ => match u.stale[i]? with
    | some e => [(0, e.2.1, e.2.2.1)]
    | none => []
  | .outsideRead _ aa => [(0, aa, u.mem aa)]
  | .flushDone _ addr => (List.range 64).map fun i => (0, addr / 64 * 64 + i, u.mem (addr / 64 * 64 + i))
  | .evict w => (List.range 8).map fun i => (0, w * 8 + i, u.mem (w * 8 + i))
  | _ => []
/-- The thread a probe of S reads, if it reads a thread's. -/
def SEv.probeCtx : SEv → Option Nat
  | .spec k .. => some k
  | .sampled (.reg j _) _ => some j
  | .sampled (.buf j _ _) _ => some j
  | .sampled (.flags j) _ => some j
  | _ => none
/-- A step `x` changes the state the probe `p` of S reads. -/
def probeTouchesEv (img : SImage) (os : Os) (p x : SEv) : Bool :=
  match x with
  | .exec j rip => match p with
    | .spec k _ _ => j == k || match img.code rip with
      | some (.jmp ..) | some (.jcc ..) | some (.mfence) | some (.lfence) => false
      | _ => true
    | .sampled (.buf ..) _ => match img.code rip with
      | some (.xchg ..) => true
      | some (.cmpxchg ..) => true
      | _ => p.probeCtx == some j
    | _ => p.probeCtx == some j
  | .drain _ _ => match p with
    | .spec _ _ _ => true
    | .sampled (.buf ..) _ => true
    | _ => false
  | .call k n args _ _ => match p with
    | .spec _ _ _ => true
    | .sampled (.buf ..) _ => true
    | _ => p.probeCtx == some k || match os.stops n args with
      | some j => p.probeCtx == some j
      | none => false
  | .glitch j _ _ => match p with
    | .spec _ _ _ => true
    | .sampled (.buf ..) _ => false
    | _ => p.probeCtx == some j
  | .fault .. | .outside .. | .flushDone .. | .evict _ => match p with
    | .spec _ _ _ => true
    | .sampled (.buf ..) _ => true
    | _ => false
  | .spec _ _ _ => match p with
    | .spec _ _ _ => true
    | _ => false
  | .wait j => match p with
    | .spec k _ _ => k == j
    | _ => false
  | .trap _ => true
  | .crash => true
  | .sampled .. | .outsideRead .. | .flush _ _ | .offer .. => false
/-- Machine S's end-state equivalence: every field equal except `stale`, which agrees as a multiset
    (its order is the order steps prepended entries; a fault hoisted over a drain permutes it, and
    no later step's effect depends on that order except through the indices a sample or a transient
    choice names, which `labelEq` transports). -/
def equivS (a b : SState) : Prop :=
  a.threads = b.threads ∧ a.mem = b.mem ∧ a.durable = b.durable ∧ a.starts = b.starts ∧
  a.quot = b.quot ∧ a.flushing = b.flushing ∧ a.mapped = b.mapped ∧ a.offer = b.offer ∧ a.stale.Perm b.stale
open Classical in
/-- The index in `b.stale` of the entry `a.stale[i]` holds, for renumbering a stale sample or
    choice between two equivalent states whose stale lists are permutations of each other. -/
noncomputable def staleIdxS (a b : SState) (i : Nat) : Nat :=
  if h : ∃ j, b.stale[j]? = a.stale[i]? then Classical.choose h else i
/-- A sampling source with its stale index renumbered from `a.stale` to `b.stale`. -/
noncomputable def renumberSrcS (a b : SState) : Src → Src
  | .stale i => .stale (staleIdxS a b i)
  | .buf j p o => .buf j p o
  | .reg j r => .reg j r
  | .key aa st => .key aa st
  | .zero => .zero
  | .env v => .env v
  | .quot => .quot
  | .rem => .rem
  | .mem aa => .mem aa
  | .flags j => .flags j
/-- A transient choice with its stale indices renumbered from `a.stale` to `b.stale`. -/
noncomputable def renumberSpecStepS (a b : SState) : SpecStep → SpecStep
  | .exec => .exec
  | .redirect target => .redirect target
  | .sls => .sls
  | .branch target => .branch target
  | .bypass nb => .bypass nb
  | .skip => .skip
  | .sample src => .sample (renumberSrcS a b src)
  | .xchg => .xchg
  | .cmpxchg => .cmpxchg
  | .clflush => .clflush
  | .divFault qs vs => .divFault (renumberSrcS a b qs) (renumberSrcS a b vs)
  | .pastCall => .pastCall
/-- A step event of S transported from `a` to `b`: stale indices renumbered, transient scripts
    renumbered choice by choice, everything else unchanged. -/
noncomputable def transportSEvS (a b : SState) : SEv → SEv
  | .exec k rip => .exec k rip
  | .drain k p => .drain k p
  | .call k n args r ps => .call k n args r ps
  | .flush k addr => .flush k addr
  | .evict w => .evict w
  | .crash => .crash
  | .fault addr v => .fault addr v
  | .glitch k r v => .glitch k r v
  | .spec k sc obs => .spec k (sc.map (renumberSpecStepS a b)) obs
  | .outside party aa v => .outside party aa v
  | .outsideRead party aa => .outsideRead party aa
  | .sampled src v => .sampled (renumberSrcS a b src) v
  | .trap k => .trap k
  | .flushDone k addr => .flushDone k addr
  | .wait k => .wait k
  | .offer k n => .offer k n
/-- The implementation machine S for the ideal run: steps are S steps with their touched words; drains,
    evictions, crashes, faults, transient runs, outside writes and reads and samples are the environment's.
    Visible: a system call, a flush, a store reaching memory, a locked instruction, an atomic or shared
    access (`SharedMarked`), a write-back, a crash, and a sample of a key, of zero, of a planted value, or
    of the last quotient or remainder (a wait entering a blocking call and the offer that releases it are not). Peeks:
    samples of memory and stale entries (shared state changes only
    through visible steps and faults). Probes of a thread: samples of its registers, flags and buffer, and
    its transient runs. A call stopping another thread forces it out; a crash or a trap ends every thread. -/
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
    | some (.fault .., _) | some (.glitch .., _) | some (.spec .., _) | some (.sampled .., _) |
        some (.wait _, _) | some (.offer .., _) => false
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
  equiv := equivS
  labelEq a b l l' := match l, l' with
    | some (e, ws), some (e', ws') => e' = transportSEvS a b e ∧ ws = ws'
    | none, none => True
    | _, _ => False
  faultLoc l := match l with
    | some (.fault a _, _) => some a
    | _ => none
  touches l a := match l with
    | some (.outside _ b _, _) => b == a
    | some (.fault b _, _) => b == a
    | some (.outsideRead _ b, _) => b == a
    | some (.drain _ p, _) => decide (p.addr ≤ a ∧ a < p.addr + p.bytes.length)
    | some (.call _ n args r _, ws) => ws.any (fun w => w.1 == 0 && w.2.1 == a) ||
           (match os.maps n args r with
             | some (b, len) => decide (b ≤ a ∧ a < b + len ∧ os.persistent a = false) | none => false)
    | some (.exec _ rip, ws) => match img.code rip with
      | some (.mac ..) => false
      | some (.lfence) => true
      | _ => ws.any fun w => w.1 == 0 && decide (w.2.1 ≤ a ∧ a < w.2.1 + 8)
    | some (.spec .., _) => true
    | some (.sampled (.mem b) _, _) => decide (b ≤ a ∧ a < b + 8)
    | some (.sampled (.buf ..) _, ws) => ws.any fun w => w.1 == 0 && decide (w.2.1 / 8 * 8 ≤ a ∧ a < w.2.1 / 8 * 8 + 8)
    | some (.sampled (.stale _) _, ws) => ws.any fun w => w.1 == 0 && decide (w.2.1 ≤ a ∧ a < w.2.1 + 8)
    | some (.flushDone _ addr, _) => decide (addr ≤ a ∧ a < addr + 8)
    | some (.evict w, _) => decide (w * 8 ≤ a ∧ a < w * 8 + 8)
    | some (.trap _, ws) => ws.any fun w => w.1 == 0 && w.2.1 == a
    | _ => false
  probeTouches e x := match e, x with
    | some (pe, _), some (xe, _) => probeTouchesEv img os pe xe
    | _, _ => true
  strikes l := match l with
    | some (.glitch k .., _) => some k
    | _ => none
  forces l := match l with
    | some (.call k n args .., _) => match os.stops n args with
      | some j => if j = k then none else some j
      | none => none
    | _ => none
  endsAll l := match l with
    | some (.crash, _) | some (.trap .., _) => true
    | _ => false
  peek l := match l with
    | some (.sampled (.mem _) _, _) | some (.sampled (.stale _) _, _) => true
    | _ => false
/-- Refinement on S: every run from the start along which the outside keeps what it was given (`OutsideKeeps`) shows the
visible steps of an ideal run that ends in the run's. -/
def RefinesIdealS (img : SImage) (os : Os) (hw : SHw) : Prop :=
  (implS img os hw).Lawful ∧ ∀ tr s, SRun img os hw (SState.start os) tr s → OutsideKeeps tr img hw hw.confined →
    ∃ t' obs, IdealRun.IRun (implS img os hw) (fun c => ¬ IdealRun.Done (implS img os hw) c t') []
        (SState.start os) obs t' ∧ (implS img os hw).equiv t' s ∧
      IdealRun.Hoist (implS img os hw) obs
        ((tr.map fun p => some (p.2, touchedWords img os p.1 p.2)).filter (implS img os hw).shown)
end Gabbro.Core.S
