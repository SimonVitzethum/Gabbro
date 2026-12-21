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
/-- The words step `e` from `u` touches, as `(kind, address, value)` records. -/
def touchedWords (img : SImage) (os : Os) (u : SState) (e : SEv) : List (Nat × Nat × Nat) :=
  match e with
  | .exec k rip => ((u.threads k).bind fun t => (img.code rip).map fun i => i.micro t u.mem).getD []
  | .drain _ p => p.toWords
  | .call k n args r ps => ps.flatMap Pending.toWords ++
      (match os.maps n args r with
      | some (aa, len) => (((u.threads k).map fun t => t.buf.flatMap Pending.toWords).getD [] ++
          (List.range len).map fun i => (0, aa + i, 0))
      | none => [])
  | .trap k => ((u.threads k).map fun t => t.buf.flatMap Pending.toWords).getD []
  | .sampled (.buf j p _) _ => (((u.threads j).bind fun t => t.buf.reverse[p]?).map Pending.toWords).getD []
  | .sampled (.stale i) _ => match u.stale[i]? with
    | some e => [(0, e.2.1, e.2.2.1)]
    | none => []
  | .outsideRead _ aa => [(0, aa, u.mem aa)]
  | .flushDone _ addr => (List.range 64).map fun i => (0, addr / 64 * 64 + i, u.mem (addr / 64 * 64 + i))
  | .flushTorn _ addr _ => (List.range 64).map fun i => (0, addr / 64 * 64 + i, u.mem (addr / 64 * 64 + i))
  | .evict w => (List.range 8).map fun i => (0, w * 8 + i, u.mem (w * 8 + i))
  | .evictTorn w _ => (List.range 8).map fun i => (0, w * 8 + i, u.mem (w * 8 + i))
  | _ => []
/-- The thread a probe of S reads, if it reads a thread's. -/
def SEv.probeCtx : SEv → Option Nat
  | .spec k .. => some k
  | .sampled (.reg j _) _ => some j
  | .sampled (.buf j _ _) _ => some j
  | .sampled (.flags j) _ => some j
  | .undRegRead j _ _ => some j
  | .undFlagsRead j _ => some j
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
    | _ => p.probeCtx == some k
  | .glitch j _ _ | .glitchPc j _ _ _ _ | .undSet j _ _ | .undRip j _ | .undFlagsSet j _ => match p with
    | .spec _ _ _ => true
    | .sampled (.buf ..) _ => false
    | _ => p.probeCtx == some j
  | .fault .. | .outside .. | .undWrite .. | .flushDone .. | .flushTorn .. | .evict _ | .evictTorn .. => match p with
    | .spec _ _ _ => true
    | .sampled (.buf ..) _ => true
    | _ => false
  | .spec _ _ _ => match p with
    | .spec _ _ _ => true
    | _ => false
  | .clockJump _ => false
  | .resetDev j => match p with
    | .spec _ _ _ => true
    | .sampled (.buf ..) _ => false
    | _ => p.probeCtx == some j
  | .intr j => match p with
    | .spec _ _ _ => true
    | .sampled (.buf ..) _ => true
    | _ => p.probeCtx == some j
  | .wait j => match p with
    | .spec k _ _ => k == j
    | _ => false
  | .trap _ => true
  | .crash => true
  | .crashWarm => true
  | .stopNow j _ => match p with
    | .spec _ _ _ => true
    | .sampled (.buf ..) _ => true
    | .sampled (.reg j' _) _ => j' == j
    | .sampled (.flags j') _ => j' == j
    | _ => false
  | .restore => true
  | .sampled .. | .outsideRead .. | .undRead .. | .undRegRead .. | .undFlagsRead .. | .aliasPage .. |
    .physObsCF .. | .copyOut .. | .physObs .. | .flush _ _ | .offer .. | .giveWin .. | .hwFlip .. |
    .fork => false
/-- Machine S's end-state equivalence: all fields equal except `stale` as a multiset. -/
def equivS (a b : SState) : Prop :=
  a.threads = b.threads ∧ a.mem = b.mem ∧ a.durable = b.durable ∧ a.starts = b.starts ∧
  a.quot = b.quot ∧ a.flushing = b.flushing ∧ a.mapped = b.mapped ∧ a.offer = b.offer ∧
  a.hist = b.hist ∧ a.stopping = b.stopping ∧ a.aliases.Perm b.aliases ∧ a.stale.Perm b.stale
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
  | .crashWarm => .crashWarm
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
  | .stopNow j k => .stopNow j k
  | .clockJump v => .clockJump v
  | .resetDev k => .resetDev k
  | .undWrite party aa v => .undWrite party aa v
  | .undRead party aa => .undRead party aa
  | .undSet k r v => .undSet k r v
  | .undRip k npc => .undRip k npc
  | .copyOut aa v => .copyOut aa v
  | .physObs aa v => .physObs aa v
  | .restore => .restore
  | .evictTorn w mask => .evictTorn w mask
  | .flushTorn k addr mask => .flushTorn k addr mask
  | .giveWin src dst base size w => .giveWin src dst base size w
  | .undRegRead k r v => .undRegRead k r v
  | .undFlagsRead k v => .undFlagsRead k v
  | .undFlagsSet k v => .undFlagsSet k v
  | .aliasPage virt phys size => .aliasPage virt phys size
  | .physObsCF k rip nxt => .physObsCF k rip nxt
  | .intr k => .intr k
  | .hwFlip k v => .hwFlip k v
  | .fork => .fork
  | .glitchPc k r v npc fl => .glitchPc k r v npc fl

/-- Whether a mark ends or begins a region (a region end, a revoke or a mapping): such a step is
    visible, as an allocation or free is on B (`visibleAfter`), wherever it stands. -/
def isRegionMark : Option SOp → Bool
  | some (.finishRegion ..) => true
  | some (.revoke ..) => true
  | _ => false

/-- Whether a step event of S is visible, as in `implS.visible`: an atomic or shared access, and every
    region-ending step (its annotation ends a region: a finish or a revoke, as `EndsRegion` reads
    them; a mapping itself is the call that maps, already visible), which closes the unit. On B a
    finish with reuse is a free (always visible) and a quarantine or revoke is visible only for a
    shared cell (`visibleAfter`); `visibleB` takes no history to judge sharing, so S shows every
    region end: S is at least as visible as B here, the stricter choice. -/
def SEv.visibleB (img : SImage) : SEv → Bool
  | .exec _ rip => match img.code rip with
    | some (.xchg ..) => true
    | some (.cmpxchg ..) => true
    | some (.load ..) => isAtomicMark (img.ann rip) || isSharedMark (img.ann rip) ||
        isRegionMark (img.ann rip)
    | some (.store ..) => isAtomicMark (img.ann rip) || isSharedMark (img.ann rip) ||
        isRegionMark (img.ann rip)
    | _ => isRegionMark (img.ann rip)
  | .sampled (.key ..) _ | .sampled (.env _) _ | .sampled Src.zero _ | .sampled Src.quot _ |
      .sampled Src.rem _ => true
  | .fault .. | .glitch .. | .glitchPc .. | .spec .. | .sampled .. | .wait _ | .offer .. => false
  | _ => true
/-- Thread `k` has an open unit in `s`: a silent instruction step of it stands there. -/
def openUnitS (img : SImage) (os : Os) (hw : SHw) (s : SState) (k : Nat) : Prop :=
  ∃ rip v, SStep img.code os hw s (.exec k rip) v ∧ SEv.visibleB img (.exec k rip) = false
open Classical in
/-- While a unit of `k` is open, its drain and a quot/rem/key/env/zero sample stand inside it (shown, not counted). -/
noncomputable def midSCan (img : SImage) (os : Os) (hw : SHw) (s : SState)
    (l : Option (SEv × List (Nat × Nat × Nat))) (k : Nat) : Bool :=
  match l with
  | some (.drain k' _, _) => decide (k' = k ∧ openUnitS img os hw s k)
  | some (.sampled Src.quot _, _) => decide (openUnitS img os hw s k)
  | some (.sampled Src.rem _, _) | some (.evict _, _) | some (.evictTorn _ _, _) => decide (openUnitS img os hw s k)
  | some (.sampled (.key ..) _, _) | some (.sampled (.env _) _, _) | some (.sampled Src.zero _, _) =>
      decide (openUnitS img os hw s k)
  | _ => false
/-- The implementation machine S for the ideal run. -/
noncomputable def implS (img : SImage) (os : Os) (hw : SHw) : IdealRun.Impl where
  State := SState
  Label := SEv × List (Nat × Nat × Nat)
  step u l v := ∃ e, l = some (e, touchedWords img os u e) ∧ SStep img.code os hw u e v
  actor _ l := l.bind fun p => p.1.thread
  visible l := match l with
    | some (e, _) => SEv.visibleB img e
    | none => false
  error l := match l with
    | some (.fault .., _) | some (.glitch .., _) | some (.glitchPc .., _) => true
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
    | some (.flushTorn _ addr _, _) => decide (addr ≤ a ∧ a < addr + 8)
    | some (.evict w, _) => decide (w * 8 ≤ a ∧ a < w * 8 + 8)
    | some (.evictTorn w _, _) => decide (w * 8 ≤ a ∧ a < w * 8 + 8)
    | some (.trap _, ws) => ws.any fun w => w.1 == 0 && w.2.1 == a
    | _ => false
  probeTouches e x := match e, x with
    | some (pe, _), some (xe, _) => probeTouchesEv img os pe xe
    | _, _ => true
  strikes l := match l with
    | some (.glitch k .., _) => some k
    | some (.glitchPc k .., _) => some k
    | _ => none
  forces l := match l with
    | some (.stopNow j k, _) => if j = k then none else some j
    | _ => none
  endsAll l := match l with
    | some (.crash, _) | some (.crashWarm, _) | some (.trap .., _) => true
    | _ => false
  peek l := match l with
    | some (.sampled (.mem _) _, _) | some (.sampled (.stale _) _, _) => true
    | _ => false
  midCan := midSCan img os hw
/-- Refinement on S: every run from the start along which the outside keeps what it was given (`OutsideKeeps`) shows the
visible steps of an ideal run that ends in the run's. -/
def RefinesIdealS (img : SImage) (os : Os) (hw : SHw) : Prop :=
  (implS img os hw).Lawful ∧ ∀ tr s, SRun img os hw (SState.start os) tr s → OutsideKeeps tr img hw hw.confined →
    ∃ t' obs, IdealRun.IRun (implS img os hw) (fun c => ¬ IdealRun.Done (implS img os hw) c t') []
        (SState.start os) obs t' ∧ (implS img os hw).equiv t' s ∧
      IdealRun.Hoist (implS img os hw) obs
        ((tr.map fun p => some (p.2, touchedWords img os p.1 p.2)).filter (implS img os hw).shown)
end Gabbro.Core.S
