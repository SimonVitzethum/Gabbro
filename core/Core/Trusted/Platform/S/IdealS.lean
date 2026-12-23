module
public import Core.Trusted.Platform.S.Live
/- Machine S as the refinement reads it; a label is the event with the words it touched. -/
@[expose] public section
namespace Gabbro.Core.S
/-- Whether a mark makes a plain access shared. -/
def isSharedMark : Option SOp → Bool
  | some .shared => true
  | _ => false

/-- The bytes a buffered store writes, as `(0, address, byte)` records. -/
def Pending.toWords (p : Pending) : List (Nat × Nat × Nat) :=
  (List.range p.bytes.length).map fun i => (0, p.addr + i, p.bytes.getD i 0)
/-- The call `n` answered with `r` drains its thread's buffer and its own stores (`SysIO.drains`, over the host). -/
def Os.drains (os : Os) (n : Nat) (args : List Nat) (r : Nat) : Bool :=
  (os.maps n args r).isSome || ((os.unmaps n args).isSome && r == 0)
/-- The words step `e` from `u` touches, as `(kind, address, value)` records. -/
def touchedWords (img : SImage) (os : Os) (u : SState) (e : SEv) : List (Nat × Nat × Nat) :=
  match e with
  | .exec k rip => ((u.threads k).bind fun t => (img.code rip).map fun i => i.micro t u.mem).getD []
  | .drain _ p => p.toWords
  | .call k n args r ps => ps.flatMap Pending.toWords ++
      ((if os.drains n args r then ((u.threads k).map fun t => t.buf.flatMap Pending.toWords).getD [] else []) ++
        (match os.maps n args r with
        | some (aa, len) => (List.range len).map fun i => (0, aa + i, 0)
        | none => []))
  | .trap k => ((u.threads k).map fun t => t.buf.flatMap Pending.toWords).getD []
  | .sampled (.buf j p _) _ => (((u.threads j).bind fun t => t.buf.reverse[p]?).map Pending.toWords).getD []
  | .sampled (.stale i) _ => match u.stale[i]? with
    | some e => [(0, e.2.1, e.2.2.1)]
    | none => []
  | .outsideRead _ aa => [(0, aa, u.mem aa)]
  | .flushDone _ addr | .flushTorn _ addr _ => (List.range 8).map fun i => (0, addr + i, u.mem (addr + i))
  | .evict w => (List.range 8).map fun i => (0, w * 8 + i, u.mem (w * 8 + i))
  | .evictTorn w _ => (List.range 8).map fun i => (0, w * 8 + i, u.mem (w * 8 + i))
  | _ => []
/-- Whether a mark begins or ends a region or passes a right on it (an allocation, a region end, a revoke, a give or a
    protection): such a step is visible, as on A and B (`visibleAfter`), wherever it stands. -/
def isRegionMark : Option SOp → Bool
  | some (.alloc ..) => true
  | some (.finishRegion ..) => true
  | some (.revoke ..) => true
  | some (.finishPrivate ..) => true
  | some (.give ..) => true
  | some (.protect ..) => true
  | _ => false

/-- Whether a step event of S is visible, as in `implS.visible`: an atomic or shared access, and every
    step that begins or ends a region (its annotation allocates one or ends one as `EndsRegion` reads them, a private
    end included), which closes the unit, as an allocation, a free, a quarantine and a revoke do on A and B; and a
    thread that begins to wait. -/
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
  | .fault .. | .glitch .. | .glitchPc .. | .spec .. | .sampled .. | .offer .. => false
  | _ => true
/-- Machine S as the refinement reads it. A drain completes a store of its thread, a flush its thread's flush. The
    hardware's own steps touch no word, as on A and B: faults, transient runs, samples, evictions. A flush queues
    its whole line of 64 bytes, but a completed word changes only its persistent bytes, so it touches only those. A
    call touches the memory the operating system reads and fills for it; one a signal ends is its thread's step. -/
def implS (img : SImage) (os : Os) (hw : SHw) : IdealRun.Impl where
  State := SState
  Label := SEv × List (Nat × Nat × Nat)
  step u l v := ∃ e, l = some (e, touchedWords img os u e) ∧ SStep img.code os hw u e v
  actor l := l.bind fun p => match p.1 with
    | .intr k => some k
    | e => e.thread
  visible l := match l with
    | some (e, _) => SEv.visibleB img e
    | none => false
  ends l c := match l with
    | some (.crash, _) | some (.crashWarm, _) | some (.trap _, _) | some (.restore, _) => true
    | some (.stopNow j _, _) | some (.resetDev j, _) => j == c
    | _ => false
  touches _ l a := match l with
    | some (.outside _ b _, _) | some (.outsideRead _ b, _) | some (.undWrite _ b _, _)
      | some (.undRead _ b, _) => b == a
    | some (.drain _ p, _) => decide (p.addr ≤ a ∧ a < p.addr + p.bytes.length)
    | some (.call _ n args r _, ws) => ws.any (fun w => w.1 == 0 && w.2.1 == a) ||
        (match os.maps n args r with
          | some (b, len) => decide (b ≤ a ∧ a < b + len ∧ os.persistent a = false)
          | none => false) ||
        ((img.io.reads n args).toList ++ (img.io.fills n args).toList).any fun q => decide (q.1 ≤ a ∧ a < q.1 + q.2)
    | some (.exec _ rip, ws) => match img.code rip with
      | some (.mac ..) | some .lfence => false
      | _ => ws.any fun w => w.1 == 0 && decide (w.2.1 ≤ a ∧ a < w.2.1 + 8)
    | some (.flushDone _ addr, _) | some (.flushTorn _ addr _, _) =>
        decide (addr ≤ a ∧ a < addr + 8 ∧ os.persistent a = true)
    | some (.trap _, ws) => ws.any fun w => w.1 == 0 && w.2.1 == a
    | some (.resetDev _, _) => true
    | _ => false
  completes l := match l with
    | some (.drain k _, _) | some (.flushDone k _, _) | some (.flushTorn k _ _, _) => some k
    | _ => none
/-- The step at `j` makes the region the allocation at `c` creates, or ends it while it is live. On A and B such a step
    touches every word of the cell (`Impl.touches`); on S the extent stands in the trace, not in the state. -/
def ShapesRegion (tr : STrace) (img : SImage) (c j : Nat) : Prop :=
  j = c ∨ LiveAt tr img c j ∧ ∃ base size label, Allocates tr img c base size label ∧ EndsRegion tr img j base

/-- Units are whole against the steps that make and end regions: between a hidden access of `k` and a step of anybody
    else that allocates or ends a region with a word of it lies a visible step of `k` or its end. -/
def RegionsWhole (img : SImage) (os : Os) (hw : SHw) (tr : STrace) : Prop :=
  ∀ i j c k rip a base size label (s : SState) (acc : SAccess), tr[i]? = some (s, .exec k rip) →
    SEv.visibleB img (.exec k rip) = false → tr.access img i = some acc → acc.addr ≤ a → a < acc.addr + 8 →
    ShapesRegion tr img c j → Allocates tr img c base size label → base ≤ a → a < base + size →
    tr.thread j ≠ some k → ∃ (m : Nat) (z : SState × SEv), tr[m]? = some z ∧ (i < m ∧ m < j ∨ j < m ∧ m < i) ∧
      ((implS img os hw).actor (some (z.2, [])) = some k ∧ SEv.visibleB img z.2 = true ∨
        (implS img os hw).ends (some (z.2, [])) k = true)

/-- Refinement on S: every run from the start within the declared fault envelope, along which the outside keeps what it
    was given (`RunsWithin`), has whole units, against the words the steps touch and the regions they make and end. -/
def RefinesIdealS (img : SImage) (os : Os) (hw : SHw) : Prop :=
  ∀ tr, RunsWithin img os hw tr →
    IdealRun.WholeUnits (implS img os hw) (tr.map fun p => (p.1, some (p.2, touchedWords img os p.1 p.2))) ∧
      RegionsWhole img os hw tr
end Gabbro.Core.S
