module

public import Core.Trusted.Platform.S.Legs2
public import Core.Trusted.Ideal

/- The statements about S that compare runs or follow a run without end, on S's trace alone: noninterference
  (without and with time), determinism, sequential consistency, portability, progress under a fair
  scheduler, and refinement of the ideal run built from S. -/

@[expose] public section

namespace Gabbro.Core.S

/-- The thread whose instruction, system call or flush an event is. -/
def SEv.thread : SEv → Option Nat
  | .exec k _ => some k
  | .call k .. => some k
  | .flush k _ => some k
  | .trap k => some k
  | .wait k => some k
  | _ => none

/-- The runs of an image from its start under `os` and `hw`, along which the outside writes only through
    the windows it was given (`OutsideKeeps`); fresh mappings are the machine's (`SStep.call`). -/
def Runs (img : SImage) (os : Os) (hw : SHw) (tr : STrace) : Prop :=
  (∃ s, SRun img os hw (SState.start os) tr s) ∧ OutsideKeeps tr img hw hw.confined

section
variable (img : SImage)

/-- The answers received whose declared label is within `ℓ` (low) or not (high): question, value and the
    stores the operating system made with it, in order. -/
def inputs (low : Bool) (ℓ : Nat) (tr : STrace) : List (Nat × Nat × List Pending) :=
  (List.range tr.length).filterMap fun i => match tr[i]? with
    | some (_, SEv.call _ n args r ps) => match img.io.input n args with
      | some q => if decide (img.decl.qlabel q &&& ℓ = img.decl.qlabel q) = low then some (q, r, ps) else none
      | none => none
    | _ => none

/-- The steps of the environment of a run that the observer at `ℓ` may know (`low`) or not: the writes of the
    parties outside the image within `ℓ` (`low`) or not, and, as known, every crash, fault, glitch, transient
    run (of its thread, its script blanked), sample source (its value blanked), eviction and flush completion. -/
def envIn (low : Bool) (ℓ : Nat) (tr : STrace) : List (Nat × SEv) :=
  (List.range tr.length).filterMap fun i => match tr[i]? with
    | some (_, SEv.outside to a v) =>
      if decide (img.decl.partyLabel to &&& ℓ = img.decl.partyLabel to) = low then some (i, .outside to a v) else none
    | some (_, SEv.crash) => if low then some (i, .crash) else none
    | some (_, SEv.fault a v) => if low then some (i, .fault a v) else none
    | some (_, SEv.glitch k r v) => if low then some (i, .glitch k r v) else none
    | some (_, SEv.spec k sc _) => if low then some (i, .spec k sc []) else none
    | some (_, SEv.sampled src _) => if low then some (i, .sampled src 0) else none
    | some (_, SEv.evict w) => if low then some (i, .evict w) else none
    | some (_, SEv.flushDone k a) => if low then some (i, .flushDone k a) else none
    | some (_, SEv.offer k n) => if low then some (i, .offer k n) else none
    | _ => none

/-- The step shows only observations of the microarchitecture: a transient run or a sample of a party sharing the
    core. -/
def SEv.isMicro : SEv → Bool
  | .spec .. => true
  | .sampled .. => true
  | _ => false

/-- The value an environment step writes (zero for every other step). -/
def SEv.written : SEv → Nat
  | .outside _ _ v => v
  | _ => 0

/-- The domain of thread `k` at step `i`: the last domain it entered in the same start, or the starting domain
    of its context. -/
def STrace.domainAt (tr : STrace) (k i : Nat) : Option Nat :=
  ((List.range i).foldl (fun acc j => match tr[j]? with
    | some (_, SEv.crash) => none
    | _ => if tr.thread j = some k then (match tr.op img j with
        | some (.switchDomain d) => some d
        | _ => acc) else acc) none).orElse fun _ => (tr.ctx img i k).map img.decl.domain0

/-- Whether a party outside the image (an outside party or a device) is seen at `ℓ`: its label flows into `ℓ`. -/
def partyWithin (ℓ to : Nat) : Bool :=
  (img.decl.outside to || img.decl.device to) && img.decl.partyLabel to &&& ℓ == img.decl.partyLabel to

/-- The windows the host has open before step `i`, in the same start, onto parties within `ℓ`: base and size of
    each (the grants and revocations are system calls the host sees, `WindowOpen`). -/
def sharedView (ℓ : Nat) (tr : STrace) (i : Nat) : List (Nat × Nat) :=
  ((List.range i).foldl (fun (acc : List (Nat × Nat × Nat)) j => match tr[j]? with
    | some (_, SEv.crash) => []
    | some (_, SEv.call _ n args _ _) => match img.io.grants n args, img.io.revokes n args with
      | some (to, b, sz, _), _ => if partyWithin img ℓ to then (to, b, sz) :: acc else acc
      | none, some (to, b) => acc.filter fun p => !(p.1 == to && p.2.1 == b)
      | none, none => acc
    | _ => acc) []).map Prod.snd

/-- One observation, with its time. -/
inductive SObs where
  | out (ch q v : Nat) (bytes : List Nat) (time : Nat)
  | load (k a v time : Nat)
  | ask (q time : Nat)
  | give (to base size time : Nat)
  | store (a v time : Nat)
  | touch (addr time : Nat)
  | aluOp (a b time : Nat)
  | valOp (a b time : Nat)
  | branch (rip : Nat) (taken : Bool) (time : Nat)
  | divOp (a b time : Nat)
  /-- A system call was made with these arguments, its payload aside (entering the kernel is measurable, and the
      host's work follows the call and its arguments). -/
  | call (n : Nat) (args : List Nat) (time : Nat)
  /-- The host read the byte `a` holding `v` for a call: its footprint may follow the bytes it reads. -/
  | hostRead (a v time : Nat)
  /-- The host ended the program on a fault of a division. -/
  | trap (time : Nat)
  /-- The operands of a hash, whose time the host or the hardware may let follow its data on any processor. -/
  | hashOp (a b time : Nat)
  /-- A party outside the image within the observer's level read the byte `a` holding `v` (a device by DMA, the
      host from a mapped page): told apart from a load of a thread. -/
  | partyLoad (party a v time : Nat)
  /-- A party sharing the core sampled the word `v` (from the buffers of the core, or from memory or registers
      or registers and flags through the host's speculation): seen whatever the timing rows, since the party
      reads the value itself. -/
  | sampledVal (v time : Nat)
  deriving DecidableEq

/-- The observation of a record of `SInstr.micro`. -/
def SObs.ofMicro (time : Nat) : Nat × Nat × Nat → SObs
  | (0, a, _) => .touch a time
  | (1, a, b) => .divOp a b time
  | (2, a, b) => .aluOp a b time
  | (4, a, b) => .branch a (b == 1) time
  | (5, a, b) => .hashOp a b time
  | (_, a, b) => .valOp a b time

/-- Whether an observation is one of the microarchitecture (a timing channel), seen only with time. -/
def SObs.micro : SObs → Bool
  | .touch .. | .branch .. | .divOp .. | .aluOp .. | .valOp .. | .call .. | .hostRead .. | .hashOp ..
  | .sampledVal .. => true
  | _ => false

/-- An observation without its time. -/
def SObs.untimed : SObs → SObs
  | .out ch q v b _ => .out ch q v b 0
  | .load k a v _ => .load k a v 0
  | .ask q _ => .ask q 0
  | .give to b n _ => .give to b n 0
  | .store a v _ => .store a v 0
  | .touch l _ => .touch l 0
  | .aluOp a b _ => .aluOp a b 0
  | .valOp a b _ => .valOp a b 0
  | .branch r b _ => .branch r b 0
  | .divOp a b _ => .divOp a b 0
  | .call n a _ => .call n a 0
  | .hostRead a v _ => .hostRead a v 0
  | .sampledVal v _ => .sampledVal v 0
  | .trap _ => .trap 0
  | .hashOp a b _ => .hashOp a b 0
  | .partyLoad p a v _ => .partyLoad p a v 0

/-- What the observer at `ℓ` sees, each with its time (the number of thread steps before it): the outputs on channels
within `ℓ` (channel, question,
    payload and the memory sent with it; of a declared release the payload as zero, the memory sent always as it is),
    every question asked (whether a
    question is asked is seen at every level, as in A and B), the words read by threads whose current domain is of a
    level within `ℓ` (thread, address
    and the word as the thread reads it), every window the host opens to a party within `ℓ` (party, base and size: the
    party sees the region, as A and
    B show a handle handed to the observer, with the bytes the region holds when it opens), and every word stored into
    such an open window, by a
    thread, by a store of its buffer reaching memory or by the operating system answering a call (address and value: the
    party reads shared memory, as
    A and B show writes of cells the observer can read); and of every thread, whatever its domain, the addresses its
    instructions and its transient
    runs touch, the direction of its conditional jumps and the operands of its divisions, of its arithmetic and of its
    comparisons (the cache, the
    branch predictor and the execution units are shared, as A's timing cells are unless partitioned), every system call
    it makes with its arguments
    and the bytes the call reads, fills and stores (entering the kernel and its copies are measurable; the payload of an
    output under a contract whose
    path is blind, `SysIO.blind`, as zero, a declared release too only there, since a declared release is declassified
    to its channel, not to the
    host's footprint; of an input under any other contract also the answer and the bytes the host stores with it, as the
    host's work on an input may
    follow its value), and every byte a party within `ℓ` reads from memory. -/
def observations (hw : SHw) (ℓ : Nat) (tr : STrace) : List SObs :=
  (List.range tr.length).flatMap fun i =>
    let time := ((List.range i).filter fun m => (tr.thread m).isSome).length
    let seen : List SObs := match tr[i]? with
      | some (s, SEv.call k n args _ _) => match img.io.output n args, img.io.input n args with
        | some (ch, q, v), _ =>
          if ch &&& ℓ = ch then
            (if tr.op img i = some .released ∧ ∃ c, tr.ctx img i k = some c ∧ img.decl.release c ch = true then
              [.out ch q 0 (sentBytes img s k n args) time] else [.out ch q v (sentBytes img s k n args) time])
          else []
        | none, some q => [.ask q time]
        | none, none => []
      | some (s, SEv.exec k rip) => match s.threads k, img.code rip with
        | some t, some (.load _ o) =>
          match tr.domainAt img k i with
          | some d => if img.decl.level d &&& ℓ = img.decl.level d then
              [.load k (t.addr o) (read64 (t.view s.mem) (t.addr o)) time] else []
          | none => []
        | some t, some (.xchg o _) | some t, some (.cmpxchg o _) =>
          match tr.domainAt img k i with
          | some d => if img.decl.level d &&& ℓ = img.decl.level d then
              [.load k (t.addr o) (read64 s.mem (t.addr o)) time] else []
          | none => []
        | _, _ => []
      | _ => []
    let stored : List SObs := match tr.access img i with
      | some a =>
        if (a.writes && (sharedView img ℓ tr i).any fun p => decide (p.1 < a.addr + 8 ∧ a.addr < p.1 + p.2)) = true then
          [.store a.addr a.value time] else []
      | none => []
    let osStored : List SObs := match tr[i]? with
      | some (_, SEv.call _ _ _ _ ps) => ps.filterMap fun p =>
        if ((sharedView img ℓ tr i).any fun q => decide (q.1 < p.addr + p.bytes.length ∧ p.addr < q.1 + q.2)) = true
          then
          some (.store p.addr (p.bytes.foldr (fun b acc => b + 256 * acc) 0) time) else none
      | _ => []
    let given : List SObs := match tr[i]? with
      | some (s, SEv.call _ n args _ _) => match img.io.grants n args with
        | some (to, b, sz, _) => if partyWithin img ℓ to then
            .give to b sz time :: (List.range sz).map fun o => .store (b + o) (s.mem (b + o)) time else []
        | none => []
      | _ => []
    let drained : List SObs := match tr[i]? with
      | some (_, SEv.drain _ p) =>
        if ((sharedView img ℓ tr i).any fun q => decide (q.1 < p.addr + p.bytes.length ∧ p.addr < q.1 + q.2)) = true
          then
          [.store p.addr (p.bytes.foldr (fun b acc => b + 256 * acc) 0) time] else []
      | _ => []
    let micro : List SObs := match tr[i]? with
      | some (s, SEv.exec k rip) => match s.threads k, img.code rip with
        | some t, some ins => (ins.micro t s.mem).map (SObs.ofMicro time)
        | _, _ => []
      | some (_, SEv.flush _ a) => [.touch a time]
      | some (_, SEv.spec _ _ obs) => obs.map (SObs.ofMicro time)
      | some (_, SEv.sampled _ v) => [.sampledVal v time]
      | some (s, SEv.call k n args r ps) =>
        .call n (((List.range args.length).filterMap fun j =>
            if img.io.blind = true ∧ img.io.payloadArg n = some j then some 0
            else args[j]?) ++
          (if (img.io.input n args).isSome = true ∧ img.io.blind = false then r :: ps.flatMap (·.bytes) else []) ++
          (if img.io.blind = true then [] else
            (s.threads k).elim [] fun t => [t.reg .rcx, t.reg .rbx, t.reg .rsp, t.reg .rbp, t.reg .r11, t.reg .r12,
              t.reg .r13, t.reg .r14, t.reg .r15, hw.rflags t.flags, if t.flags.zf then 1 else 0,
              if t.flags.cf then 1 else 0, if t.flags.lt then 1 else 0]))
          time ::
          ((img.io.reads n args).toList.flatMap fun r => (List.range r.2).map fun o => .touch (r.1 + o) time) ++
          ((img.io.reads n args).toList.flatMap fun r => (List.range r.2).map fun o =>
            .hostRead (r.1 + o) ((s.threads k).elim 0 fun t => t.view s.mem (r.1 + o)) time) ++
          ((img.io.fills n args).toList.flatMap fun r => (List.range r.2).map fun o => .touch (r.1 + o) time) ++
          ps.map fun p => .touch p.addr time
      | _ => []
    let outRead : List SObs := match tr[i]? with
      | some (s, SEv.outsideRead party a) =>
        .touch a time :: if partyWithin img ℓ party then [.partyLoad party a (s.mem a) time] else []
      | some (_, SEv.outside _ a _) => [.touch a time]
      | some (_, SEv.trap _) => [.trap time]
      | _ => []
    seen ++ stored ++ osStored ++ given ++ drained ++ micro ++ outRead

/-- What the observer at `ℓ` sees on the hardware `hw`: the operands of arithmetic and comparisons and the words memory
accesses move, except where
    the hardware's time is independent of its data (`SHw.doit`), its clock frequency is fixed (`SHw.fixedFreq`) and no
    prefetcher follows values
    (`SHw.valPrefetch`), and no co-resident party samples the buffers (`SHw.sampling`); the bytes the host reads always
    appear. Data-independent
    cycles alone hide neither a frequency channel nor value-following prefetch. -/
def observe (hw : SHw) (ℓ : Nat) (tr : STrace) : List SObs :=
  (observations img hw ℓ tr).filter fun o =>
    !(hw.doit && !hw.sampling && hw.fixedFreq && !hw.valPrefetch &&
      match o with | .aluOp .. | .valOp .. => true | _ => false)

/-- The arguments of call `n` as a host with a blind output path answers from them: the payload of an output
    as zero. -/
def hostArgs (n : Nat) (args : List Nat) : List Nat :=
  if img.io.blind = true ∧ (img.io.output n args).isSome = true then
    args.mapIdx fun j a => if img.io.payloadArg n = some j then 0 else a
  else args

/-- The answers the host gives to calls that bring no input, in order, each with what the host may answer
    from: the call, its arguments (an output's payload aside, where the output path is blind) and the bytes
    it reads. -/
def hostAnswers (tr : STrace) : List ((Nat × List Nat × List Nat) × Nat × List Pending) :=
  tr.filterMap fun p => match p.2 with
    | .call k n args r ps => if (img.io.input n args).isNone then
        some ((n, hostArgs img n args, match img.io.reads n args, p.1.threads k with
          | some (a, len), some t => (List.range len).map fun o => t.view p.1.mem (a + o)
          | _, _ => []), r, ps) else none
    | _ => none

/-- A run that stands for another takes the host's free choices as they were: where the two runs make the
    same call with the same arguments reading the same bytes, at the same place among the calls that bring
    no input, the host answers it the same; a call that differs may be answered differently. -/
def SameHostChoices (tr tr' : STrace) : Prop :=
  ∀ (i : Nat) (a b : (Nat × List Nat × List Nat) × Nat × List Pending), (hostAnswers img tr')[i]? = some a →
    (hostAnswers img tr)[i]? = some b → a.1 = b.1 → a.2 = b.2

/-- Noninterference on S at `ℓ`: every run has a run with the same answers within `ℓ`, every other answer
    zero (with the bytes stored with it), the same writes of parties within `ℓ`, crashes, faults and glitches,
    every other party's write zero, and the same observations (with `timed`, at the same times and under the
    same schedule); the host's free choices are taken as they were (`SameHostChoices`). -/
def Secure (os : Os) (hw : SHw) (ℓ : Nat) (timed : Bool) : Prop :=
  ∀ tr, Runs img os hw tr → ∃ tr', Runs img os hw tr' ∧ SameHostChoices img tr tr' ∧
    (∀ p ∈ inputs img false ℓ tr', p.2.1 = 0 ∧
    ∀ w ∈ p.2.2, ∀ b ∈ w.bytes, b = 0) ∧
    inputs img true ℓ tr' = inputs img true ℓ tr ∧ (∀ p ∈ envIn img false ℓ tr', p.2.written = 0) ∧
    (if timed then envIn img true ℓ tr' = envIn img true ℓ tr
     else ((envIn img true ℓ tr').filter (! ·.2.isMicro)).map Prod.snd =
       ((envIn img true ℓ tr).filter (! ·.2.isMicro)).map Prod.snd) ∧
    (timed = true → tr'.map (fun p => p.2.thread) = tr.map (fun p => p.2.thread)) ∧
    (if timed then observe img hw ℓ tr' = observe img hw ℓ tr
     else ((observations img hw ℓ tr').filter (! ·.micro)).map SObs.untimed =
        ((observations img hw ℓ tr).filter (! ·.micro)).map SObs.untimed)

/-- The start the step `i` belongs to: the number of crashes before it. -/
def STrace.startOf (tr : STrace) (i : Nat) : Nat :=
  ((List.range i).filter fun m => match tr[m]? with
    | some (_, SEv.crash) => true
    | _ => false).length

/-- The first step of the start of step `i`: the step after the last crash before it, or `0`. -/
def STrace.startBegin (tr : STrace) (i : Nat) : Nat :=
  (List.range i).foldl (fun b m => match tr[m]? with
    | some (_, SEv.crash) => m + 1
    | _ => b) 0

/-- The byte at `x`, as memory holds it before the step `i`, came into the start from outside it: it was left
    by an earlier start in the durable region and not written since (every other byte of a new start reads
    zero), or a fault or a party outside the image set it last. -/
def STrace.ByteFromOutside (tr : STrace) (i x : Nat) : Prop :=
  (0 < tr.startBegin i ∧ InDurable img x ∧ ∀ m, tr.startBegin i ≤ m → m < i → ¬ tr.WritesMem img m x) ∨
  ∃ m s e, tr.startBegin i ≤ m ∧ m < i ∧ tr[m]? = some (s, e) ∧
    ((∃ v, e = SEv.fault x v) ∨ ∃ p v, e = SEv.outside p x v) ∧
    ∀ m', m < m' → m' < i → ¬ tr.WritesMem img m' x

/-- One step of a context as its behaviour records it: a system call with its number, arguments, answer and
    the memory it sends (so an output is recorded with its channel, question, payload and bytes); a load with
    its address and the word it reads; any other instruction with its marked operation only. -/
def stepRecord (tr : STrace) (i : Nat) : Option (Option SOpV × Nat × List Nat × Nat × List Nat) :=
  match tr[i]? with
  | some (s, SEv.call k n args r _) =>
    some (tr.op img i, n, args, if img.io.spawns n = true then 0 else r, sentBytes img s k n args)
  | some (s, SEv.exec k' rip) => match s.threads k', img.code rip with
    | some t, some (.load _ o) => some (tr.op img i, t.addr o, [], read64 (t.view s.mem) (t.addr o), [])
    | some t, some (.xchg o _) | some t, some (.cmpxchg o _) =>
      some (tr.op img i, t.addr o, [], read64 s.mem (t.addr o), [])
    | _, _ => some (tr.op img i, 0, [], 0, [])
  | _ => none

/-- What context `c` does, in order: its marked operations, system calls (outputs with what they send) and
    loaded words. -/
def behaviour (tr : STrace) (c : Nat) : List (Option SOpV × Nat × List Nat × Nat × List Nat) :=
  (List.range tr.length).filterMap fun i => match tr.thread i with
    | some k => if tr.ctx img i k = some c then stepRecord img tr i else none
    | none => none

/-- The address `a` lies in a range a successful mapping call of the start `n` mapped in `tr`. -/
def mappedAddr (tr : STrace) (n a : Nat) : Bool :=
  (List.range tr.length).any fun j => tr.startOf j == n && match tr[j]? with
    | some (st, SEv.call kk m args r pps) => match img.io.maps m args r with
      | some (b, len) => decide (b ≤ a ∧ a < b + len)
      | none => false
    | some other => false
    | none => false

/-- The ranges a successful mapping call of the start `n` mapped in `tr`, in order. -/
def mappedRanges (tr : STrace) (n : Nat) : List (Nat × Nat) :=
  (List.range tr.length).filterMap fun j => if tr.startOf j = n then match tr[j]? with
    | some (_, SEv.call _ m args r _) => img.io.maps m args r
    | _ => none
    else none

/-- `θ` renames the addresses of `tr₁` to those of `tr₂` as a range translation of the mapped ranges
    of the start `n`: corresponding ranges have equal length, `θ (b + k) = b' + k` inside them (and
    `θ b = b'` at the base of a length-`0` range), and `θ` is the identity outside them. -/
def RangeRenaming (tr₁ tr₂ : STrace) (n : Nat) (θ : Nat → Nat) : Prop :=
  Function.Injective θ ∧
  (mappedRanges img tr₁ n).length = (mappedRanges img tr₂ n).length ∧
  (∀ (i b len b' len' : Nat), (mappedRanges img tr₁ n)[i]? = some (b, len) →
    (mappedRanges img tr₂ n)[i]? = some (b', len') → len = len' ∧ θ b = b' ∧
      ∀ k : Nat, k < len → θ (b + k) = b' + k) ∧
  ∀ a : Nat, (∀ (b len : Nat), (b, len) ∈ mappedRanges img tr₁ n →
      ¬ (b ≤ a ∧ a < b + len) ∧ ¬ (len = 0 ∧ a = b)) → θ a = a

open Classical in
/-- What context `c` does in the start `n`, under the determinism renaming `θ`: load addresses and call
    arguments lying in a mapped range are renamed (the payload argument of an output stays); a mapping
    answer is the renamed base on success, `0` on failure; every other answer, loaded and sent word stays. -/
noncomputable def behaviourIn (θ : Nat → Nat) (tr : STrace) (c n : Nat) :
    List (Option SOpV × Nat × List Nat × Nat × List Nat) :=
  (List.range tr.length).filterMap fun i => if tr.startOf i = n then match tr.thread i with
    | some k => if tr.ctx img i k = some c then match tr[i]? with
      | some (s, SEv.call kk m args r pps) => some (tr.op img i, m,
          args.mapIdx fun j a => if (img.io.output m args).isSome ∧ img.io.payloadArg m = some j then a
            else if mappedAddr img tr n a then θ a else a,
          if img.io.spawns m = true then 0 else if img.io.mapsKind m args then
            match img.io.maps m args r with | some _ => θ r + 1 | none => 0
          else r,
          sentBytes img s k m args)
      | some (s, SEv.exec k' rip) => match s.threads k', img.code rip with
        | some t, some (.load _ o) =>
          some (tr.op img i, θ (t.addr o), [], read64 (t.view s.mem) (t.addr o), [])
        | some t, some (.xchg o _) | some t, some (.cmpxchg o _) =>
          some (tr.op img i, θ (t.addr o), [], read64 s.mem (t.addr o), [])
        | tOpt, insOpt => some (tr.op img i, 0, [], 0, [])
      | some other => none
      | none => none
      else none
    | none => none
    else none

open Classical in
/-- What context `c` is told in the start `n` under `θ`: call answers and the operating system's stores
    (addresses renamed), and words loaded with a byte from outside the start (address renamed, word as
    read). A mapping call that brings no input tells whether it succeeded (`1`) or failed (`0`): the host chooses
    that, so it is input; its base is no input. -/
noncomputable def toldIn (θ : Nat → Nat) (tr : STrace) (c n : Nat) :
    List (Nat × List Nat × Nat × List Pending) :=
  (List.range tr.length).filterMap fun i => if tr.startOf i = n then match tr[i]? with
    | some (s, SEv.call k m args r ps) =>
      if (s.threads k).bind (fun t => img.decl.ctxOf t.entry) = some c then
        some (0, [], if img.io.spawns m = true then 0
          else if (img.io.input m args).isNone ∧ img.io.mapsKind m args then
            (if (img.io.maps m args r).isSome then 1 else 0) else r,
          ps.map fun p => ⟨θ p.addr, p.bytes⟩) else none
    | some (s, SEv.exec k rip) => match s.threads k, img.code rip with
      | some t, some (.load _ o) =>
        if img.decl.ctxOf t.entry = some c ∧ ∃ x, t.addr o ≤ x ∧ x < t.addr o + 8 ∧
            (∀ p ∈ t.buf, ¬ (p.addr ≤ x ∧ x < p.addr + p.bytes.length)) ∧ tr.ByteFromOutside img i x
        then some (θ (t.addr o), [], read64 (t.view s.mem) (t.addr o), []) else none
      | some t, some (.xchg o _) | some t, some (.cmpxchg o _) =>
        if img.decl.ctxOf t.entry = some c ∧ ∃ x, t.addr o ≤ x ∧ x < t.addr o + 8 ∧ tr.ByteFromOutside img i x
        then some (θ (t.addr o), [], read64 s.mem (t.addr o), []) else none
      | _, _ => none
    | _ => none
    else none

/-- The run ends in the start `n` with every thread done: at its last step no thread runs. -/
def STrace.DoneIn (tr : STrace) (n : Nat) : Prop :=
  tr.startOf (tr.length - 1) = n ∧ ∀ s e, tr.getLast? = some (s, e) → ∀ k t, s.threads k = some t → t.done = true

/-- Under the range renaming `θ` of the addresses of `tr₁`, the telling in the start `n` of both runs
    agrees as far as both go. -/
def ToldAgree (tr₁ tr₂ : STrace) (n : Nat) (θ : Nat → Nat) : Prop :=
  RangeRenaming img tr₁ tr₂ n θ ∧ ∀ c', toldIn img θ tr₁ c' n <+: toldIn img (fun a => a) tr₂ c' n ∨
    toldIn img (fun a => a) tr₂ c' n <+: toldIn img θ tr₁ c' n

/-- Determinism on S: when some range renaming of a start's addresses makes the telling agree, some
    such renaming also makes every context do the same in that start (a prefix of the other until one
    stops; the same when both end the start with every thread done). A requested mapping's success,
    failure and size are behaviour; the base the host chose is neither told nor behaviour as a number. -/
def Deterministic (os : Os) (hw : SHw) : Prop :=
  img.decl.deterministic = true → hw.cpuFaults = false → ∀ tr₁ tr₂, Runs img os hw tr₁ → Runs img os hw tr₂ →
    ∀ n, (∃ θ, ToldAgree img tr₁ tr₂ n θ) → ∃ θ, ToldAgree img tr₁ tr₂ n θ ∧
      (∀ c, behaviourIn img θ tr₁ c n <+: behaviourIn img (fun a => a) tr₂ c n ∨
        behaviourIn img (fun a => a) tr₂ c n <+: behaviourIn img θ tr₁ c n) ∧
      ((∀ c', toldIn img θ tr₁ c' n = toldIn img (fun a => a) tr₂ c' n) → tr₁.DoneIn n → tr₂.DoneIn n →
        ∀ c, behaviourIn img θ tr₁ c n = behaviourIn img (fun a => a) tr₂ c n)

/-- The steps of the environment and the hardware along a run, in order: writes of outside parties, crashes,
    faults of memory and faults of the processor; a run that stands for another takes the same ones, so it
    cannot invent a fault or a write to reach what it must show. -/
def envSeq (tr : STrace) : List SEv :=
  tr.filterMap fun p => match p.2 with
    | .outside .. | .crash | .fault .. | .glitch .. => some p.2
    | _ => none

/-- A sequentially consistent run: every store reaches memory in the step right after it, as the only store its
    thread buffers, and the stores the host makes for a call reach memory in the steps right after the call. -/
def SCRun (tr : STrace) : Prop :=
  (∀ i (s : SState) k rip o r, tr[i]? = some (s, SEv.exec k rip) → img.code rip = some (.store o r) →
    i + 1 < tr.length → ∃ s' p t, tr[i + 1]? = some (s', SEv.drain k p) ∧ s'.threads k = some t ∧ t.buf = [p]) ∧
  ∀ i (s : SState) k n args r ps m, tr[i]? = some (s, SEv.call k n args r ps) → m < ps.length →
    i + 1 + m < tr.length → ∃ s' p, tr[i + 1 + m]? = some (s', SEv.drain k p)

/-- Sequential consistency on S: every run of the code in which no plain store marked atomic executes (atomic
    stores are locked) has a sequentially consistent run in which every context behaves the same, taking the
    same environment and hardware steps (`envSeq`). -/
def SeqConsistent (os : Os) (hw : SHw) : Prop :=
  ∀ tr, Runs img os hw tr →
    (∀ (i : Nat) (s : SState) k rip o r, tr[i]? = some (s, SEv.exec k rip) → img.code rip = some (.store o r) →
      img.ann rip ≠ some .atomic) →
    ∃ tr', Runs img os hw tr' ∧ SCRun img tr' ∧ envSeq tr' = envSeq tr ∧ ∀ c, behaviour img tr' c = behaviour img tr c

/-- Portability on S: the code behaves alike on every x86-64 processor whatever its store-buffer depth and whatever it
leaves free (undefined flags,
    `rcx` and `r11` after a syscall, `hash` and `mac`, its timing and transient behaviour): every run on `hw` has a run
    on every hardware with the
    same `hash`, `mac`, keys, crashes, memory and processor faults, confinement and page size, taking the same
    environment and hardware steps
    (`envSeq`), in which every context behaves the same. -/
def Portable (os : Os) (hw : SHw) : Prop :=
  ∀ hw' tr, hw'.hash = hw.hash → hw'.mac = hw.mac → hw'.keyOf = hw.keyOf → hw'.crashes = hw.crashes → hw'.faults =
    hw.faults → hw'.cpuFaults = hw.cpuFaults →
    hw'.confined = hw.confined → hw'.pageBytes = hw.pageBytes →
    Runs img os hw tr → ∃ tr', Runs img os hw' tr' ∧ envSeq tr' = envSeq tr ∧ ∀ c, behaviour img tr' c = behaviour img
      tr c

end

end Gabbro.Core.S
