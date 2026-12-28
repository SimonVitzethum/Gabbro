module

public import Core.Trusted.Platform.S.Legs2
public import Core.Trusted.Ideal

/- The statements about S that compare runs or follow a run without end, on S's trace alone: noninterference
  (without and with time), determinism, sequential consistency, portability, progress under a fair
  scheduler, and refinement of the ideal run built from S. -/

@[expose] public section

namespace Gabbro.Core.S

/-- The thread whose instruction, system call or flush an event is. A `stopNow` is no thread's
    instruction: it is attributed here to its victim (the thread it stands still), because this
    attribution is who may step (`Enabled`, fairness and step counting: the scheduler owes the
    `stopNow` to the victim, so a pending stop cannot be postponed for ever). `STrace.thread`, which is
    program order, attributes it to nobody. -/
def SEv.thread : SEv → Option Nat
  | .exec k _ => some k
  | .call k .. => some k
  | .flush k _ => some k
  | .trap k => some k
  | .wait k => some k
  | .stopNow j _ => some j
  | .miss k => some k
  | _ => none

/-- The runs of an image from its start under `os` and `hw`, along which the outside writes only through
    the windows it was given (`OutsideKeeps`); fresh mappings are the machine's (`SStep.call`). -/
def Runs (img : SImage) (os : Os) (hw : SHw) (tr : STrace) : Prop :=
  (∃ s, SRun img os hw (SState.start os) tr s) ∧ OutsideKeeps tr img hw hw.confined

/-- The words (eight bytes) the faults of a trace hit, each counted once, as A and B count them. -/
def faultsIn (tr : STrace) : Nat :=
  (tr.filterMap fun p => match p.2 with | .fault a _ => some (a / 8) | _ => none).eraseDups.length
/-- The memory faults of a trace stay within the envelope the text declares, as `Goal.WithinEnvelope` over A. -/
def InEnvelope (img : SImage) (tr : STrace) : Prop := ∀ k pt, img.decl.faults = some (k, pt) → faultsIn tr ≤ k
/-- The runs within the declared envelope. Every leg on what a run does binds on these: past the envelope the copies
    that mask a fault are wrong together, so an address, a lock or a loop count read from memory is anything. -/
def RunsWithin (img : SImage) (os : Os) (hw : SHw) (tr : STrace) : Prop := Runs img os hw tr ∧ InEnvelope img tr
section
variable (img : SImage)

/-- The answers received whose declared label is within `ℓ` (low) or not (high): question, value and the
    stores the operating system made with it, in order. A signal that ends the wait (`intr`) is known at every level,
    whatever was asked: it carries no answer, and whether an answer came is public (`envIn`). -/
def inputs (low : Bool) (ℓ : Nat) (tr : STrace) : List (Nat × Nat × List Pending) :=
  (List.range tr.length).filterMap fun i => match tr[i]? with
    | some (_, SEv.call _ n args r ps) => match img.io.input n args with
      | some q => if decide (img.decl.qlabel q &&& ℓ = img.decl.qlabel q) = low then some (q, r, ps) else none
      | none => none
    | some (s, SEv.intr k) => match s.threads k with
      | some t => match img.io.input (t.reg .rax) t.args with
        | some q => if low then some (q, wordMod - 4, []) else none
        | none => none
      | none => none
    | _ => none

/-- The results of the revealed comparisons, each with its thread, in order: inputs every observer may know. -/
noncomputable def tolds (tr : STrace) : List (Nat × Option Nat) :=
  (List.range tr.length).filterMap fun i => (tr.reveals img i).map fun r =>
    (r.2.1, (tr[i + 1]?.bind (·.1.threads r.2.1)).map (·.reg r.2.2 % 256))

/-- The environment steps of a run the observer at `ℓ` may know (`low`) or not: the writes of the parties
    outside the image within `ℓ` (`low`) or not, and, as known, every crash, fault, glitch, transient run (of
    its thread, script blanked), sample source (value blanked), eviction, flush completion, signal (`intr`) and look
    that finds no answer (`miss`): whether an answer came is public, at every level and for every question, as on A and
    B. -/
def envIn (low : Bool) (ℓ : Nat) (tr : STrace) : List (Nat × SEv) :=
  (List.range tr.length).filterMap fun i => match tr[i]? with
    | some (_, SEv.outside to a v) =>
      if decide (img.decl.partyLabel to &&& ℓ = img.decl.partyLabel to) = low then some (i, .outside to a v) else none
    | some (_, SEv.crash) => if low then some (i, .crash) else none
    | some (_, SEv.crashWarm) => if low then some (i, .crashWarm) else none
    | some (_, SEv.fault a v) => if low then some (i, .fault a v) else none
    | some (_, SEv.glitch k r v) => if low then some (i, .glitch k r v) else none
    | some (_, SEv.glitchPc k r v npc fl) => if low then some (i, .glitchPc k r v npc fl) else none
    | some (_, SEv.spec k sc _) => if low then some (i, .spec k sc []) else none
    | some (_, SEv.sampled src _) => if low then some (i, .sampled src 0) else none
    | some (_, SEv.undRegRead k r _) => if low then some (i, .undRegRead k r 0) else none
    | some (_, SEv.undFlagsRead k _) => if low then some (i, .undFlagsRead k 0) else none
    | some (_, SEv.undFlagsSet k v) => if low then some (i, .undFlagsSet k v) else none
    | some (_, SEv.evict w) => if low then some (i, .evict w) else none
    | some (_, SEv.flushDone k a) => if low then some (i, .flushDone k a) else none
    | some (_, SEv.evictTorn w mask) => if low then some (i, .evictTorn w mask) else none
    | some (_, SEv.flushTorn k a mask) => if low then some (i, .flushTorn k a mask) else none
    | some (_, SEv.offer k n) => if low then some (i, .offer k n) else none
    | some (_, SEv.intr k) => if low then some (i, .intr k) else none
    | some (_, SEv.miss k) => if low then some (i, .miss k) else none
    | _ => none

/-- The step shows only microarchitectural observations: a transient run or a sample of a party sharing the core. -/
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
    | some (_, SEv.crashWarm) => none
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
  /-- A physical trace saw thread `k` at `rip` go to `nxt` (row 26), at level zero: the full
    next address, as A and B observe it (`physObsCF`), not only the direction. -/
  | physCF (k rip nxt time : Nat)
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
  | .sampledVal .. | .physCF .. => true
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
  | .physCF k r n _ => .physCF k r n 0
  | .trap _ => .trap 0
  | .hashOp a b _ => .hashOp a b 0
  | .partyLoad p a v _ => .partyLoad p a v 0

/-- What the observer at `ℓ` sees, each with its time (the number of thread steps before it): the outputs on channels
    within `ℓ` (channel, question, payload and the memory sent with it; of a declared release the payload as zero, the
    memory sent always as it is), every question asked (whether a question is asked is seen at every level, as in A and
    B), the words read by threads whose current domain is of a level within `ℓ` (thread, address and the word as the
    thread reads it), every window the host opens to a party within `ℓ` (party, base and size: the party sees the
    region, as A and B show a handle handed to the observer, with the bytes the region holds when it opens), and every
    word stored into such an open window, by a thread, by a store of its buffer reaching memory or by the operating
    system answering a call (address and value: the party reads shared memory, as A and B show writes of cells the
    observer can read); and of every thread, whatever its domain, the addresses its instructions and its transient runs
    touch, the direction of its conditional jumps and the operands of its divisions, of its arithmetic and of its
    comparisons (the cache, the branch predictor and the execution units are shared, as A's timing cells are unless
    partitioned), every system call it makes with its arguments and the bytes the call reads, fills and stores (entering
    the kernel and its copies are measurable; the payload of an output under a contract whose path is blind,
    `SysIO.blind`, as zero, a declared release too only there, since a declared release is declassified to its channel,
    not to the host's footprint; of an input under any other contract also the answer and the bytes the host stores with
    it, as the host's work on an input may follow its value), and every byte a party within `ℓ` reads from memory. -/
def observations (hw : SHw) (ℓ : Nat) (tr : STrace) : List SObs :=
  (List.range tr.length).flatMap fun i =>
    let time := ((List.range i).filter fun m => (tr[m]?.bind (·.2.thread)).isSome || (tr.thread m).isSome).length
    let seen : List SObs := match tr[i]? with
      | some (s, SEv.call k n args _ _) => match img.io.output n args, img.io.input n args with
        | some (ch, q, v), _ =>
          if img.decl.channelLevel ch &&& ℓ = img.decl.channelLevel ch then
            (if tr.op img i = some .released ∧ ∃ c, tr.ctx img i k = some c ∧ img.decl.release c ch = true then
              [.out ch q 0 (sentBytes img s k n args) time] else [.out ch q v (sentBytes img s k n args) time])
          else []
        | none, some q => [.ask q time]
        | none, none => []
      | some (s, SEv.miss k) => (((s.threads k).bind fun t => img.io.input (t.reg .rax) t.args).map
          fun q => .ask q time).toList
      | some (s, SEv.exec k rip) => match s.threads k, img.code rip with
        | some t, some (.load _ o) =>
          match tr.domainAt img k i with
          | some d => if img.decl.level d &&& ℓ = img.decl.level d then
              [.load k (t.addr o) (read64 (t.view s.mem) (t.addr o)) time] else []
          | none => []
        | some t, some (.locked _ o _) =>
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
      | some (s, SEv.intr k) | some (s, SEv.miss k) => (s.threads k).elim [] fun t =>
          [.call (t.reg .rax) (((List.range t.args.length).filterMap fun j =>
              if img.io.blind = true ∧ img.io.payloadArg (t.reg .rax) = some j then some 0
              else t.args[j]?) ++
            (if (img.io.input (t.reg .rax) t.args).isSome = true ∧ img.io.blind = false
              then [wordMod - 4] else []) ++
            (if img.io.blind = true then [] else
              [t.reg .rcx, t.reg .rbx, t.reg .rsp, t.reg .rbp, t.reg .r11, t.reg .r12,
                t.reg .r13, t.reg .r14, t.reg .r15, hw.rflags t.flags, if t.flags.zf then 1 else 0,
                if t.flags.cf then 1 else 0, if t.flags.sf != t.flags.ov then 1 else 0]))
            time]
      | some (_, SEv.spec _ _ obs) => obs.map (SObs.ofMicro time)
      | some (_, SEv.sampled _ v) => [.sampledVal v time]
      | some (_, SEv.undRegRead _ _ v) => [.sampledVal v time]
      | some (_, SEv.undFlagsRead _ v) => [.sampledVal v time]
      | some (_, SEv.physObsCF k rip nxt) => if ℓ = 0 then [.physCF k rip nxt time] else []
      | some (s, SEv.call k n args r ps) =>
        .call n (((List.range args.length).filterMap fun j =>
            if img.io.blind = true ∧ img.io.payloadArg n = some j then some 0
            else args[j]?) ++
          (if (img.io.input n args).isSome = true ∧ img.io.blind = false then r :: ps.flatMap (·.bytes) else []) ++
          (if img.io.blind = true then [] else
            (s.threads k).elim [] fun t => [t.reg .rcx, t.reg .rbx, t.reg .rsp, t.reg .rbp, t.reg .r11, t.reg .r12,
              t.reg .r13, t.reg .r14, t.reg .r15, hw.rflags t.flags, if t.flags.zf then 1 else 0,
              if t.flags.cf then 1 else 0, if t.flags.sf != t.flags.ov then 1 else 0]))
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
    accesses move, except where no co-resident party samples the buffers (`SHw.sampling`) and either the text names the
    channel through the time of its operands open (`SDecl.openTiming`) or the hardware's time is independent of its data
    (`SHw.doit`), its clock frequency is fixed (`SHw.fixedFreq`) or the text names that channel open
    (`SDecl.openFrequency`), and no prefetcher follows values (`SHw.valPrefetch`); the bytes the host reads always
    appear. -/
def observe (hw : SHw) (ℓ : Nat) (tr : STrace) : List SObs :=
  (observations img hw ℓ tr).filter fun o =>
    !(!hw.sampling && (img.decl.openTiming ||
        hw.doit && (hw.fixedFreq || img.decl.openFrequency) && !hw.valPrefetch) &&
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

/-- The history `hist` with the answers of `first` to the questions outside `ℓ`, where the same call stands in both at
    the same place. -/
def held (ℓ : Nat) (first hist : HostHist) : HostHist :=
  hist.mapIdx fun i e => match img.io.input e.2.1 e.2.2.1, first[i]? with
    | some q, some f => if img.decl.qlabel q &&& ℓ ≠ img.decl.qlabel q ∧ (f.1, f.2.1, f.2.2.1) = (e.1, e.2.1, e.2.2.1)
        then f else e
    | _, _ => e

/-- The host `os` as it goes on from the answers it gave in `first`. A host knows what it answered, and what it does
    with that is no act of the program: the two runs of `Secure` differ in the secrets the program is given, not in
    what the host knows. -/
def holding (os : Os) (ℓ : Nat) (first : HostHist) : Os :=
  { os with answer := fun hist => os.answer (held img ℓ first hist)
            spawn := fun hist => os.spawn (held img ℓ first hist) }

/-- Noninterference on S at `ℓ`: every run has a run with the same answers within `ℓ`, every other answer
    zero (with the bytes stored with it), the same writes of parties within `ℓ`, crashes, faults and glitches,
    every other party's write zero, and the same observations (with `timed`, at the same times and under the
    same schedule); the host's free choices are taken as they were (`SameHostChoices`), from the answers it gave
    in the first run (`holding`). The secret-free run takes the
    results of revealed comparisons as inputs (`freeTold`), the same ones: the observer learns nothing but them. -/
def Secure (os : Os) (hw : SHw) (ℓ : Nat) (timed : Bool) : Prop :=
  ∀ tr, Runs img os hw tr → ∃ tr',
    Runs img (holding img os ℓ (tr.getLast?.elim [] (·.1.hist))) { hw with freeTold := img.reveals } tr' ∧
    SameHostChoices img tr tr' ∧ tolds img tr' = tolds img tr ∧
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

end

end Gabbro.Core.S
