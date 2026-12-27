module

public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Machine
public import Core.Trusted.Properties

/-
  The behaviour of an execution as each context sees it (its events in program order, without indices or
  durations), and the legs comparing behaviours: sequential consistency, sameness on every target, determinism.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An event without the indices of other events it names and without its duration. -/
def Ev.untimed : Ev → Ev
  | .alloc c b s g o l k p _ ly shp => .alloc c b s g o l k p 0 ly shp
  | .allocFresh c b s g o l k p _ ly shp w => .allocFresh c b s g o l k p 0 ly shp w
  | .allocFail c s l k p _ ly ex o shp => .allocFail c s l k p 0 ly ex o shp
  | .free c h _ shp => .free c h 0 shp
  | .access h e _ _ => .access h { e with rf := none, base := none } none 0
  | .send c m ch r _ => .send c m ch r none
  | .grant c d h _ shp => .grant c d h none shp
  | .crypto c k n p _ _ _ => .crypto c k n p none 0 none
  | .ctEq c a b _ _ _ told => .ctEq c a b 0 none none told
  | .tick c _ rd => .tick c 0 rd
  | .spec c pc n _ _ sc ds => .spec c pc n 0 0 sc ds
  | e => e

/-- The event changes only the timing of the hardware: the touch of an instruction, a transient run, a
    touch of the outside. It is no part of what a context does. -/
def Ev.timing : Ev → Bool
  | .touch .. => true
  | .spec .. => true
  | .noise .. => true
  | .writeBack .. => true
  | .drainDev .. => true
  | .drainDevTo .. => true
  | _ => false

/-- `es`: program-order events of context `c` in `x` except crashes and timing events, each read through `f`. -/
def Execution.ThreadIs (x : Execution) (f : Ev → Ev) (c : Ctx) (es : List Ev) : Prop :=
  ∃ is : List Nat, is.Pairwise x.po ∧
    (∀ i, i ∈ is ↔ ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) ∧
    is.map (fun i => (x.event i).map f) = es.map some

/-- Every context does the same in `x` and in `y`, read through `f`. -/
def SameThreads (f : Ev → Ev) (x y : Execution) : Prop :=
  ∀ c es, x.ThreadIs f c es ↔ y.ThreadIs f c es

/-- The thread of `c` in `x`, with a crash as a marker of its epoch (touches excluded, as in `ThreadIs`). -/
def Execution.ThreadIsC (x : Execution) (f : Ev → Ev) (c : Ctx) (es : List Ev) : Prop :=
  ∃ is : List Nat, is.Pairwise (· < ·) ∧
    (∀ i, i ∈ is ↔ ∃ e, x.event i = some e ∧ e.timing = false ∧
      (e = .crash ∨ e = .crashWarm ∨ (e.ctx = c ∧ e.ofHw = false))) ∧
    is.map (fun i => (x.event i).map f) = es.map some

/-- `e` is a non-reading tick: the timing of an instruction that reads no answer. -/
def Ev.quietTick : Ev → Bool
  | .tick _ _ false => true
  | _ => false

/-- Every context that is no outside party does the same in `x` and `y` (a context of a device runs the text's code
    and counts): their threads agree with non-reading ticks dropped; every effect, answer, reading tick and crash
    stays in its order. An outside party is hardware of its own, whose order towards itself the program does not
    claim; what the program's contexts read of it they read in both. -/
def SameThreadsComm (outside : Ctx → Bool) (x y : Execution) : Prop :=
  ∀ c es es', outside c = false → x.ThreadIsC Ev.untimed c es → y.ThreadIsC Ev.untimed c es' →
    es.filter (fun e => !e.quietTick) = es'.filter (fun e => !e.quietTick)

/-- An instruction accesses memory plainly or sequentially consistently, and is no fence. -/
def Instr.scOnly : Instr → Bool
  | .load _ _ _ o _ _ => o == .na || o == .sc
  | .store _ _ _ o _ _ _ => o == .na || o == .sc
  | .rmw _ _ _ _ _ o _ _ => o == .sc
  | .fence .. => false
  | _ => true

/-- Every atomic of the code is seq. consistent, and there is no fence; unbounded, as a device program's relaxed
    store can be read stale by a program context. -/
def Code.ScOnly (code : Code) : Prop :=
  ∀ pc i, code.instr pc = some i → Instr.scOnly i = true

/-- No outside party writes memory in the execution. Relaxed writes of an outside party (a device writing by DMA)
    may be seen in different orders on hardware that is not multi-copy atomic, so SC is claimed only without them. -/
def Execution.NoOutsideWrites (x : Execution) (outside : Ctx → Bool) : Prop :=
  ∀ i h e a d, x.event i = some (.access h e a d) → e.kind.writes = true → outside e.ctx = false

/-- The code reads no clock, so its behaviour does not depend on durations. (Unbounded, like `ScOnly`: a device
    program that reads the clock and hands the value on makes the whole behaviour clock-dependent.) -/
def Code.ClockFree (code : Code) : Prop :=
  ∀ pc r, code.instr pc ≠ some (.clock r)

/-- A message sent. -/
def Ev.isSend : Ev → Bool
  | .send .. => true
  | _ => false

open Classical in
/-- The start of the machine event `i` belongs to: the number of crashes before it. -/
noncomputable def Execution.startOf (x : Execution) (i : Nat) : Nat :=
  ((List.range x.size).filter fun k => decide ((x.event k = some .crash ∨
    x.event k = some .crashWarm) ∧ Hb x k i)).length

/-- The event gives a handle to context `c`: a grant or a share to it. -/
def Ev.GivesTo (c : Ctx) : Ev → Prop
  | .grant _ d _ _ _ => d = c
  | .share _ d _ _ => d = c
  | _ => False

/-- Event `i` brings data from outside its start: an answer, an allocation of any context (success or failure: the
    provider of memory chooses it, so it is input; base and generation are renamed), a start of a context made or
    refused, a weak exchange the hardware let fail, a handle an outside party gives, a read of an outside-written,
    fault-changed or pre-crash word, or a clock
    reading (its value is an input). A program allocation is course as well. -/
def Execution.InputAt (x : Execution) (outside : Ctx → Bool) (i : Nat) : Prop :=
  (∃ c m, x.event i = some (.recv c m)) ∨ (∃ c v, x.event i = some (.clockRead c v)) ∨
  (∃ base size gen o l k p, x.Created i base size gen o l k p) ∨
  (∃ c size l k p d ly ex o shp, x.event i = some (.allocFail c size l k p d ly ex o shp)) ∨
  (∃ c c' d, x.event i = some (.spawn c c' d) ∨ x.event i = some (.spawnFail c c' d)) ∨
  (∃ h e a d, x.event i = some (.access h e a d) ∧ e.exch = some (some true)) ∨
  (∃ e, x.event i = some e ∧ outside e.ctx = true ∧ ∃ c, e.GivesTo c) ∨
    ∃ e j, x.event i = some e ∧ e.ReadsFrom j ∧
      ((∃ h' e' a' d', x.event j = some (.access h' e' a' d') ∧ outside e'.ctx = true) ∨
        (∃ l v, x.event j = some (.fault l v)) ∨ x.startOf j < x.startOf i)

/-- Event `i` is a course candidate of `c` in start `n` (before the end cut of `InCourse`): an event of
`c`, or a handle an outside party gives to `c`, other than a crash or timing event, in start `n`. -/
def Execution.CourseCand (x : Execution) (outside : Ctx → Bool) (c n i : Nat) : Prop :=
  ∃ e, x.event i = some e ∧ (e.ctx = c ∨ outside e.ctx = true ∧ e.GivesTo c) ∧ e.ofHw = false ∧
    e.timing = false ∧ x.startOf i = n

/-- Event `i` belongs to the course of context `c` in start `n`: a course candidate before `c`'s `endCtx`
in that start. The course ends with the end; an answer arriving afterwards is input without course effect
(the ended context takes no program step), kept in `InputViewIn` only as an input. -/
def Execution.InCourse (x : Execution) (outside : Ctx → Bool) (c n i : Nat) : Prop :=
  x.CourseCand outside c n i ∧ ∀ j shp, j < i → x.startOf j = n → x.event j ≠ some (.endCtx c shp)

/-- `es` is the course of context `c` in start `n` of the machine: its events there and the handles outside parties give
    it, in the order of the execution, each without the indices of other events and without its duration. -/
def Execution.CourseIn (x : Execution) (outside : Ctx → Bool) (c n : Nat) (es : List Ev) : Prop :=
  ∃ is : List Nat, is.Pairwise (· < ·) ∧ (∀ i, i ∈ is ↔ x.InCourse outside c n i) ∧
    is.map (fun i => (x.event i).map Ev.untimed) = es.map some

open Classical in
/-- `vs` shows where in the course of context `c` in start `n` data enters from outside that start, and
    what: an input at its place, every other event as a blank. An input arriving after `c`'s end stays
    an input here although it is no longer course. -/
noncomputable def Execution.InputViewIn (x : Execution) (outside : Ctx → Bool) (c n : Nat)
    (vs : List (Option Ev)) : Prop :=
  ∃ is : List Nat, is.Pairwise (· < ·) ∧
    (∀ i, i ∈ is ↔ x.CourseCand outside c n i ∧ (x.InCourse outside c n i ∨ x.InputAt outside i)) ∧
    is.map (fun i => if x.InputAt outside i then (x.event i).map Ev.untimed else none) = vs

/-- An answer arriving. -/
def Ev.isRecv : Ev → Bool
  | .recv .. => true
  | _ => false

/-- A write of memory. -/
def Ev.isAccessWrite : Ev → Bool
  | .access _ ev _ _ => ev.kind.writes
  | _ => false

/-- An authority or control effect whose occurrence `FaultsMasked` compares before a detection: passing or receiving a
handle, creating, ending, erasing or protecting a cell, persisting, spawning, joining, forcing a context out, switching
a domain, ending a context, wrapping, a cryptographic operation, a comparison, or taking or releasing a lock. -/
def Ev.isEffect : Ev → Bool
  | .grant .. | .share .. | .alloc .. | .allocFresh .. | .allocFail .. | .free .. | .quarantine .. | .revoke ..
  | .erase .. | .persist .. | .spawn .. | .spawnFail .. | .join .. | .preempt .. | .switchDomain .. | .endCtx ..
  | .wrap .. | .crypto .. | .ctEq .. | .protect .. | .lockAcquire .. | .lockRelease .. => true
  | _ => false

/-- Base and generation of the instance `(base, gen)` under the renaming `θ` of instance codes. -/
def instBase (θ : Nat → Nat) (base gen : Nat) : Nat := (Nat.unpair (θ (Nat.pair base gen))).1
def instGen (θ : Nat → Nat) (base gen : Nat) : Nat := (Nat.unpair (θ (Nat.pair base gen))).2
/-- The handle naming the instance renamed by `θ`, with its right kept; an address `a` renamed by `θ`
    is the base of the instance `(a, 0)`. -/
def Handle.renamed (θ : Nat → Nat) (h : Handle) : Handle :=
  ⟨instBase θ h.base h.gen, instGen θ h.base h.gen, h.write⟩
def addrRenamed (θ : Nat → Nat) (a : Nat) : Nat := instBase θ a 0
/-- The event with every instance renamed by `θ` (an address in a cell keeps its offset; every value
    a message carries is unchanged, so a received base or generation is payload, hence input under
    `InputAt`: two runs receiving different ones do not meet `InputsAgree` at all. Depending on a
    numeric base the program allocated itself does break the leg, by the renaming in the course). -/
def Ev.renamed (θ : Nat → Nat) : Ev → Ev
  | .alloc c b s g o l k p d ly shp => .alloc c (instBase θ b g) s (instGen θ b g) o l k p d ly shp
  | .allocFresh c b s g o l k p d ly shp w => .allocFresh c (instBase θ b g) s (instGen θ b g) o l k p d ly shp
      fun a => w (a - instBase θ b g + b)
  | .free c h d shp => .free c (h.renamed θ) d shp
  | .access h e a d => .access (h.renamed θ)
      { e with loc := if h.base ≤ e.loc then instBase θ h.base h.gen + (e.loc - h.base)
        else addrRenamed θ e.loc } a d
  | .grant c d' h a shp => .grant c d' (h.renamed θ) a shp
  | .quarantine c h shp => .quarantine c (h.renamed θ) shp
  | .crypto c k n p a d f => .crypto c (k.renamed θ) (n.map fun q => (addrRenamed θ q.1, q.2)) p a d f
  | .wrap c k dest => .wrap c (k.renamed θ) (addrRenamed θ dest)
  | .ctEq c a b d x y told => .ctEq c (a.renamed θ) (b.renamed θ) d x y told
  | .protect c h shp => .protect c (h.renamed θ) shp
  | .revoke c h shp => .revoke c (h.renamed θ) shp
  | .erase c h => .erase c (h.renamed θ)
  | .persist c h => .persist c (h.renamed θ)
  | .share c d' h shp => .share c d' (h.renamed θ) shp
  | .fault l v => .fault (addrRenamed θ l) v
  | .writeBack l => .writeBack (addrRenamed θ l)
  | .glitch c pc r v h => .glitch c pc r v (h.renamed θ)
  | .glitchPc c pc r v h npc => .glitchPc c pc r v (h.renamed θ) npc
  | .preempt c c' hs shp => .preempt c c' (hs.map (Handle.renamed θ)) shp
  | e => e

/-- Under the injective renaming `θ` of the instances of `x`, the inputs from outside the start `n` of
    `x` and `y` agree as far as both go. -/
def InputsAgree (outside : Ctx → Bool) (x y : Execution) (n : Nat) (θ : Nat → Nat) : Prop :=
  Function.Injective θ ∧ ∀ c vs vs', x.InputViewIn outside c n vs → y.InputViewIn outside c n vs' →
    (vs.map (Option.map (Ev.renamed θ))) <+: vs' ∨ vs' <+: (vs.map (Option.map (Ev.renamed θ)))

/-- Every key the program makes in `x` is the key the store `k'` holds for the instance `θ` names: a key store generates
    its keys, so they are input, like an answer. This binds the keys of every start, not only of the one compared: a
    key kept from an earlier start is neither course nor another input of this one. -/
def KeysAgree (x : Execution) (k k' : Nat → Nat → Nat) (θ : Nat → Nat) : Prop :=
  ∀ i b size g o l p, x.Created i b size g o l .key p → k b g = k' (instBase θ b g) (instGen θ b g)

/-- Determinism between the runs `E h` and `E h'` of two machines that compute the same hashes (how else they differ is
    no input), up to renaming of allocation instances: when some injective renaming of a start's instances makes the
    outside inputs agree (as far as both go), some such renaming also makes every context of the program run the same
    course (an outside party does what it wants, whatever the inputs are; one a
    prefix of the other until a crash cuts one short; and per context: the other run's course is a prefix of the renamed
    course of a run in which the context ended — it cannot run beyond the deterministic end — and the courses are equal
    when the context ended in both; a course ends at its context's end, later answers are inputs only). A clock value is
    input; a received base/generation is payload of a `recv` input (`InputAt` holds the whole message, `Ev.renamed`
    leaves values unchanged), so different-base runs fail the premise; allocation success is the provider's answer,
    hence input, for every context. Interleaving, crash points and fault places change nothing else. -/
def DeterministicRuns (E : Hw → Execution → Prop) (outside : Ctx → Bool) (h h' : Hw) : Prop :=
  h.hash = h'.hash → h.mac = h'.mac → ∀ x y, E h x → E h' y → ∀ n,
    (∃ θ, InputsAgree outside x y n θ ∧ KeysAgree x h.keyOf h'.keyOf θ) →
    ∃ θ, InputsAgree outside x y n θ ∧ KeysAgree x h.keyOf h'.keyOf θ ∧
    ∀ c, outside c = false → ∀ es es', x.CourseIn outside c n es → y.CourseIn outside c n es' →
      ((es.map (Ev.renamed θ)) <+: es' ∨ es' <+: (es.map (Ev.renamed θ))) ∧
      ((∃ shp, Ev.endCtx c shp ∈ es) → (∃ shp, Ev.endCtx c shp ∈ es') →
        (es.map (Ev.renamed θ)) = es') ∧
      ((∃ shp, Ev.endCtx c shp ∈ es) → es' <+: (es.map (Ev.renamed θ))) ∧
      ((∃ shp, Ev.endCtx c shp ∈ es') → (es.map (Ev.renamed θ)) <+: es')

/-- The questions walk the protocol `ts` from state `s`, starting again from state `0` at every crash (`none`):
    every question has a transition. The walk is existential: a state and question with several transitions
    may continue by any of them, so a run is kept when some walk follows it. -/
inductive WalksStarts (ts : List (Nat × Nat × Nat)) : Nat → List (Option Nat) → Prop where
  | nil (s : Nat) : WalksStarts ts s []
  | crash {s : Nat} {rest : List (Option Nat)} : WalksStarts ts 0 rest → WalksStarts ts s (none :: rest)
  | step {s q s' : Nat} {rest : List (Option Nat)} :
      (s, q, s') ∈ ts → WalksStarts ts s' rest → WalksStarts ts s (some q :: rest)

/-- The questions of the messages the program sends on channel `ch` in a run of A, whichever context sends
    them, with a crash as `none`. -/
def sentOn (ch : Nat) (run : Run) : List (Option Nat) :=
  List.filterMap (fun (st : Step) => match st with
    | .send _ m ch' _ _ => if ch' = ch then some (some m.qid) else none
    | .crash => some none
    | .crashWarm => some none
    | _ => none) run

/-- The questions of the messages sent on channel `ch` among events, with a crash as `none`. -/
def sentOnEvs (ch : Nat) (es : List Ev) : List (Option Nat) :=
  es.filterMap fun e => match e with
    | .send _ m ch' _ _ => if ch' = ch then some (some m.qid) else none
    | .crash => some none
    | .crashWarm => some none
    | _ => none

/-- Protocols in a run of A, per start and per channel: the messages the program sends on a channel with a declared
    protocol, from all its contexts together, walk it, from its first state again after every crash (the peer sees the
    crash, and it sees one channel, not the contexts behind it); and two sends on such a channel in one start are
    ordered by happens-before, so the order the peer sees is the program's and not a race. A protocol binds what the
    program sends; what arrives is the outside's choice, free as everywhere in the model, and the program reacts to it
    within the protocol (a session between two programs binds both sides, `Compose`). -/
def ProtocolsKept (protocol : Nat → Option (List (Nat × Nat × Nat))) (run : Run) : Prop :=
  ∀ ch ts, protocol ch = some ts → WalksStarts ts 0 (sentOn ch run) ∧
    ∀ i j c c' m m' r r' a a', i < j → run[i]? = some (.send c m ch r a) → run[j]? = some (.send c' m' ch r' a') →
      (∀ k, i < k → k < j → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm) → Gabbro.Core.Ref.StepHb run i j

/-- The sends on channel `ch` and the crashes of an execution, in happens-before. -/
def Execution.ChannelCrashIs (x : Execution) (ch : Nat) (es : List Ev) : Prop :=
  ∃ is : List Nat, is.Pairwise (Hb x) ∧
    (∀ i, i ∈ is ↔ ∃ e, x.event i = some e ∧ ((∃ c m r a, e = .send c m ch r a) ∨ e = .crash ∨ e = .crashWarm)) ∧
    is.map x.event = es.map some

/-- Protocols in an execution of B, per start and per channel, as in A: two sends on a channel with a declared
    protocol with no crash between them are ordered by happens-before, and the messages sent there, from all
    contexts together and in happens-before, walk it, from its first state again after every crash; what
    arrives is the outside's choice, as in A. -/
def Execution.ProtocolsKept (x : Execution) (protocol : Nat → Option (List (Nat × Nat × Nat))) : Prop :=
  ∀ ch ts, protocol ch = some ts →
    (∀ i j c c' m m' r r' a a', i < j → x.event i = some (.send c m ch r a) → x.event j = some (.send c' m' ch r' a') →
      (∀ k, i < k → k < j → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) → Hb x i j) ∧
    ∀ es, x.ChannelCrashIs ch es → WalksStarts ts 0 (sentOnEvs ch es)

end Gabbro.Core.Axiomatic
