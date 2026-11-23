module
public import Stage0.Senke.Images.ModelExport
public import Stage0.Senke.Bild.Mehr.BootClone
public import Stage0.Senke.Images.GateAnswers
public import Runner.IR.Futex
public import Grammatik.Zielsatz.Faeden.EntryPrefix
@[expose] public section
namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser
  Gabbro.Grammatik.Parser.Uebersetze Gabbro.Grammatik.Parser.UebersetzeAllg
  Gabbro.Grammatik.Parser.UebersetzeAllg2
  Gabbro.Stage0.Senke Gabbro.Stage0.Senke.BildMehr Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options}

/-- The runner uses the TSO memory model for its own operations. At the
    external boundary its answer and memory effect are those of the host
    relation. Clone only allocates a thread slot or reports a refusal. -/
def imageTSO [Kern] : MemSys where
  St := (TSO L0).St
  ans before thread request answer after :=
    (TSO L0).ans before thread request answer after ∧
      match request with
      | .sys call =>
        if call = cloneReq then
          after = before ∧ ∃ id extra, answer = some (id, extra) ∧ id ≠ 0
        else
          Kern.ans call (before.1.view thread) answer (after.1.view thread) ∧ after.1.buf = before.1.buf
      | _ => True
  tau := (TSO L0).tau

theorem imageTSO_fixed [Kern] : Fixed imageTSO L0 := by
  intro memory thread row answer after valid step
  exact tso_fixed L0 memory thread row answer after valid step.1

/-- The host gives futex completions their existing WAIT/WAKE meaning
    and does not write the image while completing a futex request. -/
structure ImageFutexAnswers [Kern] : Prop where
  protocol : FutexOK (fun _ _ before after => after = before)
  unchanged : ∀ base mode value answer before after,
    (mode = 128 ∨ mode = 129) →
    Kern.ans (futexReq base mode value) before answer after →
    after = before ∧ answer.isSome = true

/-- The external loader has mapped the exact emitted image, and the x86
    process is at the corresponding real loader read. -/
structure MappedImage [Kern] (output : Emitted src reserve options)
    (machine : Cfg imageTSO Runner.X86.X) : Prop where
  bytes : BytesAt machine.ms.1.m Runner.Prog.IMG output.bytes
  emptyBuffers : ∀ i, machine.ms.1.buf i = []
  loader : Rel L0 (M := imageTSO) ⟨machine.ms, [some t4]⟩ machine
  runnerFile : FileInv machine.ms.1.m

/-- The actual x86 runner maps to the same IR history under the external
    answer restrictions, independently of any compiler simulation. -/
theorem MappedImage.runner_prefix [Kern] {output : Emitted src reserve options}
    {start finish : Cfg imageTSO Runner.X86.X} (mapped : MappedImage output start)
    {events : List Ev} {count : Nat}
    (run : ProcessPrefix imageTSO (actX L0) start events count finish) :
    ∃ ir steps, ProcessPrefix imageTSO actI ⟨start.ms, [some t4]⟩ events steps ir ∧ Rel L0 ir finish :=
  runner_process_prefix imageTSO_fixed cinv_L0 mapped.loader run

/-- The verified runner rules out unknown machine instructions from the
    mapped loader independently of source-unit and compiler refinement. -/
theorem MappedImage.no_unknown_instruction [Kern] {output : Emitted src reserve options}
    {start : Cfg imageTSO Runner.X86.X} (mapped : MappedImage output start)
    {events : List Ev} {ending : Ende} {count : Nat}
    (run : Tr imageTSO (actX L0) start events ending count) : ending ≠ .unk :=
  (runner_mt imageTSO_fixed cinv_L0 count mapped.loader run).1

/-- Every first continuing IR step at the mapped loader reads the exact
    frame word and enters the emitted code. The caller's empty buffers
    exclude a flush and the singleton thread list excludes other work. -/
theorem MappedImage.dispatch_step [Kern] {output : Emitted src reserve options}
    {start : Cfg imageTSO Runner.X86.X} (mapped : MappedImage output start)
    {after : Cfg imageTSO (Res T)} {events : List Ev}
    (step : ProcessStep imageTSO actI ⟨start.ms, [some t4]⟩ events after) :
    events = [] ∧ after =
      ⟨start.ms, [some (.next ⟨BitVec.ofNat 64 codeBase, BitVec.ofNat 64 output.image.fp0⟩)]⟩ := by
  have onlyThread {i : Nat} {r : Res T} (found : ([some t4] : List (Option (Res T)))[i]? = some (some r)) :
      i = 0 ∧ r = t4 := by
    cases i <;> simp_all
  cases step with
  | tau flush =>
    obtain ⟨i, _, _, _, pending, _⟩ := flush
    rw [mapped.emptyBuffers i] at pending
    cases pending
  | priv found executed =>
    obtain ⟨_, rfl⟩ := onlyThread found
    cases executed
  | @ask _ _ _ _ _ response _ found asked _ answered continued =>
    obtain ⟨rfl, rfl⟩ := onlyThread found
    cases asked
    have frame := output.loader_frame mapped.bytes
    obtain ⟨same, extra, read⟩ := answered.1
    have exactWord : response = some (BitVec.ofNat 64 output.image.fp0, extra) := by
      simpa only [rdN, TSt.view, mapped.emptyBuffers 0, List.foldl_nil, frame, Option.map_some] using read
    rw [exactWord] at continued
    cases same
    cases continued
    exact ⟨rfl, rfl⟩
  | exit found asked _ =>
    obtain ⟨_, rfl⟩ := onlyThread found
    cases asked
  | cloneNo found asked _ _ _ =>
    obtain ⟨_, rfl⟩ := onlyThread found
    cases asked
  | clone found asked _ _ _ _ =>
    obtain ⟨_, rfl⟩ := onlyThread found
    cases asked

/-- The source's one live entry, with every declared boot position already
    provisioned with its exact argument environment. -/
abbrev imageSourceStart {D : Deklaration} (E : Einheit D) : FadenMaschine D.mitRuhe :=
  entryStart E
abbrev ImageReach (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit)) :=
  FadenErreichbarX E.P.mitRuhe O.mitRuhe output.image.passes
    (GeteiltV (D := declOf output.compiled.unit) E.P E.ws)

/-- The declared stack reservations give each startup thread a fixed
    private byte range, independently of the schedule and clone IDs. -/
def imageStackFootprint (output : Emitted src reserve options) (i : Nat) (address : W) : Prop :=
  i ≤ output.starts.length ∧
  output.image.fp0 + 8 * (output.image.Ks * i) ≤ address.toNat ∧
  address.toNat < output.image.fp0 + 8 * (output.image.Ks * (i + 1))

/-- An instruction in the compiled root stub uses the stack frame and
    code range assigned to that root by the image layout. -/
def ImageRootInstruction (output : Emitted src reserve options) (thread : Nat) (pointer : T) : Prop :=
  let count := output.starts.length
  let base := if thread = 0 then 0 else 10 * count + startLen * thread
  let size := if thread = 0 then 10 * count + startLen else startLen
  pointer.fp = BitVec.ofNat 64 (output.image.fp0 + 8 * (output.image.Ks * thread)) ∧
  ∃ instruction, base ≤ instruction ∧ instruction < base + size ∧
    pointer.pc = BitVec.ofNat 64 (codeBase + 16 * instruction)

/-- Before entering a body, a startup thread reads its own argument
    frame and instruction bytes preceding the stack reservations. -/
def imageRootReads (output : Emitted src reserve options) (thread : Nat) (address : W) : Prop :=
  imageStackFootprint output thread address ∨ address.toNat < output.image.fp0

/-- A thread outside the lowered body is at the mapped loader, its
    own root stub, or the pending clone continuation of that stub. -/
def ImageRootPhase [Kern] (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (history : List Ev)
    (memory : Mem) (thread : Nat) (control : Res T)
    (state : FadenMaschine (declOf output.compiled.unit).mitRuhe) : Prop :=
  (thread = 0 ∧ control = t4 ∧ state = imageSourceStart E ∧
    BytesAt memory Runner.Prog.IMG output.bytes) ∨
  ∃ start, E.starts[thread]? = some start ∧
    (state.m.faeden thread = (imageSourceStart E).m.faeden thread ∨ FertigG state.m thread) ∧
    BytesAt memory codeBase (output.image.code.flatMap encII) ∧
    FrameOK memory (BitVec.ofNat 64 (output.image.fp0 + 8 * (output.image.Ks * thread))) output.image.Ks ∧
    FB + FB + (encodeEnv output.image.Y start.2).length ≤ output.image.Ks ∧
    (∀ i (inside : i < (encodeEnv output.image.Y start.2).length),
      memory.rd64 (BitVec.ofNat 64 (output.image.fp0 + 8 * (output.image.Ks * thread) +
        8 * (FB + FB + i))) = some (encodeEnv output.image.Y start.2)[i]) ∧
    ∃ t : T, ImageRootInstruction output thread t ∧
      let pending (tree : Res T) := ∀ equivalent, GleichAuf (imageRootReads output thread) memory equivalent →
        RunP tree equivalent control equivalent
      control = .next t ∨ pending (IR.step t) ∨
        ∃ id extra, (thread, cloneReq, some (id, extra)) ∈ history ∧ pending (ret1 t id)

/-- Each live slot is registered at a body position or awaits admission. -/
def ImageRuntimePartition [Kern] (footprint : Nat → W → Prop) (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (history : List Ev) (machine : Cfg imageTSO (Res T)) (state : FadenMaschine (declOf output.compiled.unit).mitRuhe)
    (body : List (Option (Res T))) (pending : Mem → Nat → Res T → Prop :=
      fun memory thread control => ImageRootPhase output E history memory thread control state) : Prop :=
    PrivateBuffers footprint machine.ms.1 ∧ body.length = machine.ths.length ∧
    (((∀ (i : Nat) (r : Res T), body[i]? ≠ some (some r)) ∧
      WeltAt (projectSCState footprint machine.ms).1 output.image.Y.withIdle (state.m.speicher.welt [])) ∨
      ∃ snapshots positions committed,
        MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
          ⟨(projectSCState footprint machine.ms).1, body⟩ state snapshots positions committed ∧
        ∀ i s, snapshots i = some s → (positions i).thr = i ∧ SoloFootprint footprint i s) ∧
    ∀ i, body[i]? = machine.ths[i]? ∨
      ∃ r, body[i]? = some none ∧ machine.ths[i]? = some (some r) ∧ pending (machine.ms.1.view i) i r
abbrev ImageRuntimeMatchesAt [Kern] (footprint : Nat → W → Prop) (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (history : List Ev) (machine : Cfg imageTSO (Res T)) (state : FadenMaschine (declOf output.compiled.unit).mitRuhe)
    (pending : Mem → Nat → Res T → Prop := fun memory thread control => ImageRootPhase output E history memory thread control state) :=
  ∃ body, ImageRuntimePartition footprint output E O history machine state body pending
abbrev ImageRuntimeMatches [Kern] (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (history : List Ev) (machine : Cfg imageTSO (Res T))
    (state : FadenMaschine (declOf output.compiled.unit).mitRuhe)
    (pending : Mem → Nat → Res T → Prop := fun m i r => ImageRootPhase output E history m i r state) : Prop :=
  ∃ footprint, ImageRuntimeMatchesAt footprint output E O history machine state pending

/-- The actual request of a non-returning gate at the issuing source thread. -/
def ImageNeverRequest (output : Emitted src reserve options)
    (O : Orakel (declOf output.compiled.unit)) (state : FadenMaschine (declOf output.compiled.unit).mitRuhe)
    (i : Faden) (req : Req) : Prop :=
  state.lebt i = true ∧ HaltBenannt O.mitRuhe output.image.passes state.m .nieZurueck i ∧
    ∃ (routine : (declOf output.compiled.unit).Ax) (world : World _) (args : Env _ _) (gate : TorB),
      state.m.foreignCallKey i = some ⟨routine, world, args⟩ ∧
      (declOf output.compiled.unit).aerg routine = some .never ∧
      output.tor routine = some gate ∧ req.nr = BitVec.ofNat 64 gate.nr ∧
      ArgsW output.image.Y.withIdle (reqArg req) args

/-- Slots are allocated only once. A retired slot comes from a source
    return or from that thread's observed non-returning Linux exit.
    For the latter, the source head is kept and the arguments are those
    observed at the exit, even if other threads later change memory. -/
def ImageSlotsMatch [Kern] (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (history : List Ev) (machine : Cfg imageTSO (Res T))
    (state : FadenMaschine (declOf output.compiled.unit).mitRuhe) : Prop :=
  (∀ i, state.lebt i = true ↔ i < machine.ths.length) ∧
  (∀ i, machine.ths[i]? = some none → FertigG state.m i ∨
    ∃ atExit req earlier,
      ImageReach output E O (imageSourceStart E) atExit ∧ ImageReach output E O atExit state ∧
      state.m.faeden i = atExit.m.faeden i ∧ ImageNeverRequest output O atExit i req ∧
      req.nr.toNat = NR_EXIT ∧ history.filter (fun event => event.1 == i) = earlier ++ [(i, req, none)])

/-- The actual mapped output and empty initial buffers establish the
    initial phase, exact source memory and empty observation history. -/
theorem MappedImage.source_start [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {machine : Cfg imageTSO Runner.X86.X}
    (mapped : MappedImage output machine) (unit : ImageModelUnit output E)
    (O : Orakel (declOf output.compiled.unit)) :
    let ir : Cfg imageTSO (Res T) := ⟨machine.ms, [some t4]⟩
    Rel L0 ir machine ∧ ImageSlotsMatch output E O [] ir (imageSourceStart E) ∧
      ImageForeignTrace output O [] (imageSourceStart E) ∧
      ImageRuntimeMatchesAt (imageStackFootprint output) output E O [] ir (imageSourceStart E) := by
  intro ir
  refine ⟨mapped.loader, ⟨?_, ?_⟩, .nil, ?_⟩
  · intro i
    cases i <;> simp [ir, imageSourceStart, entryStart, FadenStart]
  · intro i retired
    cases i <;> simp [ir] at retired
  · refine ⟨[none], privateBuffers_empty mapped.emptyBuffers, rfl,
      Or.inl ⟨?_, ?_⟩, ?_⟩
    · intro i r
      cases i <;> simp
    · change WeltAt (mergedView machine.ms.1 (imageStackFootprint output)) _
        ((speicherR E.sp0).welt [])
      rw [mergedView_empty _ _ mapped.emptyBuffers, unit.memory]
      exact (output.loaded_initial_world mapped.bytes).withIdle
    · intro i
      cases i with
      | zero => exact Or.inr ⟨t4, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, by
          change BytesAt (machine.ms.1.view 0) Runner.Prog.IMG output.bytes
          simpa only [TSt.view, mapped.emptyBuffers 0, List.foldl_nil] using mapped.bytes⟩⟩
      | succ i => exact Or.inl rfl

/-- The bounded image cannot enter another emitted frame. The unbounded
    source machine stands at the actual callee's first instruction, with
    exactly the image's capacity in suspended callers. -/
def ImageDepthCause (output : Emitted src reserve options)
    (state : FadenMaschine (declOf output.compiled.unit).mitRuhe) (i : Faden)
    (fn : (declOf output.compiled.unit).Fn) : Prop :=
  let function := (state.m.faeden i).kopf
  state.lebt i = true ∧ (state.m.faeden i).stapel.length = output.image.depth ∧
  function.f = some fn ∧
  function.rest = ⟨false, _, _, function.rho, .ende (output.compiled.program.mitRuhe.rumpf function.f)⟩

/-- Match the terminal process exit to the exact source return,
    non-returning gate, hardware stop, clone refusal or exhausted reserve. -/
def ImageStopMatches (output : Emitted src reserve options)
    (O : Orakel (declOf output.compiled.unit)) (state : FadenMaschine (declOf output.compiled.unit).mitRuhe)
    (earlier last : List Ev) (ending : Ende) : Prop :=
  ∃ i req, last = [(i, req, none)] ∧ req.nr.toNat = NR_EXIT_GROUP ∧ ending = .exit req.a1 ∧
    let thread := state.m.faeden i
    ((i = 0 ∧ state.lebt i = true ∧ thread.stapel = [] ∧ thread.kopf.f = some output.compiled.main ∧
        ∃ value : ErgVal _ (vertragVon _ thread.kopf.f).erg,
          ((∃ (l : Bool) (Γ : Ctx) (env : Env _ Γ) (world : World _),
            thread.kopf.rest = ⟨l, Γ, (vertragVon _ thread.kopf.f).ende, env, .zurueckgekehrt (.inl value, world)⟩) ∨
          (∃ (l : Bool) (Γ : Ctx) (Λ : List (Gabbro.Grammatik.Res _)) (env : Env _ Γ)
              (rest : GRest _ (vertragVon _ thread.kopf.f) l Γ Λ)
              (expr : ErgExpr _ Γ Λ (vertragVon _ thread.kopf.f).erg),
            thread.kopf.rest = ⟨l, Γ, Λ, env, rest⟩ ∧ RetKopf expr rest ∧
            let world := (state.m.weltVon i).lese Λ expr.orte
            value = evalErg world expr world env)) ∧
          ExitErg output.image.Y.withIdle _ value req.a1 ∧
          ((declOf output.compiled.unit).erg output.compiled.main = none → req.a1 = 0)) ∨
      ImageNeverRequest output O state i req ∨
      (state.lebt i = true ∧ ∃ cause, ImageHardwareCause O.mitRuhe output.image.passes state.m i cause ∧
        req.a1 = BitVec.ofNat 64 (hwCode cause)) ∨
      (i = 0 ∧ req.a1 = BitVec.ofNat 64 cloneCode ∧
        ∃ prior id extra, earlier.filter (fun event => event.1 == i) =
          prior ++ [(i, cloneReq, some (id, extra))] ∧ id.toInt < 0) ∨
      (∃ fn, ImageDepthCause output state i fn ∧ req.a1 = BitVec.ofNat 64 105) ∨
      (state.lebt i = true ∧ HaltBenannt O.mitRuhe output.image.passes state.m .budget i ∧ req.a1 = 111))
abbrev ImageGoalAt (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit)) :=
  ZielFX E.P.mitRuhe E.S.mitRuhe O.mitRuhe output.image.passes
    (GeteiltV (D := declOf output.compiled.unit) E.P E.ws) (imageSourceStart E).m
    (E.arenen.map (·.mitRuhe))

/-- A source call used to explain a syscall lies inside that syscall's
    matching GX segment. Its request arguments and actual answer are tied
    to the oracle at that call, including caller-owned result areas. -/
def ImageGateEvent [Kern] (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (before after : FadenMaschine (declOf output.compiled.unit).mitRuhe)
    (returned : Cfg imageTSO (Res T)) (event : Ev) : Prop :=
  let D := (declOf output.compiled.unit).mitRuhe
  let layout := output.image.Y.withIdle
  let request := event.2.1
  ∃ site : FadenMaschine D, ∃ memory : Speicher D,
    ∃ (routine : D.Ax) (world : World D) (args : Env D (D.aparams routine)),
      ImageReach output E O before site ∧ ImageReach output E O site after ∧
      site.lebt event.1 = true ∧
      (mitSpeicher site.m memory).foreignCallKey event.1 = some ⟨routine, world, args⟩ ∧
      imageSourceForeignEvents after.m.lauf = imageSourceForeignEvents before.m.lauf ++ [(event.1, routine)] ∧
      (∀ carrier, ¬ GeteiltV (D := declOf output.compiled.unit) E.P E.ws carrier →
        TraegerGleich memory site.m.speicher carrier) ∧
      ∃ gate word extra, layout.tor routine = some gate ∧ request.nr = BitVec.ofNat 64 gate.nr ∧
        ArgsW layout (reqArg request) args ∧ event.2.2 = some (word, extra) ∧
        ((gate.resultArea = none ∧ (O.mitRuhe.wirkt routine world args).2 = rohW gate (D.agruende routine) word) ∨
          ∃ (j : Nat) (τ : Ty) (typed : D.aerg routine = some τ) (fp : W) (base : Nat),
            gate.resultArea = some j ∧ reqArg request j = slot fp (BitVec.ofNat 64 base) ∧
            AreaReply layout O.mitRuhe routine gate τ typed world args (returned.ms.1.view event.1) fp base word)

/-- Match a host event with the corresponding source call, an internal
    request, or an exact decoder rejection at a reachable source head. -/
def ImageObservation [Kern] (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (before after : FadenMaschine (declOf output.compiled.unit).mitRuhe)
    (returned : Cfg imageTSO (Res T)) (event : Ev) : Prop :=
  ImageGateEvent output E O before after returned event ∨
    (imageCanBeInternal event = true ∧
      imageSourceForeignEvents after.m.lauf = imageSourceForeignEvents before.m.lauf) ∨
    (∃ site, ImageReach output E O before site ∧ ImageReach output E O site after ∧
      ImageRejectedGate output O site event ∧
      imageSourceForeignEvents after.m.lauf = imageSourceForeignEvents before.m.lauf)

/-- One simulation carries the same IR endpoint and runner history through
    the entire execution. Its source steps must construct a reachable GX
    execution, including all intervening steps. -/
structure ImageSimulation [Kern] (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (start : Cfg imageTSO Runner.X86.X) where
  related : List Ev → Cfg imageTSO Runner.X86.X → Cfg imageTSO (Res T) →
    FadenMaschine (declOf output.compiled.unit).mitRuhe → Prop
  initial : related [] start ⟨start.ms, [some t4]⟩ (imageSourceStart E)
  image : ∀ history machine ir state, related history machine ir state →
    Rel L0 ir machine ∧ FileInv machine.ms.1.m ∧ ImageSlotsMatch output E O history ir state ∧
    ImageForeignTrace output O history state ∧
    ImageRuntimeMatches output E O history ir state
  step : ∀ history before ir state after events, related history before ir state →
    ProcessStep imageTSO (actX L0) before events after →
    ∃ ir' count next, ProcessPrefix imageTSO actI ir events count ir' ∧
      related (history ++ events) after ir' next ∧ ImageReach output E O state next ∧
      ∀ event ∈ events, ImageObservation output E O state next ir' event
  stop : ∀ earlier before ir state last ending, related earlier before ir state →
    Tr imageTSO (actX L0) before last ending 1 → ending ≠ .lauf →
    ∃ next, ImageReach output E O state next ∧ ImageStopMatches output O next earlier last ending

theorem imageReach_trans {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {start middle last : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (first : ImageReach output E O start middle) (second : ImageReach output E O middle last) :
    ImageReach output E O start last := by
  induction second with
  | start => exact first
  | schritt before after _ step ih => exact .schritt before after ih step

/-- A host observation keeps its issuing source site when preceded by
    source steps that contribute no foreign call. -/
theorem ImageObservation.prepend_silent [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {before site after : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {returned : Cfg imageTSO (Res T)} {event : Ev}
    (advanced : ImageReach output E O before site)
    (quiet : imageSourceForeignEvents site.m.lauf = imageSourceForeignEvents before.m.lauf)
    (observed : ImageObservation output E O site after returned event) :
    ImageObservation output E O before after returned event := by
  rcases observed with gate | ⟨internal, same⟩ | ⟨head, toHead, fromHead, rejected, same⟩
  · obtain ⟨anchor, store, routine, world, args, reached, remained, alive, key, trace, shared, reply⟩ := gate
    exact .inl ⟨anchor, store, routine, world, args, imageReach_trans advanced reached, remained,
      alive, key, trace.trans (congrArg (· ++ [(event.1, routine)]) quiet), shared, reply⟩
  · exact .inr (.inl ⟨internal, same.trans quiet⟩)
  · exact .inr (.inr ⟨head, imageReach_trans advanced toHead, fromHead, rejected, same.trans quiet⟩)

/-- The single-step compiler obligation implies a matching GX endpoint
    for every continuing prefix of the actual x86 process. -/
theorem ImageSimulation.follow [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {start before finish : Cfg imageTSO Runner.X86.X} (sim : ImageSimulation output E O start)
    {events : List Ev} {count : Nat} (run : ProcessPrefix imageTSO (actX L0) before events count finish) :
    ∀ {history ir state}, sim.related history before ir state →
      ∃ ir' steps next, ProcessPrefix imageTSO actI ir events steps ir' ∧
        sim.related (history ++ events) finish ir' next ∧ ImageReach output E O state next := by
  induction run with
  | nil =>
    intro history ir state initial
    exact ⟨ir, 0, state, .nil ir, by simpa only [List.append_nil] using initial, .start⟩
  | cons step _ ih =>
    intro history ir state current
    obtain ⟨midIR, count, mid, trace, matched, advanced, _⟩ := sim.step _ _ _ _ _ _ current step
    obtain ⟨ir', steps, next, tail, endpoint, reached⟩ := ih matched
    exact ⟨ir', steps + count, next, trace.trans tail, by simpa only [List.append_assoc] using endpoint,
      imageReach_trans advanced reached⟩

/-- Once the compiler constructs the simulation, the full existing goal
    follows for each matched x86 prefix. Checker acceptance is proved by
    the Stage 0 theorem on its exported unit. -/
theorem ImageSimulation.goal [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {start finish : Cfg imageTSO Runner.X86.X} (sim : ImageSimulation output E O start)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : NutzerPflichtA E) (calls : CallSitePflicht E) (posts : PostDeckt E)
    (binding : ForeignVertrag E O) (hardware : HardwareAnnahmenHw O E.Q)
    {events : List Ev} {count : Nat} (run : ProcessPrefix imageTSO (actX L0) start events count finish) :
    ∃ ir steps state, ProcessPrefix imageTSO actI ⟨start.ms, [some t4]⟩ events steps ir ∧
      sim.related events finish ir state ∧ ImageReach output E O (imageSourceStart E) state ∧
      ImageGoalAt output E O state := by
  obtain ⟨ir, steps, state, trace, endpoint, reached⟩ := sim.follow run sim.initial
  refine ⟨ir, steps, state, trace, endpoint, reached, ?_⟩
  exact gabbro_ziel akzeptiertX_pruefer _ E output.fsA output.lsA output.csA accepted duties calls posts O binding
    hardware output.image.passes _ _ (laufzeit_initRuhe E) _ _ reached

/-- The last runner step may advance to the matching source stop. -/
theorem ImageSimulation.terminal [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {start : Cfg imageTSO Runner.X86.X} (sim : ImageSimulation output E O start)
    {events : List Ev} {ending : Ende} {count : Nat}
    (run : Tr imageTSO (actX L0) start events ending count) (stopped : ending ≠ .lauf) :
    ∃ earlier last state, events = earlier ++ last ∧
      ImageReach output E O (imageSourceStart E) state ∧ ImageStopMatches output O state earlier last ending := by
  obtain ⟨boundary, earlier, last, steps, trace, finish, eventsEq, _⟩ := run.split_stop stopped
  obtain ⟨ir, _, state, _, endpoint, reached⟩ := sim.follow trace sim.initial
  obtain ⟨next, moved, matched⟩ := sim.stop earlier boundary ir state last ending endpoint finish stopped
  exact ⟨earlier, last, next, eventsEq, imageReach_trans reached moved, matched⟩

/-- No actual execution of a simulated image ends in a machine fault
    or an unknown instruction. Every terminal step must have a matching
    source-level or explicitly named host outcome. -/
theorem ImageSimulation.no_machine_error [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {start : Cfg imageTSO Runner.X86.X} (sim : ImageSimulation output E O start)
    {events : List Ev} {ending : Ende} {count : Nat}
    (run : Tr imageTSO (actX L0) start events ending count) :
    ending ≠ .fault ∧ ending ≠ .unk := by
  constructor
  · intro fault
    subst ending
    obtain ⟨_, _, _, _, _, matched⟩ := sim.terminal run (by decide)
    obtain ⟨_, _, _, _, impossible, _⟩ := matched
    cases impossible
  · intro unknown
    subst ending
    obtain ⟨_, _, _, _, _, matched⟩ := sim.terminal run (by decide)
    obtain ⟨_, _, _, _, impossible, _⟩ := matched
    cases impossible

/-- B6 for the production Stage 0 emitter. This definition is the claim
    to prove. A successful build fixes the source and model unit before
    universal quantification over the hardware, schedule and run. -/
def Stage0RunnerCorrect [Kern] : Prop :=
  ∀ (source : String) (reserve : Nat) (options : Profil.Options) (bytes : List B),
    irBild source reserve options = .ok bytes →
    ∃ (output : Emitted source reserve options) (E : Einheit (declOf output.compiled.unit)),
      emit source reserve options = .ok output ∧ output.bytes = bytes ∧
      CanonicalSourceProgram output.compiled ∧ ImageModelUnit output E ∧
      akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true ∧
      ∀ (O : Orakel (declOf output.compiled.unit)),
        CallSitePflicht E → ForeignVertrag E O →
        HardwareAnnahmenHw O E.Q → TorOK output.image.Y O → ImageGateAnswers output.image.Y O →
        ImageFutexAnswers → SichtOK O →
        ∀ (start : Cfg imageTSO Runner.X86.X), MappedImage output start →
        ∃ sim : ImageSimulation output E O start,
          (∀ finish events count, ProcessPrefix imageTSO (actX L0) start events count finish →
            ∃ ir steps state, ProcessPrefix imageTSO actI ⟨start.ms, [some t4]⟩ events steps ir ∧
              sim.related events finish ir state ∧ ImageReach output E O (imageSourceStart E) state ∧
              ImageGoalAt output E O state) ∧
          (∀ events ending count, Tr imageTSO (actX L0) start events ending count →
            ending ≠ .fault ∧ ending ≠ .unk ∧
            (ending ≠ .lauf →
              ∃ earlier last state, events = earlier ++ last ∧
                ImageReach output E O (imageSourceStart E) state ∧ ImageStopMatches output O state earlier last ending))

/-- The emitted bytes already carry a checker verdict on their exact
    model. The remaining obligation is the execution simulation. -/
theorem stage0_runner_correct_of_simulation [Kern]
    (simulate : ∀ (source : String) (reserve : Nat) (options : Profil.Options)
        (output : Emitted source reserve options), emit source reserve options = .ok output →
        let E := output.checkedUnit.unit
          ∀ (O : Orakel (declOf output.compiled.unit)),
            CallSitePflicht E → ForeignVertrag E O →
            HardwareAnnahmenHw O E.Q → TorOK output.image.Y O → ImageGateAnswers output.image.Y O →
            ImageFutexAnswers → SichtOK O →
            ∀ (start : Cfg imageTSO Runner.X86.X), MappedImage output start →
              Nonempty (ImageSimulation output E O start)) :
    Stage0RunnerCorrect := by
  intro source reserve options bytes wrote
  obtain ⟨output, emitted, payload, sourceModel, unit, accepted, posts, duties⟩ := irBild_checkImageUnit wrote
  refine ⟨output, output.checkedUnit.unit, emitted, payload, sourceModel, unit, accepted, ?_⟩
  intro O calls binding hardware gate answers futex visibility start mapped
  obtain ⟨sim⟩ := simulate source reserve options output emitted O calls binding hardware gate answers futex visibility start mapped
  exact ⟨sim, fun _ _ _ run => sim.goal accepted duties calls posts binding hardware run,
    fun _ _ _ run => ⟨(sim.no_machine_error run).1, (sim.no_machine_error run).2, sim.terminal run⟩⟩
end Gabbro.Stage0
