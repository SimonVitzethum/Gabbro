module

public import Stage0.Senke.Bild.Ruf.PrologueContinuation
public import Stage0.Senke.Stopp

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildLauf Senke.BildMehr Runner Runner.IR Runner.Beweis Runner.Mach

/-- A memory-only reference through an unfinished terminal instruction.
    The host packet is fixed before any host action is taken. -/
inductive ScopedIRStop [Kern] (reads writes : W → Prop) (request : Req)
    (control : Res T) (actual : Mem) : Prop where
  | approaching {terminal : T} {finish : Mem} {resume : Ans → Res T}
      (phase : ScopedIRMemoryContinuation reads writes terminal finish control actual)
      (decode : RunP (IR.step terminal) finish (.ask (.sys request) resume) finish)
  | requesting {reference finish : Mem} {resume : Ans → Res T}
      (decode : RunP control reference (.ask (.sys request) resume) finish)
      (blind : Blind control)
      (readable : ∀ byte, reference.rd byte = true → reads byte)
      (writable : ∀ byte, reference.wr byte = true → reads byte ∧ writes byte)
      (agreement : MaskedAgreement reads writes reference actual)

theorem ScopedIRStop.of_stop [Kern] {reads writes : W → Prop} {control : Res T}
    {actual middle : Mem} {initial : T} {status : Nat}
    (within : ∀ byte, writes byte → reads byte) (blind : Blind control)
    (first : RunM control (maskMemory reads writes actual) initial middle)
    (reference : MemoryStopReference initial middle status) :
    ∃ request, request.nr = 231 ∧ request.a1 = BitVec.ofNat 64 status ∧
      ScopedIRStop reads writes request control actual := by
  obtain ⟨_, terminal, finish, request, _, executed, decoded, number, code⟩ := reference
  exact ⟨request, number, code, .approaching
    (ScopedIRMemoryContinuation.of_mask within blind (IRMemoryContinuation.of_instruction first executed)) decoded⟩

theorem ScopedIRStop.transport [Kern] {reads writes : W → Prop} {request : Req}
    {control : Res T} {actual next : Mem} (phase : ScopedIRStop reads writes request control actual)
    (read : ∀ byte, reads byte → next.b byte = actual.b byte ∧ next.rd byte = actual.rd byte)
    (write : ∀ byte, writes byte → next.wr byte = actual.wr byte) :
    ScopedIRStop reads writes request control next := by
  cases phase with
  | approaching phase decode => exact .approaching (phase.transport read write) decode
  | requesting decode blind readable writable agreement =>
    exact .requesting decode blind readable writable
      ⟨fun byte allowed =>
        ⟨(agreement.1 byte allowed).1.trans (read byte allowed).1.symm,
          (agreement.1 byte allowed).2.trans (read byte allowed).2.symm⟩,
        fun byte allowed => (agreement.2 byte allowed).trans (write byte allowed).symm⟩

theorem ScopedIRStop.decode [Kern] {reads writes : W → Prop} {request : Req}
    {pointer : T} {actual : Mem} (phase : ScopedIRStop reads writes request (.next pointer) actual) :
    ScopedIRStop reads writes request (IR.step pointer) actual := by
  cases phase with
  | approaching phase packet =>
    rcases phase.decode with ⟨atTerminal, memory, _⟩ | continued
    · have decode := packet
      rw [← atTerminal, ← memory] at decode
      exact .requesting decode (blind_step _) phase.scope.readable phase.scope.writable phase.scope.agrees
    · obtain ⟨remaining⟩ := continued
      exact .approaching remaining packet
  | requesting packet => cases packet

theorem ScopedIRStop.answer [Kern] {reads writes : W → Prop} {request : Req}
    {thread : Nat} {before after : imageTSO.St} {operation : Op} {resume : Ans → Res T} {answer : Ans}
    (phase : ScopedIRStop reads writes request (.ask operation resume) (before.1.view thread))
    (ordinary : istSpeicherOp operation = true)
    (response : imageTSO.ans before thread operation answer after) :
    ScopedIRStop reads writes request (resume answer) (after.1.view thread) := by
  cases phase with
  | approaching phase packet =>
    obtain ⟨remaining⟩ := phase.answer response
    exact .approaching remaining packet
  | requesting decoded blind readable writable agreement =>
    cases decoded with
    | refl => cases ordinary
    | @ask _ _ _ _ _ expected _ responseAtReference remaining =>
      cases expected with
      | none =>
        rw [blind.missing] at remaining
        cases remaining
      | some words =>
        obtain ⟨same, agrees⟩ := tso_scoped_memory_response blind readable writable agreement ordinary
          responseAtReference response.1
        have permissions := memAns_nurIn responseAtReference
        exact .requesting (same.symm ▸ remaining) (blind.weiter answer)
          (fun byte granted => readable byte (by simpa only [permissions.rd] using granted))
          (fun byte granted => writable byte (by simpa only [permissions.wr] using granted)) agrees

theorem ScopedIRStop.packet [Kern] {reads writes : W → Prop} {request observed : Req}
    {resume : Ans → Res T} {actual : Mem}
    (phase : ScopedIRStop reads writes request (.ask (.sys observed) resume) actual) :
    observed = request := by
  cases phase with
  | approaching phase _ =>
    obtain ⟨_, _, _, first, _⟩ := phase.memoryOnly
    cases first with
    | ask impossible _ => cases impossible
  | requesting decoded =>
    cases decoded with
    | refl => rfl
    | ask impossible _ => cases impossible

private theorem answered_memory_operation {memory next : Mem} {operation : Op} {reply : Ans}
    (answered : memAns memory operation = some (reply, next)) : istSpeicherOp operation = true := by
  cases operation <;> first | rfl | cases answered

theorem ScopedIRStop.operation [Kern] {reads writes : W → Prop} {request : Req}
    {operation : Op} {resume : Ans → Res T} {actual : Mem}
    (phase : ScopedIRStop reads writes request (.ask operation resume) actual) :
    istSpeicherOp operation = true ∨ operation = .sys request := by
  cases phase with
  | approaching phase _ =>
    obtain ⟨_, _, _, first, _⟩ := phase.memoryOnly
    cases first with
    | ask answered _ => exact .inl (answered_memory_operation answered)
  | requesting decoded =>
    cases decoded with
    | refl => exact .inr rfl
    | ask answered _ => exact .inl (answered_memory_operation answered)

theorem ScopedIRStop.not_ended [Kern] {reads writes : W → Prop} {request : Req}
    {control : Res T} {memory : Mem} (phase : ScopedIRStop reads writes request control memory) :
    Runner.Mach.Res.ende control = none := by
  cases control with
  | next | ask => rfl
  | fault | unk =>
    cases phase with
    | approaching phase _ => exact (show False from phase.memoryOnly).elim
    | requesting run => cases run

private theorem scope_of_reference_write {writes : W → Prop} {address value : W}
    {resume : Ans → Res T} {endControl : Res T} {reference finish : Mem}
    (tree : RunP (.ask (.wr address value) resume) reference endControl finish)
    (blind : Blind (.ask (.wr address value) resume))
    (written : ∀ byte, reference.wr byte = true → writes byte)
    (advance : endControl ≠ .ask (.wr address value) resume) (healthy : endControl ≠ .fault) :
    ∀ byte, fenster address byte → writes byte := by
  cases tree with
  | refl => exact (advance rfl).elim
  | @ask _ _ _ _ _ answer _ response tail =>
    cases answer with
    | none =>
      rw [blind.missing] at tail
      cases tail
      exact (healthy rfl).elim
    | some words =>
      rw [memAns_wr] at response
      split at response
      · rename_i stored
        rw [wr64_eq] at stored
        split at stored
        · rename_i allowed
          intro byte inside
          have permission := Mem.all_spec allowed (j := (byte - address).toNat) inside
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm address, BitVec.sub_add_cancel] at permission
          exact written byte permission
        · cases stored
      · cases response

private theorem reference_until_next {r : Res T} {start finish : Mem} {target : T}
    (executed : RunM r start target finish) : RunP r start (.next target) finish := by
  induction executed with
  | next => exact .refl _ _
  | ask answered _ ih => exact .ask answered ih

/-- Any store remaining on the emitted terminal path stays in the
    same write window that certified the original lowered instruction. -/
theorem ScopedIRStop.store_window [kernel : Kern] {reads writes : W → Prop} {request : Req}
    {address word : W} {resume : Ans → Res T} {memory : Mem}
    (phase : ScopedIRStop reads writes request (.ask (.wr address word) resume) memory) :
    ∀ byte, fenster address byte → writes byte := by
  cases phase with
  | approaching phase _ =>
    obtain ⟨_, _, _, head, _⟩ := phase.memoryOnly
    exact scope_of_reference_write (reference_until_next head) phase.scope.blind
      (fun byte permitted => (phase.scope.writable byte permitted).2) (by intro impossible; cases impossible)
      (by intro impossible; cases impossible)
  | requesting decoded blind _ writable _ =>
    exact scope_of_reference_write decoded blind (fun byte permitted => (writable byte permitted).2)
      (by intro impossible; cases impossible) (by intro impossible; cases impossible)

theorem ScopedIRStop.blind [Kern] {reads writes : W → Prop} {request : Req}
    {control : Res T} {memory : Mem} (phase : ScopedIRStop reads writes request control memory) :
    Blind control := by
  cases phase with
  | approaching phase _ => exact phase.scope.blind
  | requesting _ blind => exact blind

/-- An ordinary response on the way to a group exit is a memory operation. -/
theorem ScopedIRStop.answer_before_exit [Kern] {reads writes : W → Prop} {request : Req}
    {thread : Nat} {before after : imageTSO.St} {operation : Op} {resume : Ans → Res T} {reply : Ans}
    (phase : ScopedIRStop reads writes request (.ask operation resume) (before.1.view thread))
    (number : request.nr = 231) (ordinary : operation.special = false)
    (answered : imageTSO.ans before thread operation reply after) :
    ScopedIRStop reads writes request (resume reply) (after.1.view thread) := by
  rcases phase.operation with memory | terminal
  · exact phase.answer memory answered
  · have special : operation.special = true := by
      rw [terminal]
      simp only [Op.special, number, show ((231 : W).toNat == NR_EXIT_GROUP) = true from rfl,
        Bool.or_true, Bool.true_or]
    exact Bool.noConfusion (special.symm.trans ordinary)

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

def Emitted.CloneRefusal (output : Emitted src reserve options) (control : Res T) (memory : Mem) : Prop :=
  ∃ request, request.nr = 231 ∧ request.a1 = BitVec.ofNat 64 cloneCode ∧
    ScopedIRStop (imageRootReads output 0) (imageStackFootprint output 0) request control memory

theorem Emitted.CloneRefusal.transport {control : Res T} {current next : Mem}
    (phase : output.CloneRefusal control current)
    (keeps : BildMehr.GleichAuf (imageRootReads output 0) next current) : output.CloneRefusal control next := by
  obtain ⟨request, number, status, scope⟩ := phase
  exact ⟨request, number, status, scope.transport
    (fun byte inside => ⟨(keeps byte inside).1, (keeps byte inside).2.1⟩)
    (fun byte inside => (keeps byte (.inl inside)).2.2)⟩

theorem Emitted.CloneRefusal.begin {pointer : T} {memory : Mem}
    (phase : output.CloneRefusal (.next pointer) memory) : output.CloneRefusal (IR.step pointer) memory := by
  obtain ⟨request, number, status, scope⟩ := phase
  exact ⟨request, number, status, scope.decode⟩

theorem Emitted.CloneRefusal.answer {before after : imageTSO.St} {operation : Op}
    {resume : Ans → Res T} {reply : Ans}
    (phase : output.CloneRefusal (.ask operation resume) (before.1.view 0))
    (ordinary : operation.special = false) (answered : imageTSO.ans before 0 operation reply after) :
    output.CloneRefusal (resume reply) (after.1.view 0) := by
  obtain ⟨request, number, status, scope⟩ := phase
  exact ⟨request, number, status, scope.answer_before_exit number ordinary answered⟩

/-- An observed rejection retains its original GX state through the
    private result check and accounts for the exact terminal packet. -/
def ImageRejectedContinuation (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (history : List Ev) (state : FadenMaschine (declOf output.compiled.unit).mitRuhe)
    (thread : Nat) (control : Res T) (memory : Mem) : Prop :=
  ∃ site call answer exit, ImageReach output E O (imageSourceStart E) site ∧ ImageReach output E O site state ∧
    state.m.faeden thread = site.m.faeden thread ∧ state.lebt thread = true ∧
    (history.filter (fun event => event.1 == thread)).getLast? = some (thread, call, answer) ∧
    ImageRejectedGate output O site (thread, call, answer) ∧
    exit.nr = 231 ∧ exit.a1 = 110 ∧
    ScopedIRStop (imageRootReads output thread) (imageStackFootprint output thread) exit control memory

theorem ImageRejectedContinuation.of_reply {history state thread call answer exit control memory}
    (rejected : ImageRejectedGate output O state (thread, call, answer))
    (reached : ImageReach output E O (imageSourceStart E) state)
    (number : exit.nr = 231) (status : exit.a1 = 110)
    (scope : ScopedIRStop (imageRootReads output thread) (imageStackFootprint output thread) exit control memory) :
    ImageRejectedContinuation output E O (history ++ [(thread, call, answer)]) state thread control memory := by
  have alive : state.lebt thread = true := by
    obtain ⟨_, _, _, _, _, _, alive, _⟩ := rejected
    exact alive
  refine ⟨state, call, answer, exit, reached, .start, rfl, alive, ?_, rejected, number, status, scope⟩
  apply List.getLast?_eq_some_iff.mpr
  refine ⟨history.filter (fun event => event.1 == thread), ?_⟩
  simp only [List.filter_append, List.filter_cons, List.filter_nil, beq_self_eq_true, if_true]

theorem ImageRejectedContinuation.transport {history events state next thread control current memory}
    (phase : ImageRejectedContinuation output E O history state thread control current)
    (advanced : ImageReach output E O state next)
    (retained : next.m.faeden thread = state.m.faeden thread)
    (alive : next.lebt thread = true)
    (quiet : events.filter (fun event : Ev => event.1 == thread) = [])
    (keeps : BildMehr.GleichAuf (imageRootReads output thread) memory current) :
    ImageRejectedContinuation output E O (history ++ events) next thread control memory := by
  obtain ⟨site, call, answer, exit, original, reached, same, _, latest, rejected, number, status, scope⟩ := phase
  refine ⟨site, call, answer, exit, original, imageReach_trans reached advanced, retained.trans same, alive, ?_,
    rejected, number, status, scope.transport
      (fun byte inside => ⟨(keeps byte inside).1, (keeps byte inside).2.1⟩)
      (fun byte inside => (keeps byte (.inl inside)).2.2)⟩
  simpa only [List.filter_append, quiet, List.append_nil] using latest

theorem ImageRejectedContinuation.begin {history state thread pointer memory}
    (phase : ImageRejectedContinuation output E O history state thread (.next pointer) memory) :
    ImageRejectedContinuation output E O history state thread (IR.step pointer) memory := by
  obtain ⟨site, call, answer, exit, original, reached, head, alive, recorded, rejected, number, status, scope⟩ := phase
  exact ⟨site, call, answer, exit, original, reached, head, alive, recorded, rejected, number, status, scope.decode⟩

theorem ImageRejectedContinuation.keep_view {history state thread control before after}
    (phase : ImageRejectedContinuation output E O history state thread control before)
    (stable : GleichAuf (imageRootReads output thread) after before) :
    ImageRejectedContinuation output E O history state thread control after := by
  have alive : state.lebt thread = true := by
    obtain ⟨_, _, _, _, _, _, _, alive, _⟩ := phase
    exact alive
  simpa only [List.append_nil] using phase.transport (events := []) .start rfl alive rfl stable

theorem ImageRejectedContinuation.not_ended {history state thread control memory}
    (phase : ImageRejectedContinuation output E O history state thread control memory) :
    Runner.Mach.Res.ende control = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, scope⟩ := phase
  exact scope.not_ended

theorem ImageRejectedContinuation.answer {history state thread before after operation resume reply}
    (phase : ImageRejectedContinuation output E O history state thread (.ask operation resume) (before.1.view thread))
    (ordinary : operation.special = false) (answered : imageTSO.ans before thread operation reply after) :
    ImageRejectedContinuation output E O history state thread (resume reply) (after.1.view thread) := by
  obtain ⟨site, call, answer, exit, original, reached, head, alive, recorded, rejected, number, status, scope⟩ := phase
  exact ⟨site, call, answer, exit, original, reached, head, alive, recorded, rejected, number, status,
    scope.answer_before_exit number ordinary answered⟩

/-- A process stop uses the current GX path, or the reached call site of
    the issuing thread's last observed, undecodable hardware answer. -/
def ImageTerminalMatch (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (current : FadenMaschine (declOf output.compiled.unit).mitRuhe)
    (history last : List Ev) (ending : Ende) : Prop :=
  (∃ next, ImageReach output E O current next ∧ ImageStopMatches output O next history last ending) ∨
  (∃ site thread call answer exit,
    ImageReach output E O (imageSourceStart E) site ∧ ImageReach output E O site current ∧
    current.m.faeden thread = site.m.faeden thread ∧ current.lebt thread = true ∧
    (history.filter (fun event => event.1 == thread)).getLast? = some (thread, call, answer) ∧
    ImageRejectedGate output O site (thread, call, answer) ∧
    exit.nr.toNat = NR_EXIT_GROUP ∧ exit.a1 = 110 ∧ last = [(thread, exit, none)] ∧ ending = .exit exit.a1)

/-- The group exit is justified by the reached call that received the
    rejected word. Later GX steps of other threads retain that evidence. -/
theorem ImageRejectedContinuation.terminal {history state ir thread request resume}
    (phase : ImageRejectedContinuation output E O history state thread (.ask (.sys request) resume) (ir.ms.1.view thread))
    (running : ir.ths[thread]? = some (some (.ask (.sys request) resume)))
    (goal : ImageGoalAt output E O state) :
    Tr imageTSO actI ir [(thread, request, none)] (.exit request.a1) 1 ∧
      ImageTerminalMatch output E O state history [(thread, request, none)] (.exit request.a1) ∧
      ImageGoalAt output E O state := by
  obtain ⟨site, call, answer, exit, original, reached, head, alive, latest, rejected, number, status, scope⟩ := phase
  have same := scope.packet
  subst exit
  have group : request.nr.toNat = NR_EXIT_GROUP := by rw [number]; rfl
  exact ⟨.exitGroup running rfl group,
    .inr ⟨site, thread, call, answer, request, original, reached, head, alive, latest, rejected, group, status, rfl, rfl⟩,
    goal⟩

/-- The negative response of the real clone installs the emitted
    refusal path before it takes any more memory answers. -/
theorem Emitted.clone_refusal_of_observation
    {history before after state index id extra}
    (unit : ImageModelUnit output E) (declared : index < output.starts.length)
    (refused : id.toInt < 0)
    (observed : ProcessStep imageTSO actI before [(0, cloneReq, some (id, extra))] after) :
    let parent : T := ⟨BitVec.ofNat 64 (codeBase + 16 * (10 * index + 2)), BitVec.ofNat 64 output.image.fp0⟩
    let child : T := ⟨BitVec.ofNat 64 (codeBase + 16 * (10 * output.starts.length + startLen + startLen * index)),
      BitVec.ofNat 64 (output.image.fp0 + 8 * (output.image.Ks * (index + 1)))⟩
    let control : Res T := .ask (.sys cloneReq) fun answer => opt answer fun pair =>
      if pair.1 = 0 then .next child else ret1 parent pair.1
    before.ths[0]? = some (some control) →
    ImageRootPhase output E history (before.ms.1.view 0) 0 control state →
    after.ths[0]? = some (some (ret1 parent id)) ∧ output.CloneRefusal (ret1 parent id) (after.ms.1.view 0) := by
  intro parent child control waiting stub
  have main : E.starts[0]? = some ⟨output.compiled.main, output.args⟩ := by rw [unit.starts]; rfl
  have pastLoader : control ≠ t4 := by
    intro same
    have impossible : Op.sys cloneReq = Op.rd 8 (BitVec.ofNat 64 Runner.Prog.IMG) := (Res.ask.inj same).1
    cases impossible
  obtain ⟨code, frame, _⟩ := stub.payload main (.inr pastLoader)
  obtain ⟨store, _, guard⟩ := output.clone_scoped_reference (id := id) declared code frame
  have parentAddress : (⟨BitVec.ofNat 64 (codeBase + 16 * (10 * index)) + BitVec.ofNat 64 (16 * 2),
      BitVec.ofNat 64 output.image.fp0⟩ : T) = parent := by
    dsimp only [parent]
    rw [← BitVec.ofNat_add, Nat.mul_add, Nat.add_assoc]
  rw [parentAddress] at store guard
  have exactAfter := (image_clone_response waiting observed).2
  rw [ite_eq_right (not_lt_of_ge refused.le), List.append_nil] at exactAfter
  rw [exactAfter]
  exact ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp waiting).1,
    ScopedIRStop.of_stop (fun _ inside => .inl inside) (blind_ret1 parent id) store (guard refused.le)⟩

/-- The emitted refusal can stop only with the exact named group exit.
    The previous host event of the parent supplies the negative reply. -/
theorem Emitted.CloneRefusal.terminal {history before state request resume id extra}
    (phase : output.CloneRefusal (.ask (.sys request) resume) (before.ms.1.view 0))
    (active : before.ths[0]? = some (some (.ask (.sys request) resume)))
    (last : (history.filter (fun event => event.1 == 0)).getLast? = some (0, cloneReq, some (id, extra)))
    (refused : id.toInt < 0) :
    Tr imageTSO actI before [(0, request, none)] (.exit request.a1) 1 ∧
      ImageStopMatches output O state history [(0, request, none)] (.exit request.a1) := by
  obtain ⟨terminal, number, status, proof⟩ := phase
  have same := proof.packet
  subst terminal
  have exits : request.nr.toNat = NR_EXIT_GROUP := by rw [number]; rfl
  obtain ⟨prior, recorded⟩ := List.getLast?_eq_some_iff.mp last
  exact ⟨.exitGroup active rfl exits, 0, request, rfl, exits, rfl,
    .inr (.inr (.inr (.inl ⟨rfl, status, prior, id, extra, recorded, refused⟩)))⟩

end Gabbro.Stage0
