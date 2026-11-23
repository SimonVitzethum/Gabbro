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
  rcases scope.operation with memory | terminal
  · exact ⟨request, number, status, scope.answer memory answered⟩
  · have special : operation.special = true := by
      rw [terminal]
      simp only [Op.special, number, show ((231 : W).toNat == NR_EXIT_GROUP) = true from rfl,
        Bool.or_true, Bool.true_or]
    exact Bool.noConfusion (special.symm.trans ordinary)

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
