module

public import Stage0.Senke.Bild.Ruf.Entry.Control
import Stage0.Senke.Anweisung.Bindung.TorLaufa
import Stage0.Senke.Anweisung.Bindung.Answer
import Stage0.Senke.Bild.Emitted
import Stage0.Senke.Bild.Ruf.GateTrace
import Stage0.Senke.Welt.Spans.IdleValue
import Grammatik.Nebenlaeufigkeit.Sperren.Ruhe.MitRuheSperre.Teil1
import Grammatik.Zielsatz.Eigenschaften.NeverAsm
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [kernel : Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

/-- At an actual scalar gate observation the registered solo run fixes
    the full packet, decoding memory, and the continuation that will
    receive the reply. -/
theorem ImageRegisteredBody.scalar_packet {history ir state thread request resume}
    (body : ImageRegisteredBody output E O history ir state thread (.ask (.sys request) resume))
    {routine : (declOf output.compiled.unit).mitRuhe.Ax} {gate : TorB}
    {Γ : Ctx} {Λ : List (Gabbro.Grammatik.Res (declOf output.compiled.unit).mitRuhe)}
    {arguments : Args (declOf output.compiled.unit).mitRuhe Γ Λ
      ((declOf output.compiled.unit).mitRuhe.aparams routine)}
    {env : Env (declOf output.compiled.unit).mitRuhe Γ} {world : World (declOf output.compiled.unit).mitRuhe}
    {slots limit base reserved top : Nat} {code : List II} :
    let position := body.positions thread
    let layout := position.B.L
    let arity := ((declOf output.compiled.unit).mitRuhe.aparams routine).length
    let next := position.start.pc + BitVec.ofNat 64 (16 * (code.length + (6 - arity))) + 16 + 16
    lowR layout arguments (base + 1) reserved = some (code, top) →
    torGut gate arity = true → max top (base + 7) ≤ limit →
    WIn layout position.start.fp limit slots →
    PreS layout position.mb position.start.pc position.start.fp slots base
      (torCode gate.nr base arity code) env reserved →
    WeltAt position.mb layout world →
    request.nr = BitVec.ofNat 64 gate.nr ∧ ArgsW layout (reqArg request) (evalArgs world arguments world env) ∧
      (∀ i, arity ≤ i → i < 6 → reqArg request i = 0) ∧ WeltAt body.snapshot.m layout world ∧
      Agree position.start.fp base limit position.mb body.snapshot.m ∧
      resume = (fun answer => opt answer fun reply =>
        wr64 (slot position.start.fp (BitVec.ofNat 64 base)) reply.1 ⟨next, position.start.fp⟩) := by
  intro position layout arity next lowered transport fits space frame represented
  let execute := @torPlain_request kernel.withoutSyscalls
  obtain ⟨memory, packet, completed, frameAtCall, pending, number, operands, unused, worldAtCall⟩ :=
    execute lowered transport fits space frame represented
  obtain ⟨control, sameMemory⟩ := body.host_run.terminal_exact completed pending
  obtain ⟨samePacket, sameResume⟩ := Res.ask.inj control
  have exactPacket := Op.sys.inj samePacket
  subst packet
  exact ⟨number, operands, unused, sameMemory.symm ▸ worldAtCall, sameMemory.symm ▸ frameAtCall, sameResume⟩

/-- A registered plain binding recovers its scalar host packet directly
    from the successful lowering of the source end block. -/
theorem ImageRegisteredBody.scalar_bindAxiom_packet {history ir state thread request resume}
    (body : ImageRegisteredBody output E O history ir state thread (.ask (.sys request) resume))
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe}
    {issuer stack rootArgs entry available callees l Γ Λ τ}
    {routine : (declOf output.compiled.unit).mitRuhe.Ax} {gate : TorB}
    {arguments : Args (declOf output.compiled.unit).mitRuhe Γ Λ
      ((declOf output.compiled.unit).mitRuhe.aparams routine)}
    {he : (declOf output.compiled.unit).mitRuhe.aerg routine = some τ} {hw hg hd hgd}
    {rest : Endblock _ (vertragVon _ B.f) l (τ :: Γ) Λ}
    {pc : W} {memory : Mem} {view world env}
    (position : body.positions thread = MLage.atBoundary B issuer stack rootArgs entry available callees
      (.bindAxiom routine arguments he hw hg hd hgd rest) pc memory view world env)
    (scalar : ptrParam ((declOf output.compiled.unit).mitRuhe.aparams routine) = none)
    (noArea : usesArea B.L routine = false) (selected : B.L.tor routine = some gate) :
    let observed := world.lese Λ arguments.orte
    torGut gate ((declOf output.compiled.unit).mitRuhe.aparams routine).length = true ∧
      (declOf output.compiled.unit).mitRuhe.agruende routine = 0 ∧
      request.nr = BitVec.ofNat 64 gate.nr ∧ ArgsW B.L (reqArg request) (evalArgs observed arguments observed env) ∧
      (∀ i, ((declOf output.compiled.unit).mitRuhe.aparams routine).length ≤ i → i < 6 → reqArg request i = 0) ∧
      WeltAt body.snapshot.m B.L observed ∧
      (mitSpeicher state.m world.speicher).foreignCallKey thread = some (foreignCallKey routine arguments world env) ∧
      ∃ code top check, lowR B.L arguments (frei Γ B.reserved + 1) B.reserved = some (code, top) ∧
        chkC (some τ) (frei Γ B.reserved) = some check ∧ frei Γ B.reserved + 10 ≤ B.Ks ∧
        let next := pc + BitVec.ofNat 64
          (16 * (code.length + (6 - ((declOf output.compiled.unit).mitRuhe.aparams routine).length))) + 16 + 16
        PreS B.L body.snapshot.m next B.fp B.Ks (frei Γ B.reserved) check env B.reserved ∧
        resume = (fun answer => opt answer fun reply =>
          wr64 (slot B.fp (BitVec.ofNat 64 (frei Γ B.reserved))) reply.1 ⟨next, B.fp⟩) := by
  intro observed
  have boundary := body.related.lage thread body.snapshot body.present
  rw [position] at boundary
  obtain ⟨log, retained⟩ := body.source_end position
  have sourceHead : ZustandG (mitSpeicher state.m world.speicher) thread stack B.f rootArgs entry log env
      (.ende (.bindAxiom routine arguments he hw hg hd hgd rest)) world :=
    ⟨retained, rfl⟩
  have key : (mitSpeicher state.m world.speicher).foreignCallKey thread = some (foreignCallKey routine arguments world env) := by
    unfold RufMaschineG.foreignCallKey
    rw [sourceHead.welt, sourceHead.1]
    rfl
  let base := frei Γ B.reserved
  have beginning : B.RandIR (.bindAxiom routine arguments he hw hg hd hgd rest) pc memory world env := boundary.rand.1
  obtain ⟨_, _, lowered, bound, _, decoded, _, _, _, represented, _, _⟩ := beginning
  simp only [lowEnd, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at lowered
  obtain ⟨⟨callCode, callTop⟩, call, ⟨tailCode, tailTop⟩, tail, rfl, rfl⟩ := lowered
  simp only [plainForeignC, noArea, Bool.false_eq_true, ite_false, bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq, Prod.mk.injEq] at call
  obtain ⟨⟨packetCode, packetTop⟩, packet, checkCode, checked, rfl, rfl⟩ := call
  simp only [torC0] at packet
  split at packet
  · rename_i noReasons
    simp only [torC, selected, scalar] at packet
    split at packet
    · rename_i transport
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at packet
      obtain ⟨⟨argumentCode, argumentTop⟩, argumentsLowered, rfl, rfl⟩ := packet
      have pre := decoded.left.left
      have ready := body.scalar_packet (code := argumentCode) (base := base) (top := argumentTop) (limit := B.Ks)
        (slots := B.K) (gate := gate) (arguments := arguments) (env := env) (world := observed) (reserved := B.reserved)
      rw [position] at ready
      obtain ⟨number, operands, zeros, worldAtCall, kept, control⟩ :=
        ready argumentsLowered transport.1 (by omega) boundary.geometry pre represented
      have complete : PreS B.L memory pc B.fp B.K base
          (torCode gate.nr base ((declOf output.compiled.unit).mitRuhe.aparams routine).length argumentCode ++
            (checkCode ++ tailCode)) env B.reserved := by
        simpa only [List.append_assoc] using decoded
      have afterPacket := Pre.nextW boundary.geometry complete
        (agreeW_of (Agree.widen kept boundary.geometry.ks)) (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_trans (by omega : base ≤ B.Ks) boundary.geometry.ks)
      have checkPre := afterPacket.left
      rw [torCode_len, ← pc_add16, ← pc_add16] at checkPre
      have localFrame : PreS B.L body.snapshot.m _ B.fp B.Ks base checkCode env B.reserved :=
        ⟨checkPre.ctx, boundary.geometry.ks.trans_lt checkPre.small, frameOK_sub checkPre.frame boundary.geometry.ks,
          checkPre.code, codeFar_sub2 checkPre.far boundary.geometry.ks, checkPre.env, trivial, wstab_true _ _⟩
      exact ⟨transport.1, noReasons, number, operands, zeros, worldAtCall, key,
        argumentCode, argumentTop, checkCode, argumentsLowered, by rw [← he]; exact checked,
        by omega, localFrame, control⟩
    · cases packet
  · cases packet


/-- An actual answer to a registered scalar binding yields the matching
    typed gate event and preserves the bytes outside the issuer's private
    footprint and language world. -/
theorem ImageRegisteredBody.scalar_bindAxiom_answer {history ir state thread request resume}
    (body : ImageRegisteredBody output E O history ir state thread (.ask (.sys request) resume))
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe}
    {issuer stack rootArgs entry available callees l Γ Λ τ}
    {routine : (declOf output.compiled.unit).Ax} {gate : TorB}
    {arguments : Args (declOf output.compiled.unit).mitRuhe Γ Λ
      ((declOf output.compiled.unit).mitRuhe.aparams routine)}
    {he : (declOf output.compiled.unit).mitRuhe.aerg routine = some τ} {hw hg hd hgd}
    {rest : Endblock _ (vertragVon _ B.f) l (τ :: Γ) Λ}
    {pc : W} {memory : Mem} {view world env}
    (position : body.positions thread = MLage.atBoundary B issuer stack rootArgs entry available callees
      (.bindAxiom routine arguments he hw hg hd hgd rest) pc memory view world env)
    (scalar : ptrParam ((declOf output.compiled.unit).aparams routine) = none)
    (scalarIdle : ptrParam ((declOf output.compiled.unit).mitRuhe.aparams routine) = none)
    (noArea : usesArea B.L routine = false) (selected : B.L.tor routine = some gate)
    (represented : WeltAt (ir.ms.1.view thread) B.L world)
    (answers : ImageGateAnswers output.image.Y O)
    {answer : Ans} {after : Cfg imageTSO (Res T)}
    (observedStep : ProcessStep imageTSO actI ir [(thread, request, answer)] after)
    (held : Grammatik.HeldIn Λ (offen world.spur)) (oracle : GutO O.mitRuhe)
    (carriers : ∀ carrier, ¬ GeteiltV (D := declOf output.compiled.unit) E.P E.ws carrier →
      TraegerGleich world.speicher state.m.speicher carrier)
    (returns : let read := world.lese Λ arguments.orte
      (axiomAntwort O.mitRuhe routine read (evalArgs read arguments read env)).2.isSome = true) :
    let input := foreignCallKey (D := (declOf output.compiled.unit).mitRuhe) routine arguments world env
    (∃ next, ImageReach output E O state next ∧ ImageGateEvent output E O state next after (thread, request, answer)) ∧
    KernW output.image.Y (ir.ms.1.view thread) (after.ms.1.view thread) ∧
    WeltAt (after.ms.1.view thread) output.image.Y.withIdle (O.mitRuhe.wirkt routine input.2.1 input.2.2).1 ∧
    (∃ code top word extra value, lowR B.L arguments (frei Γ B.reserved + 1) B.reserved = some (code, top) ∧
      answer = some (word, extra) ∧
      einpassenErg O.mitRuhe.zeiger ((declOf output.compiled.unit).mitRuhe.aerg routine) word.toInt = some value ∧
      let next := pc + BitVec.ofNat 64
        (16 * (code.length + (6 - ((declOf output.compiled.unit).mitRuhe.aparams routine).length))) + 16 + 16
      after.ths[thread]? = some (some (wr64 (slot B.fp (BitVec.ofNat 64 (frei Γ B.reserved))) word ⟨next, B.fp⟩))) ∧
    ∀ footprint, PrivateBuffers footprint ir.ms.1 →
      GleichAuf (fun byte => ¬ footprint thread byte ∧ ¬ InWelt output.image.Y byte) ir.ms.1.m after.ms.1.m := by
  intro input
  obtain ⟨transport, noReasons, number, registers, unused, _, key, code, top, _, lowered, _, _, _, resumeAt⟩ :=
    body.scalar_bindAxiom_packet position scalarIdle noArea selected
  have program := body.related.prog thread body.snapshot body.present
  rw [position] at program
  have layout : B.L = output.image.Y.withIdle := program.2.2.2
  have index := (body.indices thread body.snapshot body.present).1
  rw [position] at index
  change issuer = thread at index
  have runnable := body.related.lebtG thread body.snapshot body.present
  rw [position] at runnable
  change state.lebt issuer = true ∧ state.wartet issuer = [] at runnable
  rw [index] at runnable
  obtain ⟨log, active⟩ := body.source_end position
  let root : RufFadenG (declOf output.compiled.unit).mitRuhe :=
    ⟨stack, ⟨B.f, rootArgs, entry, ⟨l, Γ, Λ, env, .ende (.bindAxiom routine arguments he hw hg hd hgd rest)⟩⟩,
      world.spur, log⟩
  change state.m.faeden thread = root at active
  have sourceWorld : (mitSpeicher state.m world.speicher).weltVon thread = world := by
    change world.speicher.welt (state.m.faeden thread).spur = world
    rw [active]
    exact Speicher.welt_speicher world
  obtain ⟨next, reached, observed⟩ := image_bindAxiom_source (output := output) (E := E) (O := O)
    (routine := routine) (arguments := arguments) (rest := rest) active rfl runnable.1 runnable.2
    (by rw [active]; exact held) oracle world.speicher carriers (by rw [sourceWorld]; exact returns)
  let σ := worldZ input.2.1
  let ρ := envZ (Γ := (declOf output.compiled.unit).aparams routine) input.2.2
  have worldEq : worldR σ = input.2.1 := worldR_worldZ _
  have argsEq : envR ρ = input.2.2 := envR_envZ _
  have gateAt : output.image.Y.tor routine = some gate := by rw [layout] at selected; exact selected
  have gateFits : gate.nr < 2 ^ 64 := by
    have width := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp transport).2).1
    have bounded := of_decide_eq_true (Bool.and_eq_true_iff.mp width).2
    change (gate.nr : Int) < 2 ^ 31 at bounded
    omega
  have returning : (declOf output.compiled.unit).aerg routine ≠ some .never := by
    intro never
    have neverIdle : (declOf output.compiled.unit).mitRuhe.aerg routine = some .never := by
      change ((declOf output.compiled.unit).aerg routine).map tyR = some .never
      rw [never]
      rfl
    let read := world.lese Λ arguments.orte
    let args := evalArgs read arguments read env
    have cannotDecode := axiomAntwort_never_keine O.mitRuhe routine neverIdle
      (read.fragt (.inl routine)) args
    change (axiomAntwort O.mitRuhe routine read args).2.isSome = true at returns
    simp only [axiomAntwort, Boundary.Check.trivial_requiredB, Bool.false_eq_true, ite_false,
      cannotDecode, Option.isSome_none] at returns
  have ordinary := output.returning_gate_ordinary (output.image_tor ▸ gateAt) returning gateFits number
  obtain ⟨⟨actualResume, running, counts, origin⟩, _⟩ := image_step_host_origin observedStep
  have sameResume : actualResume = resume :=
    (Res.ask.inj (Option.some.inj (Option.some.inj (running.symm.trans body.running)))).2
  subst actualResume
  have answered : imageTSO.ans ir.ms thread (.sys request) answer after.ms := by
    rcases origin with ⟨_, exit, _⟩ | answered
    · simp only [Op.special, exit, beq_self_eq_true, Bool.true_or] at ordinary; cases ordinary
    · exact answered
  have endpoint : (⟨after.ms, ir.ths.set thread (some (resume answer))⟩ : Cfg imageTSO (Res T)) = after := by
    cases after
    congr
    exact (counts ordinary).symm
  have width : ((declOf output.compiled.unit).mitRuhe.aparams routine).length =
      ((declOf output.compiled.unit).aparams routine).length := List.length_map _
  have packetArgs : ArgsW output.image.Y (reqArg request) ρ := by
    apply (ArgsW.withIdle_iff ρ _).mp
    rw [argsEq, ← layout]
    exact registers
  have packetWorld : WeltAt (ir.ms.1.view thread) output.image.Y σ := by
    apply WeltAt.withIdle_iff.mp
    rw [worldEq, ← layout]
    exact represented
  have sourceKey : (mitSpeicher state.m world.speicher).foreignCallKey thread =
      some ⟨routine, worldR σ, envR ρ⟩ := by
    rw [worldEq, argsEq]
    exact key
  obtain ⟨_, trace, frame, nextWorld, ⟨word, extra, reply, raw⟩, outside⟩ :=
    image_plain_gate_answer answers body.running ordinary answered routine gate gateAt
      (by rw [← width]; exact transport) scalar σ ρ number packetArgs
      (by rw [← width]; exact unused) packetWorld .start reached runnable.1 world.speicher sourceKey carriers observed
  rw [endpoint] at trace frame nextWorld outside
  refine ⟨⟨next, reached, trace⟩, frame, ?_, ?_, outside⟩
  · rw [← worldEq, ← argsEq, wirkt_mitRuhe]
    exact WeltAt.withIdle_iff.mpr nextWorld
  · have rawIdle : (O.mitRuhe.wirkt routine input.2.1 input.2.2).2 = word.toInt := by
      rw [← worldEq, ← argsEq, wirkt_mitRuhe]
      have zero : (declOf output.compiled.unit).agruende routine = 0 := noReasons
      simpa only [rohW, zero, if_true] using raw
    let read := world.lese Λ arguments.orte
    change (axiomAntwort O.mitRuhe routine read (evalArgs read arguments read env)).2.isSome = true at returns
    rw [axiomAntwort_eq] at returns
    change (einpassenErg O.mitRuhe.zeiger ((declOf output.compiled.unit).mitRuhe.aerg routine)
      (O.mitRuhe.wirkt routine input.2.1 input.2.2).2).isSome = true at returns
    rw [rawIdle] at returns
    obtain ⟨value, valueAt⟩ := Option.isSome_iff_exists.mp returns
    refine ⟨code, top, word, extra, value, lowered, reply, valueAt, ?_⟩
    rw [counts ordinary, List.getElem?_set_self (List.getElem?_eq_some_iff.mp body.running).1, resumeAt, reply]
    rfl

/-- The actual scalar request of a declared `never` binding carries its
    retained GX call. The validated table determines its Linux exit rule. -/
theorem ImageRegisteredBody.scalar_bindAxiom_never {history ir state thread request resume}
    (body : ImageRegisteredBody output E O history ir state thread (.ask (.sys request) resume))
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe}
    {issuer stack rootArgs entry available callees l Γ Λ}
    {routine : (declOf output.compiled.unit).Ax} {gate : TorB}
    {arguments : Args (declOf output.compiled.unit).mitRuhe Γ Λ
      ((declOf output.compiled.unit).mitRuhe.aparams routine)}
    {he : (declOf output.compiled.unit).mitRuhe.aerg routine = some .never} {hw hg hd hgd}
    {rest : Endblock _ (vertragVon _ B.f) l (.never :: Γ) Λ}
    {pc : W} {memory : Mem} {view world env}
    (position : body.positions thread = MLage.atBoundary B issuer stack rootArgs entry available callees
      (.bindAxiom routine arguments he hw hg hd hgd rest) pc memory view world env)
    (scalar : ptrParam ((declOf output.compiled.unit).mitRuhe.aparams routine) = none)
    (noArea : usesArea B.L routine = false) (selected : B.L.tor routine = some gate)
    (resultType : (declOf output.compiled.unit).aerg routine = some .never)
    (current : world.speicher = state.m.speicher) :
    ImageNeverRequest output O state thread request := by
  obtain ⟨_, _, number, operands, _, _, key, _⟩ := body.scalar_bindAxiom_packet position scalar noArea selected
  obtain ⟨log, active⟩ := body.source_end position
  have index := (body.indices thread body.snapshot body.present).1
  have alive := (body.related.lebtG thread body.snapshot body.present).1
  have program := body.related.prog thread body.snapshot body.present
  rw [position] at index alive program
  change issuer = thread at index
  change state.lebt issuer = true at alive
  rw [index] at alive
  have layout : B.L = output.image.Y.withIdle := program.2.2.2
  rw [layout] at selected operands
  have gateAt : output.tor routine = some gate := by
    have installed : output.image.Y.tor routine = some gate := selected
    rwa [← output.image_tor]
  have halted : HaltBenannt O.mitRuhe output.image.passes state.m .nieZurueck thread := by
    unfold HaltBenannt
    rw [active]
    exact ⟨l, Γ, Λ, env, .ende (.bindAxiom routine arguments he hw hg hd hgd rest), rfl, he⟩
  rw [current, mitSpeicher_selbst] at key
  exact ⟨alive, halted, routine, _, _, gate, key, resultType, gateAt, number, operands⟩

/-- The actual TSO result store starts a scoped reference through the
    emitted decoder. Its endpoint stores the source value, including
    any normalization of the raw host word. -/
theorem image_scalar_result_after_store {D : Deklaration} {L : Lay D} {O : Orakel D}
    {before : Cfg imageTSO (Res T)} {memory : imageTSO.St} {thread : Nat}
    {word pc fp : W} {base size reserved : Nat} {reply : Ans}
    {routine : D.Ax} {τ : Ty} {typed : D.aerg routine = some τ}
    {value : ErgVal D (D.aerg routine)} {Γ : Ctx} {env : Env D Γ} {code : List II}
    {reads writes : W → Prop}
    (running : before.ths[thread]? =
      some (some (wr64 (slot fp (BitVec.ofNat 64 base)) word ⟨pc, fp⟩)))
    (writable : Mem.all before.ms.1.m.wr (slot fp (BitVec.ofNat 64 base)) 8 = true)
    (answered : imageTSO.ans before.ms thread (.wr (slot fp (BitVec.ofNat 64 base)) word) reply memory)
    (checking : chkC (some τ) base = some code)
    (within : ∀ byte, writes byte → reads byte)
    (pre : PreS L (maskMemory reads writes (memory.1.view thread)) pc fp size base code env reserved)
    (room : base + 10 ≤ size)
    (decoded : einpassenErg O.zeiger (D.aerg routine) word.toInt = some value)
    (valid : ∀ n, τ = .ref n → 0 ≤ word.toInt →
      ValueValid L (.ref n) (Val.vonZelle word.toInt.toNat)) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (.next ⟨pc, fp⟩))⟩
    let target : T := ⟨pc + BitVec.ofNat 64 (16 * code.length), fp⟩
    ProcessStep imageTSO actI before [] after ∧
      ∃ finished, Nonempty (ScopedIRContinuation reads writes target finished (.next ⟨pc, fp⟩)
        (after.ms.1.view thread)) ∧
        Agree fp base size (maskMemory reads writes (after.ms.1.view thread)) finished ∧
        ValueAt L finished fp base τ (ergWert typed value) := by
  intro after target
  have store := answered.1
  rcases tso_store_updates_view (layout := L0) store with ⟨refused, _⟩ | ⟨accepted, view, _⟩
  · rcases store with ⟨denied, _, _⟩ | ⟨_, accepted, _⟩
    · rw [writable] at denied
      cases denied
    · rw [refused] at accepted
      cases accepted
  · let reference := maskMemory reads writes (memory.1.view thread)
    let address := slot fp (BitVec.ofNat 64 base)
    have readPerm : Mem.all reference.rd address 8 = true := pre.frame.rd base (by omega)
    have mask := maskMemory_agreement reads writes (memory.1.view thread) within
    have byteAgreement (i : Nat) (inside : i < 8) :
        reference.b (address + BitVec.ofNat 64 i) = (memory.1.view thread).b (address + BitVec.ofNat 64 i) ∧
        reference.rd (address + BitVec.ofNat 64 i) = (memory.1.view thread).rd (address + BitVec.ofNat 64 i) :=
      mask.1.1 _ (mask.2.1 _ (Beweis.all_spec readPerm inside))
    have readSame : reference.rd64 address = (memory.1.view thread).rd64 address := by
      simp only [Mem.rd64, Mem.all_congr (fun i inside => (byteAgreement i inside).2),
        Mem.le_congr (fun i inside => (byteAgreement i inside).1)]
    have raw : reference.rd64 address = some word := by
      have actualPerm : Mem.all (memory.1.view thread).rd address 8 = true :=
        (Mem.all_congr (fun i inside => (byteAgreement i inside).2)).symm.trans readPerm
      rw [view] at actualPerm
      rw [readSame]
      rw [view]
      exact rd64_write_same actualPerm
    have check := @chkAnswer_ok kernel.withoutSyscalls D L _ τ typed base reserved code
      O.zeiger checking _ pc fp size Γ env word pre room raw valid
    rw [decoded] at check
    obtain ⟨finished, checkWord, ran, frame, stored, enc⟩ := check
    obtain ⟨count, completes⟩ := @IRReference.of_star kernel.withoutSyscalls _ _ _ _ ran
    rw [accepted] at answered
    exact ⟨.ask running rfl rfl answered rfl, finished,
      ⟨ScopedIRContinuation.of_mask within (.next _) ⟨count, completes⟩⟩, frame,
      ValueAt.of_enc (chkC_width checking) stored enc⟩
end Gabbro.Stage0
