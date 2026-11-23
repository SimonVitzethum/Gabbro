module

public import Stage0.Senke.Bild.Ruf.Entry.GateResult
import Stage0.Senke.Anweisung.Bindung.TorLaufa
import Stage0.Senke.Anweisung.Bindung.Answer
import Stage0.Senke.Bild.Emitted
import Stage0.Senke.Bild.Ruf.ExpressionMemory
import Stage0.Senke.Bild.Ruf.GateReply
import Stage0.Senke.Welt.Spans.IdleValue
import Grammatik.Nebenlaeufigkeit.Sperren.Ruhe.MitRuheSperre.Teil1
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
        (resume = (fun answer => opt answer fun reply =>
          wr64 (slot B.fp (BitVec.ofNat 64 (frei Γ B.reserved))) reply.1 ⟨next, B.fp⟩)) ∧
        ∀ {finish nextWorld result}, Agree B.fp (frei Γ B.reserved) B.Ks body.snapshot.m finish →
          ValueAt B.L finish B.fp (frei Γ B.reserved) τ result → WeltAt finish B.L nextWorld →
          B.RandIR rest (next + BitVec.ofNat 64 (16 * check.length)) finish nextWorld (.cons result env) := by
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
  have original := beginning
  obtain ⟨_, _, lowered, bound, _, decoded, _, _, _, represented, _, _⟩ := beginning
  have whole := lowered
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
      have checkedType : chkC (some τ) base = some checkCode := by rw [← he]; exact checked
      refine ⟨transport.1, noReasons, number, operands, zeros, worldAtCall, key,
        argumentCode, argumentTop, checkCode, argumentsLowered, checkedType, by omega, localFrame, control, ?_⟩
      intro finish nextWorld result suffix value worldAtFinish
      have change := agreeW_of (L := B.L) (Agree.widen (kept.trans suffix) boundary.geometry.ks)
      have readyTail := B.finishBindingTail boundary.geometry boundary.resultOffset original whole tail
        (by omega) (by omega) change value worldAtFinish
      rw [List.length_append, torCode_len, ← pc_add, ← pc_add16, ← pc_add16] at readyTail
      exact readyTail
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
    (frameScope : ∀ byte, inSlots B.fp 0 B.Ks byte → body.snapshot.F byte ∧ ¬ InWelt output.image.Y byte)
    (textScope : ∀ byte : W, byte.toNat < output.image.fp0 → body.snapshot.F byte)
    (decoderInText : ∀ code top check,
      lowR B.L arguments (frei Γ B.reserved + 1) B.reserved = some (code, top) →
      chkC (some τ) (frei Γ B.reserved) = some check →
      let next := pc + BitVec.ofNat 64
        (16 * (code.length + (6 - ((declOf output.compiled.unit).mitRuhe.aparams routine).length))) + 16 + 16
      next.toNat + 16 * check.length ≤ output.image.fp0)
    (represented : WeltAt (ir.ms.1.view thread) B.L world)
    (answers : ImageGateAnswers output.image.Y O)
    (slots : ImageSlotsMatch output E O history ir state) (calls : ImageForeignTrace output O history state)
    {answer : Ans} {after : Cfg imageTSO (Res T)}
    (observedStep : ProcessStep imageTSO actI ir [(thread, request, answer)] after)
    (oracle : GutO O.mitRuhe)
    (carriers : ∀ carrier, ¬ GeteiltV (D := declOf output.compiled.unit) E.P E.ws carrier →
      TraegerGleich world.speicher state.m.speicher carrier)
    (returnsType : τ ≠ .never)
    (decodes :
      let input := foreignCallKey (D := (declOf output.compiled.unit).mitRuhe) routine arguments world env
      ∀ word : W, (O.mitRuhe.wirkt routine input.2.1 input.2.2).2 = word.toInt →
        (einpassenErg O.mitRuhe.zeiger ((declOf output.compiled.unit).mitRuhe.aerg routine) word.toInt).isSome = true) :
    let input := foreignCallKey (D := (declOf output.compiled.unit).mitRuhe) routine arguments world env
    let resultWorld := (O.mitRuhe.wirkt routine input.2.1 input.2.2).1
    ∃ next, ∃ (value : ErgVal (declOf output.compiled.unit).mitRuhe ((declOf output.compiled.unit).mitRuhe.aerg routine)), ∃ log,
    ImageReach output E O state next ∧ next = { state with m := next.m } ∧
    ImageGateEvent output E O state next after (thread, request, answer) ∧
    ImageSlotsMatch output E O (history ++ [(thread, request, answer)]) after next ∧
    ImageForeignTrace output O (history ++ [(thread, request, answer)]) next ∧
    next.wartet = state.wartet ∧ (∀ j, j ≠ thread → next.m.faeden j = state.m.faeden j) ∧
    (∀ j, offen (next.m.faeden j).spur = offen (state.m.faeden j).spur) ∧
    (resultWorld.speicher = state.m.speicher → next.m.speicher = state.m.speicher) ∧
    after.ths = ir.ths.set thread (some (resume answer)) ∧
    next.m.faeden thread = ⟨stack,
      ⟨B.f, rootArgs, entry, ⟨l, τ :: Γ, Λ, .cons (ergWert he value) env, .ende rest⟩⟩, resultWorld.spur, log⟩ ∧
    KernW output.image.Y (ir.ms.1.view thread) (after.ms.1.view thread) ∧
    WeltAt (after.ms.1.view thread) output.image.Y.withIdle resultWorld ∧
    (∃ code top check word extra, lowR B.L arguments (frei Γ B.reserved + 1) B.reserved = some (code, top) ∧
      answer = some (word, extra) ∧
      chkC (some τ) (frei Γ B.reserved) = some check ∧ frei Γ B.reserved + 10 ≤ B.Ks ∧
      einpassenErg O.mitRuhe.zeiger ((declOf output.compiled.unit).mitRuhe.aerg routine) word.toInt = some value ∧
      let next := pc + BitVec.ofNat 64
        (16 * (code.length + (6 - ((declOf output.compiled.unit).mitRuhe.aparams routine).length))) + 16 + 16
      PreS B.L (after.ms.1.view thread) next B.fp B.Ks (frei Γ B.reserved) check env B.reserved ∧
      PreS B.L body.snapshot.m next B.fp B.Ks (frei Γ B.reserved) check env B.reserved ∧
      after.ths[thread]? = some (some (wr64 (slot B.fp (BitVec.ofNat 64 (frei Γ B.reserved))) word ⟨next, B.fp⟩)) ∧
      ∀ {finish}, Agree B.fp (frei Γ B.reserved) B.Ks body.snapshot.m finish →
        ValueAt B.L finish B.fp (frei Γ B.reserved) τ (ergWert he value) → WeltAt finish B.L resultWorld →
        B.RandIR rest (next + BitVec.ofNat 64 (16 * check.length)) finish resultWorld (.cons (ergWert he value) env)) ∧
    ∀ footprint, PrivateBuffers footprint ir.ms.1 →
      GleichAuf (fun byte => ¬ footprint thread byte ∧ ¬ InWelt output.image.Y byte) ir.ms.1.m after.ms.1.m := by
  intro input resultWorld
  obtain ⟨transport, noReasons, number, registers, unused, _, key, code, top, check, lowered,
    checking, room, checkPre, resumeAt, preparedTail⟩ :=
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
  have boundary := body.related.lage thread body.snapshot body.present
  rw [position] at boundary
  have held : Grammatik.HeldIn Λ (offen world.spur) := boundary.rand.2.2.1.heldIn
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
    exact returnsType (Option.some.inj (he.symm.trans neverIdle))
  have ordinary := output.returning_gate_ordinary (output.image_tor ▸ gateAt) returning gateFits number
  obtain ⟨⟨actualResume, running, counts, origin⟩, _⟩ := image_step_host_origin observedStep
  have sameResume : actualResume = resume :=
    (Res.ask.inj (Option.some.inj (Option.some.inj (running.symm.trans body.running)))).2
  subst actualResume
  have answered : imageTSO.ans ir.ms thread (.sys request) answer after.ms := by
    rcases origin with ⟨_, exit, _⟩ | answered
    · simp only [Op.special, exit, beq_self_eq_true, Bool.true_or] at ordinary; cases ordinary
    · exact answered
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
  have allowed : torGut gate ((declOf output.compiled.unit).aparams routine).length = true := by
    rw [← width]
    exact transport
  obtain ⟨word, extra, reply, frame, nextWorld, raw, outside⟩ :=
    image_plain_gate_response answers ordinary answered routine gate gateAt allowed scalar σ ρ number packetArgs
      (by rw [← width]; exact unused) packetWorld
  have rawIdle : (O.mitRuhe.wirkt routine input.2.1 input.2.2).2 = word.toInt := by
    rw [← worldEq, ← argsEq, wirkt_mitRuhe]
    have zero : (declOf output.compiled.unit).agruende routine = 0 := noReasons
    simpa only [rohW, zero, ite_true] using raw
  let read := world.lese Λ arguments.orte
  have returns : (axiomAntwort O.mitRuhe routine read (evalArgs read arguments read env)).2.isSome = true := by
    rw [axiomAntwort_eq]
    change (einpassenErg O.mitRuhe.zeiger ((declOf output.compiled.unit).mitRuhe.aerg routine)
      (O.mitRuhe.wirkt routine input.2.1 input.2.2).2).isSome = true
    rw [rawIdle]
    exact decodes word rawIdle
  obtain ⟨next, value, reached, nextShape, lives, waiting, fixed, keeps, sourceValue, sourceNext, observed⟩ :=
    image_bindAxiom_source (output := output) (E := E) (O := O)
      (routine := routine) (arguments := arguments) (rest := rest) active rfl runnable.1 runnable.2
      (by rw [active]; exact held) oracle world.speicher carriers (by rw [sourceWorld]; exact returns)
  have trace := image_plain_gate_event (after := after) routine gate gateAt allowed σ ρ number packetArgs reply raw
    .start reached runnable.1 world.speicher sourceKey carriers observed
  have nextSlots := slots.follow_retained (after := after) (events := [(thread, request, answer)]) reached lives (by rw [counts ordinary, List.length_set]) (by
    intro j retired
    have different : j ≠ thread := by
      rintro rfl
      rw [counts ordinary, List.getElem?_set_self (List.getElem?_eq_some_iff.mp body.running).1] at retired
      cases retired
    have kept : ir.ths[j]? = some none := by
      rwa [counts ordinary, List.getElem?_set_ne (Ne.symm different)] at retired
    have quiet : [(thread, request, answer)].filter (fun event => event.1 == j) = [] := by
      simp only [List.filter_cons, beq_eq_false_iff_ne.mpr (Ne.symm different), Bool.false_eq_true, ite_false, List.filter_nil]
    exact ⟨kept, fixed j different, quiet⟩)
  rw [sourceWorld] at keeps sourceNext
  have holdings (j : Nat) : offen (next.m.faeden j).spur = offen (state.m.faeden j).spur := by
    by_cases issuer : j = thread
    · subst j
      rw [sourceNext, active]
      let read := world.lese Λ arguments.orte
      exact ((oracle routine input.2.1 input.2.2).2.1).trans
        ((fragt_haelt read (.inl routine)).trans (lese_haelt world Λ arguments.orte))
    · rw [fixed j issuer]
  refine ⟨next, value, log, reached, nextShape, trace, nextSlots, calls.appendGate trace, waiting, fixed, holdings,
    keeps, counts ordinary, sourceNext, frame, ?_, ?_, outside⟩
  · change WeltAt _ _ (O.mitRuhe.wirkt routine input.2.1 input.2.2).1
    rw [← worldEq, ← argsEq, wirkt_mitRuhe]
    exact WeltAt.withIdle_iff.mpr nextWorld
  · rw [sourceWorld, axiomAntwort_eq] at sourceValue
    change (einpassenErg O.mitRuhe.zeiger ((declOf output.compiled.unit).mitRuhe.aerg routine)
      (O.mitRuhe.wirkt routine input.2.1 input.2.2).2) = some value at sourceValue
    rw [rawIdle] at sourceValue
    let nextPc := pc + BitVec.ofNat 64
      (16 * (code.length + (6 - ((declOf output.compiled.unit).mitRuhe.aparams routine).length))) + 16 + 16
    let reads : W → Prop := fun byte => inSlots B.fp 0 B.Ks byte ∨
      (nextPc.toNat ≤ byte.toNat ∧ byte.toNat < nextPc.toNat + 16 * check.length)
    have scope (byte : W) (read : reads byte) : body.snapshot.F byte ∧ ¬ InWelt output.image.Y byte := by
      rcases read with inFrame | ⟨_, inText⟩
      · exact frameScope byte inFrame
      · have installed := inText.trans_le (decoderInText code top check lowered checking)
        have worldAbove := output.stackReservation_bounds.1
        exact ⟨textScope byte installed, fun worldByte => by have := worldByte.1; omega⟩
    have same (byte : W) (read : reads byte) : GleichAt (after.ms.1.view thread) body.snapshot.m byte := by
      obtain ⟨inScope, outsideWorld⟩ := scope byte read
      have available := (body.indices thread body.snapshot body.present).2.read byte inScope
      have before := mergedView_accessible_at ir.ms.1 (Faeden.imageRuntimeFootprint output E state.m) thread byte
        (fun i store pending address inside => (body.partition.1 i store pending address inside).1) available
      have solo := body.related.mem.gleich thread body.snapshot body.present byte inScope
      exact (show GleichAt (after.ms.1.view thread) (ir.ms.1.view thread) byte from
        ⟨frame.2.2 byte outsideWorld, congrFun frame.1 byte, congrFun frame.2.1 byte⟩).trans
          (before.symm.trans solo)
    have agreement : MaskedAgreement reads (inSlots B.fp 0 B.Ks) (after.ms.1.view thread) body.snapshot.m :=
      ⟨fun byte hit => ⟨(same byte hit).1, (same byte hit).2.1⟩,
        fun byte hit => (same byte (.inl hit)).2.2⟩
    have ready := expression_pre_agreement (fun _ hit => Or.inl hit) (fun _ lo hi => Or.inr ⟨lo, hi⟩)
      (by omega : frei Γ B.reserved ≤ B.Ks) agreement checkPre
    refine ⟨code, top, check, word, extra, lowered, reply, checking, room, sourceValue, ready, checkPre, ?_, preparedTail⟩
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
    (current : OrtGleich (fun carrier => carrier ∈ arguments.orte) world (state.m.weltVon thread)) :
    ImageNeverRequest output O state thread request := by
  obtain ⟨_, _, number, operands, _, _, _, _⟩ := body.scalar_bindAxiom_packet position scalar noArea selected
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
  have args := (current.lese Λ arguments.orte).argumente arguments (fun _ member => member) env
  rw [args] at operands
  have key : state.m.foreignCallKey thread = some
      (foreignCallKey (D := (declOf output.compiled.unit).mitRuhe) routine arguments (state.m.weltVon thread) env) := by
    unfold RufMaschineG.foreignCallKey
    rw [active]
    rfl
  exact ⟨alive, halted, routine, _, _, gate, key, resultType, gateAt, number, operands⟩

end Gabbro.Stage0
