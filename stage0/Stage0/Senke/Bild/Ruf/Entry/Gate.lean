module

public import Stage0.Senke.Bild.Ruf.Entry.Control
import Stage0.Senke.Anweisung.Bindung.TorLaufa
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Mach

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
      resume = (fun answer => opt answer fun reply =>
        wr64 (slot position.start.fp (BitVec.ofNat 64 base)) reply.1 ⟨next, position.start.fp⟩) := by
  intro position layout arity next lowered transport fits space frame represented
  let execute := @torPlain_request kernel.withoutSyscalls
  obtain ⟨memory, packet, completed, _, pending, number, operands, unused, worldAtCall⟩ :=
    execute lowered transport fits space frame represented
  obtain ⟨control, sameMemory⟩ := body.host_run.terminal_exact completed pending
  obtain ⟨samePacket, sameResume⟩ := Res.ask.inj control
  have exactPacket := Op.sys.inj samePacket
  subst packet
  exact ⟨number, operands, unused, sameMemory.symm ▸ worldAtCall, sameResume⟩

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
      request.nr = BitVec.ofNat 64 gate.nr ∧ ArgsW B.L (reqArg request) (evalArgs observed arguments observed env) ∧
      (∀ i, ((declOf output.compiled.unit).mitRuhe.aparams routine).length ≤ i → i < 6 → reqArg request i = 0) ∧
      WeltAt body.snapshot.m B.L observed ∧
      (mitSpeicher state.m world.speicher).foreignCallKey thread = some (foreignCallKey routine arguments world env) := by
  intro observed
  have boundary := body.related.lage thread body.snapshot body.present
  rw [position] at boundary
  have identity := (body.indices thread body.snapshot body.present).1
  rw [position] at identity
  change issuer = thread at identity
  subst issuer
  have threadAt := body.related.amRand thread body.snapshot body.present
  rw [position] at threadAt
  obtain ⟨log, savedHead⟩ := boundary.rand.2.1
  have sourceHead : ZustandG (mitSpeicher state.m world.speicher) thread stack B.f rootArgs entry log env
      (.ende (.bindAxiom routine arguments he hw hg hd hgd rest)) world :=
    ⟨threadAt.trans savedHead.1, rfl⟩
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
  · simp only [torC, selected, scalar] at packet
    split at packet
    · rename_i transport
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at packet
      obtain ⟨⟨argumentCode, argumentTop⟩, argumentsLowered, rfl, rfl⟩ := packet
      have pre := decoded.left.left
      have ready := body.scalar_packet (code := argumentCode) (base := base) (top := argumentTop) (limit := B.Ks)
        (slots := B.K) (gate := gate) (arguments := arguments) (env := env) (world := observed) (reserved := B.reserved)
      rw [position] at ready
      obtain ⟨number, operands, zeros, worldAtCall, _⟩ :=
        ready argumentsLowered transport.1 (by omega) boundary.geometry pre represented
      exact ⟨transport.1, number, operands, zeros, worldAtCall, key⟩
    · cases packet
  · cases packet

end Gabbro.Stage0
