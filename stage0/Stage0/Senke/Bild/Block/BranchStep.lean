module

public import Stage0.Senke.Bild.Ruf.Entry.Control
import Stage0.Senke.Bild.Ruf.Entry.Commit
import Stage0.Senke.Bild.Ruf.ExpressionMemory
import Stage0.Senke.Ausdruck.Tops.TopAusdruck
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

/-- GX exposes an unfoldable head of an end block while the same
    registered thread keeps its exact IR snapshot and instruction prefix. -/
theorem ImageRegisteredBody.unfold_end {history ir state thread control}
    (matched : ImageIRState output E O history ir state)
    (body : ImageRegisteredBody output E O history ir state thread control)
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe} {issuer stack args entry available callees l Γ Λ Λ'}
    {statement : Stmt _ (vertragVon _ B.f) l Γ Λ Λ'}
    {rest : Endblock _ (vertragVon _ B.f) l Γ Λ'} {pc : W} {memory : Mem} {view world env}
    (position : body.positions thread = MLage.atBoundary B issuer stack args entry available callees
      (.cons statement rest) pc memory view world env)
    (unfolds : GEntfaltbar statement = true) (room : frei Γ B.reserved + B.cap ≤ B.Ks)
    (free : FreiA available state.m issuer) :
    ∃ next, ImageIRState output E O history ir next ∧ ImageReach output E O state next ∧
      next.m.speicher = state.m.speicher ∧ next.m.lauf = state.m.lauf ∧
      FreiA available next.m issuer ∧
      ∃ (updated : ImageRegisteredBody output E O history ir next thread control) (n : Nat) (view' : RufMaschineG _),
        updated.snapshot = body.snapshot ∧ updated.positions thread =
          MLage.atCode (B.suffix n) issuer stack args entry available callees
            (.block (.cons statement .nil) (.ende rest)) pc memory view' world env := by
  have identity := (body.indices thread body.snapshot body.present).1
  have issuerId : issuer = thread := by rw [position] at identity; exact identity
  subst issuer
  have boundary := body.related.lage thread body.snapshot body.present
  have path := body.related.solo thread body.snapshot body.present
  have live := body.related.lebtG thread body.snapshot body.present
  have program := body.related.prog thread body.snapshot body.present
  rw [position] at boundary path live program
  obtain ⟨log, head⟩ := body.source_end position
  obtain ⟨machine, step, storage, sameTrace, afterHead⟩ :=
    sourceUnfoldStep (P := E.P.mitRuhe) (O := O.mitRuhe) (passes := output.image.passes)
      head rfl unfolds
  have spur : (state.m.weltVon thread).spur = world.spur := congrArg RufFadenG.spur head
  have stored := afterHead.1
  change machine.faeden thread =
    ⟨stack, ⟨B.f, args, entry, ⟨l, Γ, Λ, env, .dann (.cons statement .nil) (.ende rest)⟩⟩,
      (state.m.weltVon thread).spur, log⟩ at stored
  rw [spur] at stored
  obtain ⟨n, compiled⟩ := BodyFrame.randIR_singleton boundary.rand.1 room
  let view' := mitSpeicher machine world.speicher
  let nextPosition := MLage.atCode (B.suffix n) thread stack args entry available callees
    (.block (.cons statement .nil) (.ende rest)) pc memory view' world env
  have freeAfter := free.lauf (RufLaufG.einzeln step)
  have held := boundary.rand.2.2.1
  have valid : nextPosition.Ok := MLage.Ok.atCode
    ⟨compiled, ⟨log, stored, rfl⟩, held, freeAfter⟩
    boundary.geometry boundary.resultOffset boundary.calls
  have fixed i (other : i ≠ thread) := rufSchrittG_fremd step i other
  have holdings (i : Nat) : offen (machine.faeden i).spur = offen (state.m.faeden i).spur := by
    by_cases issuing : i = thread
    · subst i
      rw [stored, head]
    · rw [fixed i issuing]
  have previous i (other : i ≠ (body.positions thread).thr) := fixed i (fun same => other (same.trans identity.symm))
  have reached : ImageReach output E O state {state with m := machine} :=
    .schritt _ _ .start (.lauf state thread machine live.1 live.2 (gx_aus_g step))
  have worldReady := storage.symm ▸ body.related.welt
  have updated := body.related.reanchorCommitted (next := nextPosition) body.present previous worldReady
    body.related.aussen valid program identity.symm rfl path
  have quiet : PrivateSourceTrace state.m.lauf machine.lauf :=
    ⟨[], sameTrace.trans (List.append_nil _).symm, by simp⟩
  obtain ⟨nextState, _, partition⟩ := matched.reanchor_body body.partition body.indices body.present
    (body.related.zustand thread body.snapshot body.present) reached previous
    (fun i different inputs => inputs.transport (previous i different) storage)
    holdings quiet identity.symm updated
  have footprint : Faeden.imageRuntimeFootprint output E machine = Faeden.imageRuntimeFootprint output E state.m := by
    funext i byte
    simp only [Faeden.imageRuntimeFootprint, Faeden.imageProtectedFootprint, Faeden.protectedCellFootprint, holdings]
  let rebased : ImageRegisteredBody output E O history ir {state with m := machine} thread control :=
    ⟨body.body, body.snapshots, (fun i => if i = thread then nextPosition else body.positions i),
      body.committed, body.snapshot, partition, by rw [footprint]; exact updated,
      by
        intro i snapshot registered
        obtain ⟨ownThread, owned⟩ := body.indices i snapshot registered
        rw [footprint]
        refine ⟨?_, owned⟩
        by_cases same : i = thread
        · subst i
          simp only [ite_true, nextPosition, MLage.atCode]
        · simpa only [ite_eq_right same] using ownThread,
      body.present, body.controlAt⟩
  exact ⟨_, nextState, reached, storage, sameTrace, freeAfter, rebased, n, view', rfl, by simp only [rebased, ite_true, nextPosition]⟩

/-- At a request outside the private condition prefix, the registered
    body is already in the block selected by the current GX condition. -/
theorem ImageRegisteredBody.advance_ite {history ir state thread control}
    (matched : ImageIRState output E O history ir state)
    (body : ImageRegisteredBody output E O history ir state thread control)
    (outside : ¬ ImFuss body.snapshot)
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe} {issuer stack args entry available callees l Γ Λ Λ' Λ''}
    {condition : Expr _ Γ Λ .bool} {yes no : Block _ (vertragVon _ B.f) l Γ Λ Λ'}
    {rest : Block _ (vertragVon _ B.f) l Γ Λ' Λ''} {tail : GRest _ (vertragVon _ B.f) l Γ Λ''}
    {pc : W} {memory : Mem} {view world env} {code : List II} {top : Nat}
    (position : body.positions thread = MLage.atCode B issuer stack args entry available callees
      (.block (.cons (.ite condition yes no) rest) tail) pc memory view world env)
    (lowered : lowE (reserved := B.reserved) B.L condition (frei Γ B.reserved) = some (code, top))
    (frame : ∀ byte, inSlots B.fp 0 B.Ks byte → body.snapshot.Wr byte)
    (text : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * (code.length + 1) → body.snapshot.F byte)
    (reads : ∀ cell : Zelle (declOf output.compiled.unit).mitRuhe, cell.da B.L → cell.carrier ∈ condition.orte →
      ∀ byte : W, cell.adr B.L ≤ byte.toNat → byte.toNat < cell.adr B.L + cell.bytes → body.snapshot.F byte)
    (agrees : OrtGleich (fun cell => cell ∈ condition.orte) world (state.m.speicher.welt world.spur))
    (free : FreiA available state.m issuer) :
    ∃ next, ImageIRState output E O history ir next ∧ ImageReach output E O state next ∧
      imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf := by
  have boundary := body.related.lage thread body.snapshot body.present
  have path := body.related.solo thread body.snapshot body.present
  rw [position] at boundary path
  have atChoice : B.RandBIR (.cons (.ite condition yes no) rest) pc memory world env := boundary.rand.1
  have frameReads := fun byte covered => body.related.mem.wrF thread body.snapshot body.present byte (frame byte covered)
  have blocked : ¬ MemoryScopedControl body.snapshot.F body.snapshot.Wr body.snapshot.r := by
    intro localRequest
    apply outside
    intro request resume current
    rw [current] at localRequest
    exact localRequest.2
  let read := world.lese Λ condition.orte
  let take := wahr? (eval read condition read env)
  rcases BodyFrame.ite_reference (take := take) boundary.geometry boundary.resultOffset
      atChoice lowered body.snapshot.F frameReads text reads rfl (path.blocked blocked) with pending | reached
  · exact (outside (fun _ _ atRequest => by
      rw [atRequest] at pending
      exact ⟨pending.2.1, fun writes byte covered => frame byte (pending.2.2 writes byte covered)⟩)).elim
  · obtain ⟨_, _, _, _, suffix, branch⟩ := reached
    exact matched.publish_ite body.partition body.related body.indices body.present position agrees free
      (take := take) rfl branch suffix

/-- An end block with a conditional head first takes the exact GX
    administrative step, then aligns the same registered IR thread. -/
theorem ImageRegisteredBody.advance_endIte {history ir state thread control}
    (matched : ImageIRState output E O history ir state)
    (body : ImageRegisteredBody output E O history ir state thread control)
    (outside : ¬ ImFuss body.snapshot)
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe} {issuer stack args entry available callees l Γ Λ Λ'}
    {condition : Expr _ Γ Λ .bool} {yes no : Block _ (vertragVon _ B.f) l Γ Λ Λ'}
    {rest : Endblock _ (vertragVon _ B.f) l Γ Λ'} {pc : W} {memory : Mem} {view world env}
    {code : List II} {top : Nat}
    (position : body.positions thread = MLage.atBoundary B issuer stack args entry available callees
      (.cons (.ite condition yes no) rest) pc memory view world env)
    (lowered : lowE (reserved := B.reserved) B.L condition (frei Γ B.reserved) = some (code, top))
    (frame : ∀ byte, inSlots B.fp 0 B.Ks byte → body.snapshot.Wr byte)
    (text : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * (code.length + 1) → body.snapshot.F byte)
    (reads : ∀ cell : Zelle (declOf output.compiled.unit).mitRuhe, cell.da B.L → cell.carrier ∈ condition.orte →
      ∀ byte : W, cell.adr B.L ≤ byte.toNat → byte.toNat < cell.adr B.L + cell.bytes → body.snapshot.F byte)
    (agrees : OrtGleich (fun cell => cell ∈ condition.orte) world (state.m.speicher.welt world.spur))
    (free : FreiA available state.m issuer) :
    ∃ next, ImageIRState output E O history ir next ∧ ImageReach output E O state next ∧
      imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf := by
  have boundary := body.related.lage thread body.snapshot body.present
  rw [position] at boundary
  obtain ⟨n, codeAll, topAll, compiled, fits, _⟩ := BodyFrame.randIR_stmt boundary.rand.1
  simp only [lowS, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at compiled
  obtain ⟨⟨conditionCode, conditionTop⟩, compiledCondition, ⟨_, elseTop⟩, _, ⟨_, thenTop⟩, _, combined⟩ :=
    compiled
  change lowE (reserved := B.reserved) B.L condition (frei Γ B.reserved) =
    some (conditionCode, conditionTop) at compiledCondition
  rw [lowered] at compiledCondition
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj compiledCondition)
  have total := (Prod.mk.inj combined).2
  have localTop := lowE_top condition (frei Γ B.reserved) code top lowered
  change topAll + B.cap ≤ B.Ks at fits
  have room : frei Γ B.reserved + B.cap ≤ B.Ks := by omega
  obtain ⟨middle, middleState, unfolded, storage, quiet, freeAfter, rebased, skipped, _, same, atChoice⟩ :=
    body.unfold_end matched position rfl room free
  obtain ⟨next, nextState, branched, trace⟩ := rebased.advance_ite middleState
    (same.symm ▸ outside) atChoice (by exact lowered) (same.symm ▸ frame) (same.symm ▸ text)
    (same.symm ▸ reads) (storage.symm ▸ agrees) freeAfter
  rw [quiet] at trace
  exact ⟨next, nextState, imageReach_trans unfolded branched, trace⟩

end Gabbro.Stage0
