module

public import Stage0.Senke.Bild.Ruf.Entry.Control
import Stage0.Senke.Bild.Ruf.Entry.Commit
import Stage0.Senke.Bild.Ruf.ExpressionMemory

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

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

end Gabbro.Stage0
