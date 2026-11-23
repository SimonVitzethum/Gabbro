module

public import Stage0.Senke.Bild.Ruf.Entry.Control

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [kernel : Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

/-- A registered main at its ordinary return produces the installed
    `exit_group` request carrying the exact GX value. The same source
    state retains the goal guarantees at the terminal observation. -/
theorem ImageRegisteredBody.plainMainStop {history ir state request resume}
    (body : ImageRegisteredBody output E O history ir state 0 (.ask (.sys request) resume))
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe} {pc : W} {memory : Mem}
    {available callees view world l Γ Λ} {env : Env (declOf output.compiled.unit).mitRuhe Γ}
    {expr : ErgExpr _ Γ Λ (vertragVon _ B.f).erg} {perm : Λ.Perm (vertragVon _ B.f).ende}
    (position : body.positions 0 = MLage.atBoundary B 0 [] B.ρ0 B.σ0 available callees
      (.ret (l := l) expr perm) pc memory view world env)
    (goal : ImageGoalAt output E O state)
    (main : B.f = some output.compiled.main) (plain : B.sc = [])
    (postCode : lowPost B.L (functionFrame B.P B.f) B.P B.f
      (B.lo + returnWords ((declOf output.compiled.unit).mitRuhe.erg B.f) ((declOf output.compiled.unit).mitRuhe.gruende B.f)) =
        some (B.cens, B.tens))
    {carriers} (agree : OrtGleich carriers world (state.m.weltVon 0))
    (resultScope : ∀ cell ∈ expr.orte, carriers cell)
    (postScope : ∀ cell ∈ (B.P.ensures B.f).orte, carriers cell)
    (invScope : ∀ inv ∈ (declOf output.compiled.unit).mitRuhe.invs, schuldet B.f inv = true →
      ∀ cell ∈ (B.P.invariante inv).orte, carriers cell)
    (loaded : BytesAt memory codeBase (output.image.code.flatMap encII))
    (caller : B.cfp = output.mainStartSite.entry.fp)
    (returned : B.rp = (nxt ⟨output.mainStartSite.pc + BitVec.ofNat 64 (16 * 4), B.cfp⟩).pc)
    (rootFrame : B.fp = slot B.cfp (BitVec.ofNat 64 FB))
    (extent : B.K ≤ output.image.Ks - FB) (frame : FrameOK memory B.cfp output.image.Ks) :
    Tr imageTSO actI ir [(0, request, none)] (.exit request.a1) 1 ∧
      ImageStopMatches output O state history [(0, request, none)] (.exit request.a1) ∧ ImageGoalAt output E O state := by
  have boundary := body.related.lage 0 body.snapshot body.present
  have program := body.related.prog 0 body.snapshot body.present
  have path := body.host_run
  have source := body.related.amRand 0 body.snapshot body.present
  have live := (body.related.lebtG 0 body.snapshot body.present).1
  rw [position] at boundary program path source live
  obtain ⟨log, saved⟩ := boundary.rand.2.1
  have retained := source.trans saved.1
  have spur : (state.m.weltVon 0).spur = world.spur := congrArg RufFadenG.spur retained
  have current : ZustandG state.m 0 [] B.f B.ρ0 B.σ0 log env
      (.ende (.ret (l := l) expr perm)) (state.m.weltVon 0) := by
    refine ⟨?_, (speicher_welt_speicher _ _).symm⟩
    rw [spur]
    exact retained
  have post : StartEndeG B.P state.m := by
    have same : B.P = E.P.mitRuhe := program.1
    rw [same]
    exact goal.g.startEnde
  have installed := output.mainStartSite.installed_exit loaded (caller ▸ frame)
  have returnAddress : B.rp = (nxt ⟨output.mainStartSite.pc + BitVec.ofNat 64 (16 * 4),
      output.mainStartSite.entry.fp⟩).pc := by rw [returned, caller]
  have ⟨exit, far, separated, room, small⟩ := installed
  change CodeAt memory (nxt ⟨output.mainStartSite.pc + BitVec.ofNat 64 (16 * 4), output.mainStartSite.entry.fp⟩).pc
    (startExitC (D := (declOf output.compiled.unit).mitRuhe) (some output.compiled.main) NR_EXIT_GROUP true) at exit
  change startScratch (D := (declOf output.compiled.unit).mitRuhe) (some output.compiled.main) + 8 ≤
    output.image.Ks at room
  rw [← returnAddress, ← main] at exit
  rw [← returnAddress, ← caller] at far
  rw [← returnAddress, ← caller, ← rootFrame] at separated
  rw [← main] at room
  have exactStop := SoloLauf.matchMainReturn (kernel := kernel) (O := O) (history := history) current main program.2.2.2 live post
    agree resultScope postScope invScope path boundary.rand.1 boundary.resultOffset postCode boundary.geometry plain
    rootFrame exit far (codeFar_sub2 separated extent) frame room small
  have number : request.nr.toNat = NR_EXIT_GROUP := by
    obtain ⟨_, packet, events, number, _, _⟩ := exactStop
    have exactPacket : request = packet :=
      (List.cons.inj events).1 |> fun first => congrArg (fun event : Ev => event.2.1) first
    rwa [exactPacket]
  have ready := body_slot_present body.partition.2.2.2 (body.related.zustand 0 body.snapshot body.present)
  rw [body.controlAt] at ready
  exact ⟨.exitGroup ready rfl number, exactStop, goal⟩

end Gabbro.Stage0
