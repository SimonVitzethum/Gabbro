module

public import Stage0.Senke.Bild.Ruf.Entry.Control

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [kernel : Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

/-- The installed return tail of any root is reached from its finished
    GX head with the exact Linux request and status. -/
theorem ImageRegisteredBody.plainRootRequest {history ir state request resume}
    (site : ImageStartSite output)
    (body : ImageRegisteredBody output E O history ir state site.thread (.ask (.sys request) resume))
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe} {pc : W} {memory : Mem}
    {available callees view world l Γ Λ} {env : Env (declOf output.compiled.unit).mitRuhe Γ}
    {expr : ErgExpr _ Γ Λ (vertragVon _ B.f).erg} {perm : Λ.Perm (vertragVon _ B.f).ende}
    (position : body.positions site.thread = MLage.atBoundary B site.thread [] B.ρ0 B.σ0 available callees
      (.ret (l := l) expr perm) pc memory view world env)
    (goal : ImageGoalAt output E O state)
    (root : B.f = some site.fn) (numberFits : site.exit < 2 ^ 31) (plain : B.sc = [])
    (postCode : lowPost B.L (functionFrame B.P B.f) B.P B.f
      (B.lo + returnWords ((declOf output.compiled.unit).mitRuhe.erg B.f) ((declOf output.compiled.unit).mitRuhe.gruende B.f)) =
        some (B.cens, B.tens))
    {carriers} (agree : OrtGleich carriers world (state.m.weltVon site.thread))
    (resultScope : ∀ cell ∈ expr.orte, carriers cell)
    (postScope : ∀ cell ∈ (B.P.ensures B.f).orte, carriers cell)
    (invScope : ∀ inv ∈ (declOf output.compiled.unit).mitRuhe.invs, schuldet B.f inv = true →
      ∀ cell ∈ (B.P.invariante inv).orte, carriers cell)
    (loaded : BytesAt memory codeBase (output.image.code.flatMap encII))
    (caller : B.cfp = site.entry.fp)
    (returned : B.rp = (nxt ⟨site.pc + BitVec.ofNat 64 (16 * 4), B.cfp⟩).pc)
    (rootFrame : B.fp = slot B.cfp (BitVec.ofNat 64 FB))
    (extent : B.K ≤ output.image.Ks - FB) (frame : FrameOK memory B.cfp output.image.Ks) :
    let current := state.m.weltVon site.thread
    let read := current.lese Λ expr.orte
    ∃ log, ZustandG state.m site.thread [] B.f B.ρ0 B.σ0 log env (.ende (.ret (l := l) expr perm)) current ∧
      state.lebt site.thread = true ∧ FertigG state.m site.thread ∧
      request.nr = BitVec.ofNat 64 site.exit ∧
      (site.keep = true → ExitErg output.image.Y.withIdle _ (evalErg read expr read env) request.a1) ∧
      (site.keep = false ∨ (declOf output.compiled.unit).mitRuhe.erg B.f = none → request.a1 = 0) := by
  intro current read
  have boundary := body.related.lage site.thread body.snapshot body.present
  have program := body.related.prog site.thread body.snapshot body.present
  have path := body.host_run
  have source := body.related.amRand site.thread body.snapshot body.present
  have live := (body.related.lebtG site.thread body.snapshot body.present).1
  rw [position] at boundary program path source live
  obtain ⟨log, saved⟩ := boundary.rand.2.1
  have retained := source.trans saved.1
  change state.m.faeden site.thread = _ at retained
  have spur : current.spur = world.spur := congrArg RufFadenG.spur retained
  have head : ZustandG state.m site.thread [] B.f B.ρ0 B.σ0 log env (.ende (.ret (l := l) expr perm)) current := by
    refine ⟨?_, (speicher_welt_speicher _ _).symm⟩
    rw [spur]
    exact retained
  have finished : FertigG state.m site.thread := by
    unfold FertigG
    rw [retained]
    exact ⟨rfl, rfl⟩
  have post : StartEndeG B.P state.m := by
    have same : B.P = E.P.mitRuhe := program.1
    rw [same]
    exact goal.g.startEnde
  have returnAddress : B.rp = (nxt ⟨site.pc + BitVec.ofNat 64 (16 * 4), site.entry.fp⟩).pc := by
    rw [returned, caller]
  obtain ⟨exit, far, separated, room, small⟩ := site.installed_exit loaded (caller ▸ frame)
  rw [← returnAddress, ← root] at exit
  rw [← returnAddress, ← caller] at far
  rw [← returnAddress, ← caller, ← rootFrame] at separated
  rw [← root] at room
  obtain ⟨number, value, zero⟩ := SoloLauf.sourcePlainRootExit (kernel := kernel)
    head post agree resultScope postScope invScope path boundary.rand.1 boundary.resultOffset postCode boundary.geometry
    plain rootFrame exit far (codeFar_sub2 separated extent) frame room small numberFits
  exact ⟨log, head, live, finished, number, program.2.2.2 ▸ value, zero⟩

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
  obtain ⟨_, source, alive, _, exactNumber, value, zero⟩ :=
    ImageRegisteredBody.plainRootRequest output.mainStartSite body position goal main (show 231 < 2 ^ 31 by decide) plain
      postCode agree resultScope postScope invScope loaded caller returned rootFrame extent frame
  have number : request.nr.toNat = NR_EXIT_GROUP := by rw [exactNumber]; rfl
  refine ⟨.exitGroup body.running rfl number, ImageStopMatches.of_plain_return source main ⟨perm, .inl rfl⟩ alive
    number (value rfl) ?_, goal⟩
  intro original
  apply zero
  right
  rw [main]
  change ((declOf output.compiled.unit).erg output.compiled.main).map tyR = none
  rw [original]
  rfl

/-- A declared child returns through its installed thread-only exit.
    The actual observed transition retires just its own slot. -/
theorem ImageRegisteredBody.plainChildExit {history ir after state request answer resume index root}
    (declared : output.starts[index]? = some root)
    (matched : ImageIRState output E O history ir state)
    (body : ImageRegisteredBody output E O history ir state (index + 1) (.ask (.sys request) resume))
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe} {pc : W} {memory : Mem}
    {available callees view world l Γ Λ} {env : Env (declOf output.compiled.unit).mitRuhe Γ}
    {expr : ErgExpr _ Γ Λ (vertragVon _ B.f).erg} {perm : Λ.Perm (vertragVon _ B.f).ende}
    (position : body.positions (index + 1) = MLage.atBoundary B (index + 1) [] B.ρ0 B.σ0 available callees
      (.ret (l := l) expr perm) pc memory view world env)
    (reached : ImageReach output E O (imageSourceStart E) state) (goal : ImageGoalAt output E O state)
    (child : B.f = some root.1) (plain : B.sc = [])
    (postCode : lowPost B.L (functionFrame B.P B.f) B.P B.f
      (B.lo + returnWords ((declOf output.compiled.unit).mitRuhe.erg B.f) ((declOf output.compiled.unit).mitRuhe.gruende B.f)) =
        some (B.cens, B.tens))
    {carriers} (agree : OrtGleich carriers world (state.m.weltVon (index + 1)))
    (resultScope : ∀ cell ∈ expr.orte, carriers cell)
    (postScope : ∀ cell ∈ (B.P.ensures B.f).orte, carriers cell)
    (invScope : ∀ inv ∈ (declOf output.compiled.unit).mitRuhe.invs, schuldet B.f inv = true →
      ∀ cell ∈ (B.P.invariante inv).orte, carriers cell)
    (loaded : BytesAt memory codeBase (output.image.code.flatMap encII))
    (caller : B.cfp = (output.childStartSite declared).entry.fp)
    (returned : B.rp = (nxt ⟨(output.childStartSite declared).pc + BitVec.ofNat 64 (16 * 4), B.cfp⟩).pc)
    (rootFrame : B.fp = slot B.cfp (BitVec.ofNat 64 FB))
    (extent : B.K ≤ output.image.Ks - FB) (frame : FrameOK memory B.cfp output.image.Ks)
    (observed : ProcessStep imageTSO actI ir [(index + 1, request, answer)] after)
    (privateWrites : ∀ {body snapshots positions committed},
      MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
        ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
        state snapshots positions committed →
      ∀ s, snapshots (index + 1) = some s → ∀ byte, s.Wr byte → imageStackFootprint output (index + 1) byte) :
    request.nr.toNat = NR_EXIT ∧ request.a1 = 0 ∧ answer = none ∧
      ImageIRState output E O (history ++ [(index + 1, request, answer)]) after state ∧
      ImageObservation output E O state state after (index + 1, request, answer) ∧ ImageGoalAt output E O state := by
  obtain ⟨_, _, _, finished, exactNumber, _, zero⟩ :=
    ImageRegisteredBody.plainRootRequest (output.childStartSite declared) body position goal child
      (show 60 < 2 ^ 31 by decide) plain postCode agree resultScope postScope invScope loaded caller returned
      rootFrame extent frame
  have number : request.nr.toNat = NR_EXIT := by rw [exactNumber]; rfl
  have answerNone := ((image_step_host_origin observed).2.2.2 number).1
  obtain ⟨afterState, event⟩ := matched.retire_observed_thread reached observed number (.inl finished) privateWrites
  exact ⟨number, zero (.inl rfl), answerNone, afterState, event, goal⟩

/-- A continuing observation of a declared `never` call uses the
    thread-exit rule and retains the exact GX call at the retired slot. -/
theorem ImageIRState.retire_never_observed {history before after state thread request answer}
    (matched : ImageIRState output E O history before state)
    (reached : ImageReach output E O (imageSourceStart E) state)
    (call : ImageNeverRequest output O state thread request)
    (observed : ProcessStep imageTSO actI before [(thread, request, answer)] after)
    (privateWrites : ∀ {body snapshots positions committed},
      MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
        ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) before.ms).1, body⟩
        state snapshots positions committed →
      ∀ s, snapshots thread = some s → ∀ byte, s.Wr byte → imageStackFootprint output thread byte) :
    ImageIRState output E O (history ++ [(thread, request, answer)]) after state ∧
      ImageObservation output E O state state after (thread, request, answer) := by
  have number := call.exit_number.resolve_right (image_step_host_origin observed).2.2.1
  exact matched.retire_observed_thread reached observed number (.inr call) privateWrites

end Gabbro.Stage0
