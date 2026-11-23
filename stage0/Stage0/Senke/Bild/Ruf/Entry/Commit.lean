module

public import Stage0.Senke.Bild.Ruf.Entry.Body
import Stage0.Senke.Bild.Block.Eintritt
import Stage0.Senke.Bild.Rek.Maschine
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [kernel : Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

private theorem privateTrace_foreign {D : Deklaration} {before after : Lauf D}
    (trace : PrivateSourceTrace before after) : imageSourceForeignEvents after = imageSourceForeignEvents before := by
  obtain ⟨suffix, rfl, quiet⟩ := trace
  have projected : imageSourceForeignEvents suffix = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro step member
    cases event : step.ereignis with
    | fremd foreign =>
      cases foreign with
      | inl called => exact (quiet step member called event).elim
      | inr _ => rfl
    | nimmt | gibt | zugriff | gzugriff => rfl
  unfold imageSourceForeignEvents at projected ⊢
  rw [List.filterMap_append, projected, List.append_nil]

private theorem ImageIRState.reanchor_body
    {history ir state body thread snapshot machine nextPosition published}
    {snapshots : Nat → Option Solo} {positions : Nat → MLage (declOf output.compiled.unit).mitRuhe}
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingRoot output E history state))
    (indices : ∀ i s, snapshots i = some s →
      (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s)
    (pastLoader : ir.ths[0]? ≠ some (some Runner.Beweis.t4))
    (registered : snapshots thread = some snapshot)
    (bodyControl : body[thread]? = some (some snapshot.r))
    (reached : ImageReach output E O state { state with m := machine })
    (previous : ∀ j, j ≠ (positions thread).thr → machine.faeden j = state.m.faeden j)
    (holdings : ∀ j, offen (machine.faeden j).spur = offen (state.m.faeden j).spur)
    (privateTrace : PrivateSourceTrace state.m.lauf machine.lauf)
    (nextThread : nextPosition.thr = (positions thread).thr)
    (updated : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
      { state with m := machine } snapshots (fun i => if i = thread then nextPosition else positions i) published)
    (bound : output.image.Y.sye ≤ 2 ^ 64) :
    ImageIRState output E O history ir { state with m := machine } ∧
      imageSourceForeignEvents machine.lauf = imageSourceForeignEvents state.m.lauf := by
  let next := { state with m := machine }
  have threadId := (indices thread snapshot registered).1
  have runnerControl := body_slot_present partition.2.2.2 bodyControl
  have fixedHead (i : Nat) (different : i ≠ thread) : next.m.faeden i = state.m.faeden i :=
    previous i (fun same => different (same.trans threadId))
  have retired (i : Nat) (inactive : ir.ths[i]? = some none) : next.m.faeden i = state.m.faeden i := by
    apply fixedHead
    intro same
    subst i
    rw [runnerControl] at inactive
    cases inactive
  have trace := privateTrace_foreign privateTrace
  have footprint : Faeden.imageRuntimeFootprint output E machine = Faeden.imageRuntimeFootprint output E state.m := by
    funext issuer byte
    simp only [Faeden.imageRuntimeFootprint, Faeden.imageProtectedFootprint, Faeden.protectedCellFootprint, holdings]
  obtain ⟨tickets, registry⟩ := matched.locks
  have keeps := registry.transport (nextMemory := ir.ms.1.m) output.layout_checked.2.2.withIdle bound
    (fun _ byte _ => GleichAt.refl _ byte) (fun lock issuer => by rw [holdings issuer])
  refine ⟨⟨matched.slots.follow_silent (.nil ir) reached rfl retired, ?_, ?_, ⟨tickets, keeps⟩, matched.ready⟩, trace⟩
  · change ImageForeignTraceAlignment output history
      (imageSourceForeignEvents (D := (declOf output.compiled.unit).mitRuhe) machine.lauf)
    rw [trace]
    exact matched.foreignTrace
  · change ImageRuntimeMatchesAt (Faeden.imageRuntimeFootprint output E machine)
      output E O history ir next (ImagePendingRoot output E history next)
    rw [footprint]
    refine ⟨body, partition.1, partition.2.1, .inr ⟨snapshots, _, published, updated, ?_⟩, ?_⟩
    · intro i s known
      obtain ⟨identity, owned⟩ := indices i s known
      refine ⟨?_, owned⟩
      by_cases current : i = thread
      · subst i
        simpa only [ite_true] using nextThread.trans identity
      · simpa only [ite_eq_right current] using identity
    · intro i
      rcases partition.2.2.2 i with same | ⟨control, absent, running, root⟩
      · exact .inl same
      · have other : i ≠ thread := by intro same; subst i; rw [absent] at bodyControl; cases bodyControl
        have installed : i ≠ 0 ∨ control ≠ Runner.Beweis.t4 := by
          by_cases entry : i = 0
          · subst i
            exact .inr (fun loader => pastLoader (loader ▸ running))
          · exact .inl entry
        refine .inr ⟨control, absent, running, ?_⟩
        rcases root with stub | prologue
        · exact .inl (by simpa only [List.append_nil] using stub.advance_source (extension := []) installed (fixedHead i other))
        · obtain ⟨phase⟩ := prologue
          exact .inr ⟨phase.transport (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) phase.alive (fixedHead i other)⟩

/-- Publish a finished memory-only body segment against the currently
    scheduled GX machine at the same physical IR endpoint. -/
theorem ImageIRState.publish_body
    {history ir state body snapshots positions committed thread snapshot pc carriers Γ Λ rest world env}
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingRoot output E history state))
    (related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
      state snapshots positions committed)
    (indices : ∀ i s, snapshots i = some s →
      (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s)
    (pastLoader : ir.ths[0]? ≠ some (some Runner.Beweis.t4))
    (registered : snapshots thread = some snapshot)
    {first : Endblock _ (vertragVon _ (positions thread).B.f) (positions thread).l
      (positions thread).Γ (positions thread).Λ}
    (located : (positions thread).code = .endBlock first)
    (quiet : let x := positions thread
      Segment x.B.O x.B.passes x.B.R x.Agl x.Cg carriers first x.σ x.ρ
        (rest : Endblock _ (vertragVon _ x.B.f) x.l Γ Λ) world env)
    (control : snapshot.r = .next ⟨pc, (positions thread).B.fp⟩)
    (boundary : let x := positions thread; x.B.RandIR rest pc snapshot.m world env)
    (agree : let x := positions thread; OrtGleich carriers x.σ (state.m.speicher.welt x.σ.spur))
    (free : FreiA (positions thread).Agl state.m (positions thread).thr)
    (covers : ∀ byte, carrierFootprint output.image.Y.withIdle carriers byte → snapshot.F byte)
    (permissions : ∀ byte, carrierFootprint output.image.Y.withIdle carriers byte →
      snapshot.m.rd byte = committed.rd byte ∧ snapshot.m.wr byte = committed.wr byte)
    (bound : output.image.Y.sye ≤ 2 ^ 64) :
    ∃ next, ImageIRState output E O history ir next ∧ ImageReach output E O state next ∧
      imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf := by
  obtain ⟨machine, _, next, reached, _, _, _, heads, holdings, trace, _, _, sameThread, updated⟩ :=
    related.commit_world registered (shared := GeteiltV (D := declOf output.compiled.unit) E.P E.ws)
      located quiet control boundary agree free output.layout_checked.1.withIdle output.layout_checked.2.1.withIdle
      covers permissions
  have result := matched.reanchor_body partition indices pastLoader registered
    (related.zustand thread snapshot registered) reached heads holdings trace sameThread updated bound
  exact ⟨{ state with m := machine }, result.1, reached, result.2⟩

/-- Commit the source read of a binding at the registered IR control,
    even when the issuing thread has already begun its continuation. -/
theorem ImageIRState.publish_binding
    {history ir state body snapshots positions committed thread snapshot}
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingRoot output E history state))
    (related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
      state snapshots positions committed)
    (indices : ∀ i s, snapshots i = some s →
      (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s)
    (pastLoader : ir.ths[0]? ≠ some (some Runner.Beweis.t4))
    (registered : snapshots thread = some snapshot)
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe} {issuer stapel args entry available callees l Γ Λ τ}
    {bound : Expr (declOf output.compiled.unit).mitRuhe Γ Λ τ}
    {rest : Endblock _ (vertragVon _ B.f) l (τ :: Γ) Λ}
    {pc target : W} {before finish : Mem} {view world env}
    (position : positions thread = MLage.atBoundary B issuer stapel args entry available callees
      (.bind bound rest) pc before view world env)
    (agrees : OrtGleich (fun cell => cell ∈ bound.orte) world (state.m.speicher.welt world.spur))
    (free : FreiA available state.m issuer) (addressSpace : output.image.Y.sye ≤ 2 ^ 64) :
    let observed := world.lese Λ bound.orte
    let locals := Env.cons (eval observed bound observed env) env
    B.RandIR rest target finish observed locals →
    SoloLauf ⟨target, B.fp⟩ finish snapshot.r snapshot.m →
    ∃ next, ImageIRState output E O history ir next ∧ ImageReach output E O state next ∧
      imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf := by
  intro observed locals boundary suffix
  obtain ⟨machine, next, reached, heads, holdings, trace, owner, updated⟩ :=
    related.commit_binding (D := (declOf output.compiled.unit).mitRuhe)
      registered (shared := GeteiltV (D := declOf output.compiled.unit) E.P E.ws)
      (B := B) (target := target) (finish := finish)
      position agrees free boundary suffix
  have issuerAt : (positions thread).thr = issuer := by rw [position]; rfl
  have result := matched.reanchor_body partition indices pastLoader registered
    (related.zustand thread snapshot registered) reached (fun _ other => heads _ (by rwa [issuerAt] at other))
    holdings trace (owner.trans issuerAt.symm) updated addressSpace
  exact ⟨{ state with m := machine }, result.1, reached, result.2⟩

/-- Align the registered run with the installed direct call. At the
    callee's body boundary, publish the GX push and keep the IR suffix. -/
theorem ImageIRState.publish_bindCall
    {history ir state body snapshots positions committed thread snapshot}
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingRoot output E history state))
    (related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
      state snapshots positions committed)
    (indices : ∀ i s, snapshots i = some s →
      (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s)
    (pastLoader : ir.ths[0]? ≠ some (some Runner.Beweis.t4))
    (registered : snapshots thread = some snapshot)
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe} {g : (declOf output.compiled.unit).mitRuhe.Fn}
    {issuer stack params entry available callees Γ Λ τ}
    {args : Args (declOf output.compiled.unit).mitRuhe Γ Λ ((declOf output.compiled.unit).mitRuhe.params g)}
    {he : (declOf output.compiled.unit).mitRuhe.erg g = some τ}
    {hp : RufPasst _ (vertragVon _ B.f) ((declOf output.compiled.unit).mitRuhe.signatur g) Λ}
    {hr : (declOf output.compiled.unit).mitRuhe.gruende g = 0}
    {rest : Endblock _ (vertragVon _ B.f) false (τ :: Γ) (nach _ g Λ)}
    {pc : W} {before : Mem} {view world env}
    (position : positions thread = MLage.atBoundary B issuer stack params entry available callees
      (.bindCall g args he hp hr rest) pc before view world env)
    (agrees : OrtGleich (fun cell => cell ∈ args.orte) world (state.m.speicher.welt world.spur))
    (free : FreiA available state.m issuer) (addressSpace : output.image.Y.sye ≤ 2 ^ 64)
    {Lm j : Nat} (depth : B.dv = BitVec.ofNat 64 (j + 1)) (capacity : B.cap = (j + 1 + 1) * Lm)
    (depthFits : j + 1 < 2 ^ 64)
    (lowered : ∃ top, lowFun B.passes B.P B.A B.L g = some (B.C g, top) ∧ top ≤ Lm)
    (address : B.A g < 2 ^ 31) (size : 16 * (B.C g).length < 2 ^ 31)
    (requires : let observed := world.lese Λ args.orte
      ReqAmEintritt B.P g observed (evalArgs observed args observed env))
    (calls : ∀ f, callees f → FunSpecAt B.L B.A B.C (rufAt B.P B.O B.passes j)
      (BitVec.ofNat 64 j) ((j + 1) * Lm) f) :
    (∃ target finish, IRContinuation target finish snapshot.r snapshot.m) ∨
    ∃ next, ImageIRState output E O history ir next ∧ ImageReach output E O state next ∧
      imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf := by
  have oldBoundary := related.lage thread snapshot registered
  have sameProgram := related.prog thread snapshot registered
  have run := related.solo thread snapshot registered
  rw [position] at oldBoundary sameProgram run
  rcases run with run | ⟨pending, _, _⟩
  swap
  · exact .inl ⟨_, _, IRContinuation.of_memory pending⟩
  have site := BodyFrame.randIR_bindCall_site oldBoundary.rand.1
  obtain ⟨fp, rp, K, Ks, ens, target, finish, entered, geometry, _, boundary⟩ :=
    @BlockCallSite.enter_checked_callee _ kernel.withoutSyscalls B oldBoundary.geometry
      Lm j depth capacity depthFits Γ Λ g args pc before world env hp site lowered address size requires
  let callee := rumpfRahmen B.L B.O B.passes B.P B.A B.C Lm j g fp K Ks rp B.fp
    (rufWelt B.P g world Λ args) (rufEnv g world Λ args env) B.H ens
  obtain ⟨count, reference⟩ := @IRReference.of_star kernel.withoutSyscalls _ _ _ _ entered
  rcases run.align_ir_reference reference with waiting | ⟨_, suffix⟩
  · exact .inl ⟨⟨target, fp⟩, finish, waiting⟩
  obtain ⟨machine, next, reached, heads, holdings, trace, owner, updated⟩ :=
    related.commit_bindCall (D := (declOf output.compiled.unit).mitRuhe)
      registered (shared := GeteiltV (D := declOf output.compiled.unit) E.P E.ws)
      (callee := callee) position agrees free sameProgram geometry rfl calls boundary suffix
  have issuerAt : (positions thread).thr = issuer := by rw [position]; rfl
  have result := matched.reanchor_body partition indices pastLoader registered
    (related.zustand thread snapshot registered) reached (fun _ other => heads _ (by rwa [issuerAt] at other))
    holdings trace (owner.trans issuerAt.symm) updated addressSpace
  exact .inr ⟨{ state with m := machine }, result.1, reached, result.2⟩

end Gabbro.Stage0
