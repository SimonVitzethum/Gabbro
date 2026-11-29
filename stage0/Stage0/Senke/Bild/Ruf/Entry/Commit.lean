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

theorem privateTrace_foreign {D : Deklaration} {before after : Lauf D}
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

private theorem imageSourceStart_only_main {D : Deklaration} (unit : Einheit D) {thread : Faden}
    (active : (imageSourceStart unit).lebt thread = true) : thread = 0 := by
  cases thread <;> simp_all [imageSourceStart, entryStart, FadenStart]

private theorem ImageIRState.reanchor_fixed_memory
    {history events ir after state body bodyAfter thread controlBefore controlAfter machine published steps}
    {snapshots : Nat → Option Solo} {positions : Nat → MLage (declOf output.compiled.unit).mitRuhe}
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingEntry output E history state))
    (fixedHead : ∀ j, j ≠ thread → machine.faeden j = state.m.faeden j)
    (startPreserved : ∀ j, j ≠ thread → RootEntrySource E j state.m → RootEntrySource E j machine)
    (holdings : ∀ j, offen (machine.faeden j).spur = offen (state.m.faeden j).spur)
    (tracking : ImageSlotsMatch output E O (history ++ events) after { state with m := machine } ∧
      ImageForeignTrace output O (history ++ events) { state with m := machine })
    (path : ProcessPrefix imageTSO actI ir events steps after)
    (sameMemory : after.ms = ir.ms)
    (length : bodyAfter.length = after.ths.length)
    (runningIssuer : ir.ths[thread]? = some (some controlBefore))
    (slot : after.ths[thread]? = some (some controlAfter))
    (bodySlot : bodyAfter[thread]? = some (some controlAfter))
    (otherIR : ∀ j, j ≠ thread → after.ths[j]? = ir.ths[j]?)
    (otherBody : ∀ j, j ≠ thread → bodyAfter[j]? = body[j]?)
    (updated : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) after.ms).1, bodyAfter⟩
      { state with m := machine } snapshots positions published)
    (indices : ∀ i s, snapshots i = some s →
      (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s) :
    ImageIRState output E O (history ++ events) after { state with m := machine } ∧
      ImageRuntimePartition (Faeden.imageRuntimeFootprint output E machine)
        output E O (history ++ events) after { state with m := machine } bodyAfter
          (ImagePendingEntry output E (history ++ events) { state with m := machine }) := by
  let next := { state with m := machine }
  have footprint : Faeden.imageRuntimeFootprint output E machine = Faeden.imageRuntimeFootprint output E state.m := by
    funext issuer byte
    simp only [Faeden.imageRuntimeFootprint, Faeden.imageProtectedFootprint, Faeden.protectedCellFootprint, holdings]
  obtain ⟨tickets, registry⟩ := matched.locks
  have bound := output.worldBounds.2.le.trans (by decide : (2 : Nat) ^ 31 ≤ 2 ^ 64)
  have keeps := registry.transport (nextMemory := ir.ms.1.m) output.layout_checked.2.2.withIdle bound
    (fun _ byte _ => GleichAt.refl _ byte) (fun lock issuer => by rw [holdings issuer])
  have runtime : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E machine)
      output E O (history ++ events) after next bodyAfter
        (ImagePendingEntry output E (history ++ events) next) := by
    rw [footprint]
    refine ⟨sameMemory.symm ▸ partition.1, length, .inr ⟨snapshots, _, published, updated, indices⟩, ?_⟩
    intro i
    by_cases issuing : i = thread
    · subst i
      exact .inl (bodySlot.trans slot.symm)
    · rw [otherBody i issuing, otherIR i issuing, sameMemory]
      rcases partition.2.2.2 i with same | ⟨control, absent, running, root⟩
      · exact .inl same
      · refine .inr ⟨control, absent, running, ?_⟩
        rcases root with ⟨stub, inputs⟩ | prologue
        · have noLoader (entry : i = 0) (_ : control = Runner.Beweis.t4)
              (initial : state = imageSourceStart E) : next = imageSourceStart E := by
            have live := (matched.slots.1 thread).2 (List.getElem?_eq_some_iff.mp runningIssuer).1
            have only := imageSourceStart_only_main E (initial ▸ live)
            exact (issuing (entry.trans only.symm)).elim
          exact .inl ⟨stub.advance_source (extension := events) noLoader (fixedHead i issuing),
            startPreserved i issuing inputs⟩
        · obtain ⟨phase⟩ := prologue
          exact .inr ⟨phase.transport (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) phase.alive (fixedHead i issuing)⟩
  exact ⟨⟨tracking.1, tracking.2, ⟨bodyAfter, runtime⟩, ⟨tickets, by rw [sameMemory]; exact keeps⟩,
    matched.ready, matched.allocatedBuffers.follow path⟩, runtime⟩

theorem ImageIRState.track_silent
    {history ir after state machine thread control count}
    (matched : ImageIRState output E O history ir state)
    (path : ProcessPrefix imageTSO actI ir [] count after)
    (running : ir.ths[thread]? = some (some control))
    (reached : ImageReach output E O state { state with m := machine })
    (fixed : ∀ i, i ≠ thread → machine.faeden i = state.m.faeden i)
    (quiet : imageSourceForeignEvents machine.lauf = imageSourceForeignEvents state.m.lauf) :
    ImageSlotsMatch output E O (history ++ []) after { state with m := machine } ∧
      ImageForeignTrace output O (history ++ []) { state with m := machine } := by
  rw [List.append_nil]
  refine ⟨matched.slots.follow_silent path reached rfl ?_, ?_⟩
  · intro i inactive
    apply fixed i
    rintro rfl
    rw [running] at inactive
    cases inactive
  · change ImageForeignTraceAlignment output O history
      (imageSourceForeignEvents (D := (declOf output.compiled.unit).mitRuhe) machine.lauf)
    rw [quiet]
    exact matched.foreignTrace

theorem ImageIRState.reanchor_body
    {history ir state body thread snapshot machine nextPosition published}
    {snapshots : Nat → Option Solo} {positions : Nat → MLage (declOf output.compiled.unit).mitRuhe}
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingEntry output E history state))
    (indices : ∀ i s, snapshots i = some s →
      (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s)
    (registered : snapshots thread = some snapshot)
    (bodyControl : body[thread]? = some (some snapshot.r))
    (reached : ImageReach output E O state { state with m := machine })
    (previous : ∀ j, j ≠ (positions thread).thr → machine.faeden j = state.m.faeden j)
    (startPreserved : ∀ j, j ≠ (positions thread).thr → RootEntrySource E j state.m → RootEntrySource E j machine)
    (holdings : ∀ j, offen (machine.faeden j).spur = offen (state.m.faeden j).spur)
    (privateTrace : PrivateSourceTrace state.m.lauf machine.lauf)
    (nextThread : nextPosition.thr = (positions thread).thr)
    (updated : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
      { state with m := machine } snapshots (fun i => if i = thread then nextPosition else positions i) published) :
    ImageIRState output E O history ir { state with m := machine } ∧
      imageSourceForeignEvents machine.lauf = imageSourceForeignEvents state.m.lauf ∧
      ImageRuntimePartition (Faeden.imageRuntimeFootprint output E machine)
        output E O history ir { state with m := machine } body
          (ImagePendingEntry output E history { state with m := machine }) := by
  have threadId := (indices thread snapshot registered).1
  have running := body_slot_present partition.2.2.2 bodyControl
  have fixed (i : Nat) (different : i ≠ thread) := previous i (fun same => different (same.trans threadId))
  have quiet := privateTrace_foreign privateTrace
  have tracking := matched.track_silent (.nil ir) running reached fixed quiet
  have result := matched.reanchor_fixed_memory partition fixed
    (fun i different => startPreserved i (fun same => different (same.trans threadId))) holdings tracking
    (.nil ir) rfl partition.2.1 running running bodyControl (fun _ _ => rfl) (fun _ _ => rfl) updated
  simp only [List.append_nil] at result
  have anchored := result (by
    intro i s known
    obtain ⟨identity, owned⟩ := indices i s known
    refine ⟨?_, owned⟩
    by_cases current : i = thread
    · subst i
      simpa only [ite_true] using nextThread.trans identity
    · simpa only [ite_eq_right current] using identity)
  exact ⟨anchored.1.silent_history, quiet, anchored.2⟩

/-- Take an actual request answer which leaves shared memory untouched
    and register its resulting GX head and remaining private requests. -/
theorem ImageIRState.reanchor_answer
    {history events ir state body thread snapshots positions snapshot committed control machine}
    {nextPosition : MLage (declOf output.compiled.unit).mitRuhe}
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingEntry output E history state))
    (related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
      state snapshots positions committed)
    (indices : ∀ i s, snapshots i = some s →
      (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s)
    (registered : snapshots thread = some snapshot)
    (step : ProcessStep imageTSO actI ir events ⟨ir.ms, ir.ths.set thread (some control)⟩)
    (fixed : ∀ i, i ≠ thread → machine.faeden i = state.m.faeden i)
    (holdings : ∀ i, offen (machine.faeden i).spur = offen (state.m.faeden i).spur)
    (tracking : ImageSlotsMatch output E O (history ++ events) ⟨ir.ms, ir.ths.set thread (some control)⟩
        { state with m := machine } ∧ ImageForeignTrace output O (history ++ events) { state with m := machine })
    (storage : machine.speicher = state.m.speicher)
    (valid : nextPosition.Ok) (identity : nextPosition.thr = thread)
    (program : nextPosition.B.P = E.P.mitRuhe ∧ nextPosition.B.O = O.mitRuhe ∧
      nextPosition.B.passes = output.image.passes ∧ nextPosition.B.L = output.image.Y.withIdle)
    (head : machine.faeden thread = nextPosition.M.faeden thread)
    (continued : SlotLauf nextPosition.start nextPosition.mb { snapshot with r := control }) :
    ImageIRState output E O (history ++ events) ⟨ir.ms, ir.ths.set thread (some control)⟩ { state with m := machine } := by
  let replacement := { snapshot with r := control }
  let after := Cfg.mk ir.ms (ir.ths.set thread (some control))
  let bodyAfter := body.set thread (some control)
  have bodyControl := related.zustand thread snapshot registered
  have before := body_slot_present partition.2.2.2 bodyControl
  have threadId := (indices thread snapshot registered).1
  have world : WeltAt committed output.image.Y.withIdle (machine.speicher.welt []) :=
    storage.symm ▸ related.welt
  have outside (byte : W)
      (clear : ∀ i s, setzeS snapshots thread replacement i = some s → ¬ s.Wr byte) :
      GleichAt (projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1 committed byte := by
    apply related.aussen byte
    intro i s present
    by_cases current : i = thread
    · subst i
      have same := Option.some.inj (present.symm.trans registered)
      subst s
      exact clear thread replacement (setzeS_self _ _ _)
    · exact clear i s ((setzeS_ne snapshots replacement current).trans present)
  have updated := related.reanchorSlot (after := ⟨(projectSCState
      (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, bodyAfter⟩)
    (replacement := replacement) registered rfl (verschmolzen_gleich related.mem registered rfl rfl rfl)
    (fun i other => fixed i (by rwa [threadId] at other)) world outside valid program
    (identity.trans threadId.symm) (by rw [identity]; exact head) continued
  have length : bodyAfter.length = after.ths.length := by
    simpa only [bodyAfter, after, List.length_set] using partition.2.1
  refine (matched.reanchor_fixed_memory partition fixed
    (fun i different inputs => inputs.transport (fixed i different) storage) holdings tracking
    (ProcessPrefix.ofStep step) rfl length before (set_selbst before) (set_selbst bodyControl)
    (fun j other => set_fremd _ _ other) (fun j other => set_fremd _ _ other) updated ?_).1
  · intro i s present
    rcases setzeS_fall present with ⟨rfl, rfl⟩ | ⟨other, old⟩
    · have owned := (indices _ _ registered).2
      simpa only [ite_true] using And.intro identity
        (show SoloFootprint _ _ replacement from ⟨owned.read, owned.write⟩)
    · simpa only [ite_eq_right other] using indices i s old

/-- Publish a finished memory-only body segment against the currently
    scheduled GX machine at the same physical IR endpoint. -/
theorem ImageIRState.publish_body
    {history ir state body snapshots positions committed thread snapshot pc carriers Γ Λ rest world env}
    (matched : ImageIRState output E O history ir state)
    (sourceReached : ImageReach output E O (imageSourceStart E) state)
    (hardware : HardwareAnnahmenHw O E.Q)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingEntry output E history state))
    (related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
      state snapshots positions committed)
    (indices : ∀ i s, snapshots i = some s →
      (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s)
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
      snapshot.m.rd byte = committed.rd byte ∧ snapshot.m.wr byte = committed.wr byte) :
    ∃ next, ImageIRState output E O history ir next ∧ ImageReach output E O state next ∧
      RufLaufG E.P.mitRuhe O.mitRuhe output.image.passes thread state.m next.m ∧
      imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf := by
  obtain ⟨machine, _, next, reached, ran, _, _, _, heads, holdings, trace, _, _, sameThread, updated⟩ :=
    related.commit_world registered (shared := GeteiltV (D := declOf output.compiled.unit) E.P E.ws)
      located quiet control boundary agree free output.layout_checked.1.withIdle output.layout_checked.2.1.withIdle
      covers permissions
  have result := matched.reanchor_body partition indices registered
    (related.zustand thread snapshot registered) reached heads
    (fun _ different inputs => inputs.other_run hardware accepted duties different sourceReached ran)
    holdings trace sameThread updated
  exact ⟨{ state with m := machine }, result.1, reached, (indices thread snapshot registered).1 ▸ ran, result.2.1⟩

/-- Commit the source read of a binding at the registered IR control,
    even when the issuing thread has already begun its continuation. -/
theorem ImageIRState.publish_binding
    {history ir state body snapshots positions committed thread snapshot}
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingEntry output E history state))
    (related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
      state snapshots positions committed)
    (indices : ∀ i s, snapshots i = some s →
      (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s)
    (registered : snapshots thread = some snapshot)
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe} {issuer stapel args entry available callees l Γ Λ τ}
    {bound : Expr (declOf output.compiled.unit).mitRuhe Γ Λ τ}
    {rest : Endblock _ (vertragVon _ B.f) l (τ :: Γ) Λ}
    {pc target : W} {before finish : Mem} {view world env}
    (position : positions thread = MLage.atBoundary B issuer stapel args entry available callees
      (.bind bound rest) pc before view world env)
    (agrees : OrtGleich (fun cell => cell ∈ bound.orte) world (state.m.speicher.welt world.spur))
    (free : FreiA available state.m issuer) :
    let observed := world.lese Λ bound.orte
    let locals := Env.cons (eval observed bound observed env) env
    B.RandIR rest target finish observed locals →
    ScopedSoloLauf ⟨target, B.fp⟩ finish snapshot →
    ∃ next, ImageIRState output E O history ir next ∧ ImageReach output E O state next ∧
      imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf := by
  intro observed locals boundary suffix
  obtain ⟨machine, next, reached, storage, heads, holdings, trace, owner, updated⟩ :=
    related.commit_binding (D := (declOf output.compiled.unit).mitRuhe)
      registered (shared := GeteiltV (D := declOf output.compiled.unit) E.P E.ws)
      (B := B) (target := target) (finish := finish)
      position agrees free boundary suffix
  have issuerAt : (positions thread).thr = issuer := by rw [position]; rfl
  have fixed i (other : i ≠ (positions thread).thr) := heads i (by rwa [issuerAt] at other)
  have result := matched.reanchor_body partition indices registered
    (related.zustand thread snapshot registered) reached fixed
    (fun i different inputs => inputs.transport (fixed i different) storage)
    holdings trace (owner.trans issuerAt.symm) updated
  exact ⟨{ state with m := machine }, result.1, reached, result.2.1⟩

/-- Keep the physical suffix at a selected branch and publish the GX
    condition read against the currently scheduled source machine. -/
theorem ImageIRState.publish_ite
    {history ir state body snapshots positions committed thread snapshot}
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingEntry output E history state))
    (related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
      state snapshots positions committed)
    (indices : ∀ i s, snapshots i = some s → (positions i).thr = i ∧
      SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s)
    (registered : snapshots thread = some snapshot)
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe} {issuer stack args entry available callees l Γ Λ Λ' Λ''}
    {condition : Expr _ Γ Λ .bool} {yes no : Block _ (vertragVon _ B.f) l Γ Λ Λ'}
    {rest : Block _ (vertragVon _ B.f) l Γ Λ' Λ''} {tail : GRest _ (vertragVon _ B.f) l Γ Λ''}
    {pc target : W} {memory finish : Mem} {view world env take n1 n2}
    (position : positions thread = MLage.atCode B issuer stack args entry available callees
      (.block (.cons (.ite condition yes no) rest) tail) pc memory view world env)
    (agrees : OrtGleich (fun cell => cell ∈ condition.orte) world (state.m.speicher.welt world.spur))
    (free : FreiA available state.m issuer)
    (selected : let read := world.lese Λ condition.orte; wahr? (eval read condition read env) = take)
    (branch : ((B.suffix n1).suffix n2).RandBIR (if take then yes else no) target finish (world.lese Λ condition.orte) env)
    (suffix : ScopedSoloLauf ⟨target, B.fp⟩ finish snapshot) :
    ∃ next, ImageIRState output E O history ir next ∧ ImageReach output E O state next ∧
      imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf := by
  have boundary := related.lage thread snapshot registered
  have source := related.amRand thread snapshot registered
  have live := related.lebtG thread snapshot registered
  have program := related.prog thread snapshot registered
  rw [position] at boundary source live program
  obtain ⟨_, ⟨log, stored⟩, held, _⟩ := boundary.rand
  have head : state.m.faeden issuer =
      ⟨stack, ⟨B.f, args, entry, ⟨l, Γ, Λ, env, .dann (.cons (.ite condition yes no) rest) tail⟩⟩,
        world.spur, log⟩ := source.trans stored.1
  have spur : (state.m.weltVon issuer).spur = world.spur := congrArg RufFadenG.spur head
  have current : state.m.weltVon issuer = state.m.speicher.welt world.spur := by
    exact congrArg state.m.speicher.welt spur
  obtain ⟨machine, step, storage, afterHead, trace⟩ := sourceIteStep
    (P := E.P.mitRuhe) (O := O.mitRuhe) (passes := output.image.passes) head rfl held.heldIn
    (current.symm ▸ agrees) selected
  let read := world.lese Λ condition.orte
  let nextPosition := MLage.atCode ((B.suffix n1).suffix n2) issuer stack args entry available callees
    (.block (if take then yes else no) (.dann rest tail)) target finish
    (mitSpeicher machine read.speicher) read env
  have sameHeld : (state.m.weltVon issuer).haelt = world.haelt := by
    change offen (state.m.weltVon issuer).spur = offen world.spur
    rw [spur]
  have readTrace : ((state.m.weltVon issuer).lese Λ condition.orte).spur = read.spur := by
    rw [lese_spur]
    change leseEv (state.m.weltVon issuer) Λ condition.orte ++ (state.m.weltVon issuer).spur = (world.lese Λ condition.orte).spur
    rw [lese_spur, spur]
    simp only [leseEv, sameHeld]
  have kept : machine.faeden issuer =
      ⟨stack, ⟨B.f, args, entry, ⟨l, Γ, Λ, env, .dann (if take then yes else no) (.dann rest tail)⟩⟩,
        ((state.m.weltVon issuer).lese Λ condition.orte).spur, log⟩ := afterHead.1
  rw [readTrace] at kept
  have path : RufLaufG E.P.mitRuhe O.mitRuhe output.image.passes issuer state.m machine :=
    RufLaufG.einzeln step
  have stillFree : FreiA available machine issuer := free.lauf path
  have atNext : nextPosition.Ok := MLage.Ok.atCode
    ⟨branch, ⟨log, kept, rfl⟩, heldB_lese condition.orte held, stillFree⟩
    boundary.geometry boundary.resultOffset boundary.calls
  have fixed i (different : i ≠ issuer) := rufSchrittG_fremd step i different
  have holdings (i : Nat) : offen (machine.faeden i).spur = offen (state.m.faeden i).spur := by
    by_cases same : i = issuer
    · subst i
      have nextSpur : (machine.faeden issuer).spur = ((state.m.weltVon issuer).lese Λ condition.orte).spur := afterHead.spur
      rw [nextSpur]
      exact (Erw.lese (state.m.weltVon issuer) Λ condition.orte).offen
    · rw [fixed i same]
  have worldReady : WeltAt committed output.image.Y.withIdle (machine.speicher.welt []) := storage.symm ▸ related.welt
  have issuerAt : (positions thread).thr = issuer := by rw [position]; rfl
  have previous i (different : i ≠ (positions thread).thr) := fixed i (by rwa [issuerAt] at different)
  have reached : ImageReach output E O state {state with m := machine} :=
    .schritt _ _ .start (.lauf state issuer machine live.1 live.2 (gx_aus_g step))
  have updated := related.reanchorCommitted (next := nextPosition) registered previous worldReady related.aussen
    atNext program issuerAt.symm rfl (.inl suffix)
  have result := matched.reanchor_body partition indices registered (related.zustand thread snapshot registered)
    reached previous (fun i different inputs => inputs.transport (previous i different) storage)
    holdings trace issuerAt.symm updated
  exact ⟨{state with m := machine}, result.1, reached, result.2.1⟩

/-- Align the registered run with the installed direct call. At the
    callee's body boundary, publish the GX push and keep the IR suffix. -/
theorem ImageIRState.publish_bindCall
    {history ir state body snapshots positions committed thread snapshot}
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingEntry output E history state))
    (related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
      state snapshots positions committed)
    (indices : ∀ i s, snapshots i = some s →
      (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s)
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
    (free : FreiA available state.m issuer)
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
  rcases run with run | ⟨_, _, _, _, pending, tail⟩
  swap
  · exact .inl ⟨_, _, (IRMemoryContinuation.of_instruction (runP_runM pending.run rfl) tail.run).toIR⟩
  have site := BodyFrame.randIR_bindCall_site oldBoundary.rand.1
  obtain ⟨fp, rp, K, Ks, ens, target, finish, entered, geometry, _, boundary⟩ :=
    @BlockCallSite.enter_checked_callee _ kernel.withoutSyscalls B oldBoundary.geometry
      Lm j depth capacity depthFits Γ Λ g args pc before world env hp site lowered address size requires
  let callee := rumpfRahmen B.L B.O B.passes B.P B.A B.C Lm j g fp K Ks rp B.fp
    (rufWelt B.P g world Λ args) (rufEnv g world Λ args env) B.H ens
  obtain ⟨count, reference⟩ := @IRReference.of_star kernel.withoutSyscalls _ _ _ _ entered
  rcases run.align_ir_reference reference with waiting | ⟨_, suffix⟩
  · exact .inl ⟨⟨target, fp⟩, finish, waiting⟩
  obtain ⟨machine, next, reached, storage, heads, holdings, trace, owner, updated⟩ :=
    related.commit_bindCall (D := (declOf output.compiled.unit).mitRuhe)
      registered (shared := GeteiltV (D := declOf output.compiled.unit) E.P E.ws)
      (callee := callee) position agrees free sameProgram geometry rfl calls boundary suffix
  have issuerAt : (positions thread).thr = issuer := by rw [position]; rfl
  have fixed i (other : i ≠ (positions thread).thr) := heads i (by rwa [issuerAt] at other)
  have result := matched.reanchor_body partition indices registered
    (related.zustand thread snapshot registered) reached fixed
    (fun i different inputs => inputs.transport (fixed i different) storage)
    holdings trace (owner.trans issuerAt.symm) updated
  exact .inr ⟨{ state with m := machine }, result.1, reached, result.2.1⟩

end Gabbro.Stage0
