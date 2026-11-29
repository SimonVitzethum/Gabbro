module

public import Stage0.Senke.Bild.Ruf.Entry.Commit
public import Stage0.Senke.Bild.Mehr.Ort.AtomicRead

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

/-- At the emitted shared read of an end-block binding, every legitimate
    reply installs the typed continuation in the same private frame. -/
theorem _root_.Gabbro.Stage0.Senke.BildLauf.BodyFrame.await_end_boundary [Kern]
    {D : Deklaration} {B : BodyFrame D} {g : D.Glob} {l : Bool} {Γ : Ctx}
    {Λ : List (Grammatik.Res D)} {payload : List D.Glob} {hp : payload = D.nutzlast g}
    {allowed : gdarf D g Λ} {atomic : D.atomar g = true}
    {rest : Endblock D (vertragVon D B.f) l (D.gtyp g :: Γ) Λ}
    {pc : W} {memory : Mem} {world : World D} {env : Env D Γ} {s : Solo}
    (geometry : WIn B.L B.fp B.Ks B.K) (resultOffset : B.lo = (functionFrame B.P B.f).internalResult)
    (boundary : B.RandIR (.awaits g payload hp allowed atomic rest) pc memory world env)
    (actual : SlotLauf ⟨pc, B.fp⟩ memory s) (outside : ¬ ImFuss s)
    (shared : ¬ s.F (BitVec.ofNat 64 (B.L.ga g)))
    (scope : AwaitCodeScope s ⟨pc, B.fp⟩ (slot B.fp (BitVec.ofNat 64 (frei Γ B.reserved)))
      (BitVec.ofNat 64 (B.L.ga g))) :
    let load := nxt ⟨pc, B.fp⟩
    let addr := BitVec.ofNat 64 (B.L.ga g)
    let index := frei Γ B.reserved
    let dest := slot B.fp (BitVec.ofNat 64 index)
    s.r = .ask (.rd 8 addr) (fun reply => opt reply fun pair => ret1 load pair.1) ∧
      s.m.rd32 (load.pc + 4) = some (II.f (index : Int)) ∧ Mem.all s.m.wr dest 8 = true ∧
      index < 2 ^ 31 ∧ aggregateFits (D.gtyp g) = true ∧
      ∀ (value : Wert D (D.gtyp g)) (word : W), Enc B.L (D.gtyp g) value word →
        B.RandIR rest (nxt load).pc (Mem.write s.m dest 8 word.toNat) world (.cons value env) := by
  intro load addr index dest
  obtain ⟨all, top, lowered, capacity, length, pre, floor, frame, header, stores, liveRegisters, held⟩ := boundary
  simp only [lowEnd] at lowered
  split at lowered
  · rename_i checked
    simp only [Bool.and_eq_true] at checked
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at lowered
    obtain ⟨⟨code, needed⟩, tail, composed⟩ := lowered
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj composed
    change max (index + 1) needed + B.cap ≤ B.Ks at capacity
    have full := geometry.ks
    have room : index < B.K := by omega
    have base : B.L.ga g < 2 ^ 31 := by
      have endOfCell := (geometry.lay.2.1 g).2
      have limit := geometry.lay.2.2
      omega
    obtain ⟨control, prepared, ready⟩ := awaits_actualSite (global := g) actual outside shared base room pre scope
    have decoded := ready.code 0 (by simp)
    refine ⟨control, ?_, ready.frame.wr index room, by have := ready.small; omega, checked.2, ?_⟩
    · simpa [ci, II.o, index] using decoded.f1
    · intro value word encoded
      obtain ⟨_, _, stored, deeper⟩ := awaits_result_frame checked.2 room ready encoded
      have changes := agreeW_of (L := B.L) (prepared.trans stored)
      have beforeHeader := functionFrame_prefix B.P B.f
      have headerRoom : FB ≤ index := by omega
      have low : B.lo ≤ frei (D.gtyp g :: Γ) B.reserved := by
        simp only [frei_cons, aggregateFits_width checked.2]
        omega
      have oldWorld : WeltAt (Mem.write s.m dest 8 word.toNat) B.L world :=
        weltAt_stab geometry.lay geometry.top _ _ stores
          ((prepared.trans stored).mono (Nat.zero_le _))
      refine ⟨code, needed, tail, by omega, ?_, deeper, low,
        frame.agreeW geometry changes headerRoom, header.agreeW geometry changes (by omega),
        oldWorld, ?_, held⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at length
        omega
      · intro register known
        have present := liveRegisters register known
        simp only [frei_cons, aggregateFits_width checked.2]
        omega
  · cases lowered

end Gabbro.Stage0

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

/-- The actual shared load advances the GX head before the local
    result copy. The installed continuation is checked against the
    typed encoding of that same answer. -/
theorem ImageIRState.advance_awaits
    {history ir state body snapshots positions committed thread snapshot memory answer pointer dest}
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingEntry output E history state))
    (related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
      state snapshots positions committed)
    (indices : ∀ i s, snapshots i = some s →
      (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s)
    (registered : snapshots thread = some snapshot)
    {atLoad : RufMaschineG (declOf output.compiled.unit).mitRuhe}
    {old : RufFadenG (declOf output.compiled.unit).mitRuhe}
    (prepared : ImageReach output E O state { state with m := atLoad })
    (earlierStorage : atLoad.speicher = state.m.speicher) (earlierTrace : atLoad.lauf = state.m.lauf)
    (earlierHeads : ∀ i, i ≠ thread → atLoad.faeden i = state.m.faeden i)
    (earlierHoldings : ∀ i, offen (atLoad.faeden i).spur = offen (state.m.faeden i).spur)
    (located : atLoad.faeden thread = old)
    {global : (declOf output.compiled.unit).mitRuhe.Glob} {l : Bool} {Γ : Ctx}
    {Λ Λ' : List (Grammatik.Res (declOf output.compiled.unit).mitRuhe)}
    (allowed : gdarf (declOf output.compiled.unit).mitRuhe global Λ)
    (atomic : (declOf output.compiled.unit).mitRuhe.atomar global = true)
    (unguarded : ∀ lock, ¬ Bewacht (.inr global) lock)
    (single : aggregateFits ((declOf output.compiled.unit).mitRuhe.gtyp global) = true)
    (env : Env (declOf output.compiled.unit).mitRuhe Γ)
    (rest : Block (declOf output.compiled.unit).mitRuhe (vertragVon _ old.kopf.f)
      l ((declOf output.compiled.unit).mitRuhe.gtyp global :: Γ) Λ Λ')
    (tail : GRest (declOf output.compiled.unit).mitRuhe (vertragVon _ old.kopf.f) l Γ Λ')
    (head : old.kopf.rest =
      ⟨l, Γ, Λ, env, .dann (.awaits global ((declOf output.compiled.unit).mitRuhe.nutzlast global) rfl allowed atomic rest) tail⟩)
    (held : Gabbro.Grammatik.HeldIn Λ (offen old.spur))
    (visible : SichtOK O.mitRuhe)
    (running : ir.ths[thread]? = some (some (.ask (.rd 8 (BitVec.ofNat 64 (output.image.Y.withIdle.ga global)))
      (fun reply => opt reply fun pair => ret1 pointer pair.1))))
    (answered : imageTSO.ans ir.ms thread (.rd 8 (BitVec.ofNat 64 (output.image.Y.withIdle.ga global))) answer memory)
    (destination : snapshot.m.rd32 (pointer.pc + 4) = some dest)
    (writable : Mem.all snapshot.m.wr (slot pointer.fp (sx dest)) 8 = true)
    (operand : ∀ offset, offset < 4 → snapshot.F (pointer.pc + 4 + BitVec.ofNat 64 offset))
    (resultSlot : ∀ byte, fenster (slot pointer.fp (sx dest)) byte → snapshot.Wr byte)
    (continuation : ∀ machine word,
      Enc output.image.Y.withIdle ((declOf output.compiled.unit).mitRuhe.gtyp global) ((atLoad.weltVon thread).globs global) word →
      AwaitedBlock atLoad thread old global env rest tail machine →
      (∀ i, i ≠ thread → machine.faeden i = state.m.faeden i) →
      ∃ next : MLage (declOf output.compiled.unit).mitRuhe, next.Ok ∧ next.thr = thread ∧
        (next.B.P = E.P.mitRuhe ∧ next.B.O = O.mitRuhe ∧ next.B.passes = output.image.passes ∧
          next.B.L = output.image.Y.withIdle) ∧
        machine.faeden thread = next.M.faeden thread ∧ next.start = nxt pointer ∧
        next.mb = Mem.write snapshot.m (slot pointer.fp (sx dest)) 8 word.toNat) :
    let after : Cfg imageTSO (Res T) := ⟨memory, ir.ths.set thread
      (some (opt answer fun pair => ret1 pointer pair.1))⟩
    ProcessStep imageTSO actI ir [] after ∧
      ∃ next, ImageIRState output E O history after next ∧ ImageReach output E O state next ∧
        imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf := by
  intro after
  letI : SichtOK O.mitRuhe := visible
  let footprint := Faeden.imageRuntimeFootprint output E state.m
  have scopes i s present := (indices i s present).2
  have sharedValue : (atLoad.weltVon thread).globs global = (state.m.weltVon thread).globs global := by
    change atLoad.speicher.globs global = state.m.speicher.globs global
    rw [earlierStorage]
  have represented := sharedValue.symm ▸ related.shared_atomic_cell scopes atomic unguarded thread
  obtain ⟨outside, _, _⟩ := related.shared_atomic_request scopes atomic unguarded single
  have threadId := (indices thread snapshot registered).1
  obtain ⟨live, ready⟩ := related.lebtG thread snapshot registered
  rw [threadId] at live ready
  obtain ⟨step, memoryEq, ⟨word, extra, returned, encoded⟩, machine, advanced, storage, trace, fixed, holds, exactHead⟩ :=
    image_awaits_GX (P := E.P.mitRuhe) (O := O.mitRuhe) (passes := output.image.passes)
      (source := { state with m := atLoad })
      (shared := GeteiltV (D := declOf output.compiled.unit) E.P E.ws) (footprint := footprint)
      allowed atomic located rest tail env head live ready held single represented partition.1 outside running answered
  have fixedAll i other := (fixed i other).trans (earlierHeads i other)
  have holdsAll i := (holds i).trans (earlierHoldings i)
  have quiet : PrivateSourceTrace state.m.lauf machine.lauf := earlierTrace ▸ trace
  obtain ⟨next, valid, owner, program, exactMatch, pointerEq, written⟩ :=
    continuation machine word encoded exactHead fixedAll
  have resultScope := SlotLauf.resultStore (s := { snapshot with r := ret1 pointer word })
    rfl destination writable (related.mem.wrF thread snapshot registered) operand resultSlot
  have reached : ImageReach output E O state { state with m := machine } :=
    .schritt _ _ prepared advanced
  have localStep : ProcessStep imageTSO actI ir [] ⟨ir.ms, ir.ths.set thread (some (ret1 pointer word))⟩ := by
    simpa only [returned, memoryEq, opt_some] using step
  have active := body_slot_present partition.2.2.2 (related.zustand thread snapshot registered)
  have sourceQuiet := privateTrace_foreign quiet
  have tracking := matched.track_silent (ProcessPrefix.ofStep localStep) active reached fixedAll sourceQuiet
  have retained := matched.reanchor_answer partition related indices registered
    (control := ret1 pointer word) localStep
    fixedAll holdsAll tracking (storage.trans earlierStorage) valid owner program exactMatch
    (by rw [pointerEq, written]; exact resultScope)
  refine ⟨step, { state with m := machine }, ?_, reached, sourceQuiet⟩
  have same : ImagePendingEntry output E (history ++ []) {state with m := machine} =
      ImagePendingEntry output E history {state with m := machine} := congrArg
        (fun past => ImagePendingEntry output E past {state with m := machine}) (List.append_nil history)
  have quietHistory : ImageIRState output E O history _ {state with m := machine} :=
    same ▸ retained.silent_history
  simpa only [after, returned, memoryEq, opt_some] using quietHistory

/-- Close the shared read case for a lowered function-body binding.
    The source unfolds the end block and records the actual load before
    the verified result copy finishes in the issuing frame. -/
theorem ImageIRState.advance_awaits_end
    {history ir state body snapshots positions committed thread snapshot memory answer}
    {request : Op} {resume : Ans → Res T}
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingEntry output E history state))
    (related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
      state snapshots positions committed)
    (indices : ∀ i s, snapshots i = some s →
      (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s)
    (registered : snapshots thread = some snapshot)
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe} {stack params entry available callees Γ Λ}
    {g : (declOf output.compiled.unit).mitRuhe.Glob}
    {allowed : gdarf _ g Λ} {atomic : (declOf output.compiled.unit).mitRuhe.atomar g = true}
    {rest : Endblock _ (vertragVon _ B.f) false ((declOf output.compiled.unit).mitRuhe.gtyp g :: Γ) Λ}
    {pc : W} {initial : Mem} {view world env}
    (position : positions thread = MLage.atBoundary B thread stack params entry available callees
      (.awaits g ((declOf output.compiled.unit).mitRuhe.nutzlast g) rfl allowed atomic rest) pc initial view world env)
    (free : FreiA available state.m thread)
    (outside : ¬ ImFuss snapshot)
    (shared : ¬ snapshot.F (BitVec.ofNat 64 (B.L.ga g)))
    (scope : AwaitCodeScope snapshot ⟨pc, B.fp⟩ (slot B.fp (BitVec.ofNat 64 (frei Γ B.reserved)))
      (BitVec.ofNat 64 (B.L.ga g)))
    (unguarded : ∀ lock, ¬ Bewacht (.inr g) lock)
    (visible : SichtOK O.mitRuhe)
    (asking : snapshot.r = .ask request resume)
    (answered : imageTSO.ans ir.ms thread request answer memory) :
    let after : Cfg imageTSO (Res T) := ⟨memory, ir.ths.set thread (some (resume answer))⟩
    ProcessStep imageTSO actI ir [] after ∧
      ∃ next, ImageIRState output E O history after next ∧ ImageReach output E O state next ∧
        imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf := by
  intro after
  let load := nxt ⟨pc, B.fp⟩
  have start := related.lage thread snapshot registered
  have sameProgram := related.prog thread snapshot registered
  have running := related.solo thread snapshot registered
  have head := related.amRand thread snapshot registered
  have resident := related.lebtG thread snapshot registered
  rw [position] at start sameProgram running head resident
  have layout : B.L = output.image.Y.withIdle := sameProgram.2.2.2
  obtain ⟨control, destination, writable, sized, single, finish⟩ :=
    BodyFrame.await_end_boundary (B := B) (Γ := Γ) (pc := pc) (rest := rest)
      start.geometry start.resultOffset start.rand.1
      running outside shared scope
  obtain ⟨rfl, rfl⟩ := Res.ask.inj (asking.symm.trans control)
  have physical := body_slot_present partition.2.2.2 (related.zustand thread snapshot registered)
  rw [control, layout] at physical
  let oldWorld := state.m.speicher.welt world.spur
  have source : RandG thread stack B.f params entry available
      (.awaits g _ rfl allowed atomic rest) state.m oldWorld env :=
    randG_umsetzen start.rand.2 rfl head rfl free
  obtain ⟨atLoad, unfolded, trace, ⟨log, located⟩, held, _⟩ :=
    randG_unfold_end (P := E.P.mitRuhe) (O := O.mitRuhe) (passes := output.image.passes) rfl source
  have earlierHeads := rufSchrittG_fremd unfolded
  have originalStorage : atLoad.speicher = state.m.speicher := located.2
  have sourceReached : ImageReach output E O state { state with m := atLoad } :=
    .schritt _ _ .start (.lauf state thread atLoad resident.1 resident.2 (gx_aus_g unfolded))
  have earlierHeld (i : Faden) : offen (atLoad.faeden i).spur = offen (state.m.faeden i).spur := by
    by_cases owner : i = thread
    · subst i
      obtain ⟨_, previous⟩ := source.1
      rw [located.spur, previous.spur]
    · rw [earlierHeads i owner]
  let resultIndex := frei Γ B.reserved
  let dest := II.f (resultIndex : Int)
  have toIndex : sx dest = BitVec.ofNat 64 resultIndex := sx_nat sized
  let k : GRest _ (vertragVon _ B.f) false Γ rest.alsBlock.1 := .abbruch (Λk := Λ) .leer
  have codeScope offset (inside : offset < 4) :=
    (scope.operand load (.inr rfl) 4 (.inl rfl) (fun _ => .next load)).2.1 _
      (show fussOp (.rd 4 (load.pc + 4)) (load.pc + 4 + BitVec.ofNat 64 offset) from
        fenster_add_width _ (by decide) inside)
  have resultScope byte (hit : fenster (slot load.fp (sx dest)) byte) : snapshot.Wr byte := by
    rw [toIndex] at hit
    exact (scope.store (fun _ => .next load)).2.2 rfl byte hit
  refine matched.advance_awaits partition related indices registered sourceReached
    originalStorage trace earlierHeads earlierHeld located.1 allowed atomic unguarded single env
    rest.alsBlock.2 k rfl held.heldIn visible physical (by rwa [← layout])
    destination (by rwa [toIndex]) codeScope resultScope ?_
  intro machine word encoded exactHead sameOthers
  let value := (atLoad.weltVon thread).globs g
  let observed := ((atLoad.weltVon thread).fragt (.inr (.inr g))).lese Λ [.inr g]
  let localWorld := { world with spur := observed.spur }
  let afterCopy := Mem.write snapshot.m (slot B.fp (BitVec.ofNat 64 resultIndex)) 8 word.toNat
  let next := MLage.atCode B thread stack params entry available callees (.liftedEnd rest (.schrumpf k))
    (nxt load).pc afterCopy (mitSpeicher machine localWorld.speicher) localWorld (.cons value env)
  have valueWord : Enc B.L _ value word := by rwa [layout]
  have code : B.RandIR rest (nxt load).pc afterCopy localWorld (.cons value env) := finish value word valueWord
  have heldAfter : HeldB (vertragVon _ B.f).boden Λ (offen localWorld.spur) := by
    have readKeeps := (Erw.lese ((atLoad.weltVon thread).fragt (.inr (.inr g))) Λ [.inr g]).offen
    change HeldB _ _ (offen observed.spur)
    rw [readKeeps]
    change HeldB _ _ (offen (atLoad.faeden thread).spur)
    rw [located.spur]
    exact held
  have freeAfter : FreiA available next.M thread := by
    intro lock eligible other different
    change lock ∉ offen (machine.faeden other).spur
    rw [sameOthers other different]
    exact free lock eligible other different
  have valid : next.Ok := MLage.Ok.atCode ⟨code, ⟨log, exactHead, rfl⟩, heldAfter, freeAfter⟩
    start.geometry start.resultOffset start.calls
  refine ⟨next, valid, rfl, sameProgram, rfl, rfl, ?_⟩
  change afterCopy = Mem.write snapshot.m (slot load.fp (sx dest)) 8 word.toNat
  rw [toIndex]
  rfl

end Gabbro.Stage0
