module

public import Stage0.Senke.Bild.Ruf.RuntimeMemory
import Stage0.Senke.Bild.Ruf.RootEntry
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

private theorem ImageIRState.body_read_owner {history ir state thread additional}
    (matched : ImageIRState output E O history ir state)
    (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) {byte : W} {j : Nat}
    (readable : additional byte → Faeden.imageRuntimeFootprint output E state.m j byte → j = thread)
    (read : imageBodyEntryReads output E state thread additional byte)
    (owned : Faeden.imageRuntimeFootprint output E state.m j byte) : j = thread := by
  obtain ⟨_, locks⟩ := matched.locks
  rcases read with own | installed | plain | extra
  · exact Faeden.imageRuntimeFootprint_exclusive locks output.layout_checked.1.withIdle
      output.layout_checked.2.1.withIdle hardware accepted duties owned own
  · exact ((Nat.not_le_of_lt installed) (imageFootprint_after_code
      (fun _ _ owns => Faeden.imageRuntimeFootprint_placed output.layout_checked.1.withIdle owns) owned)).elim
  · exact Faeden.imagePlainRootReads_owner hardware accepted duties plain owned
  · exact readable extra owned

/-- A completed root prologue establishes the code and frame in the
    same reference memory that represents the committed GX world. -/
theorem ImageIRState.prologue_body_frame
    {history ir state thread pointer body} (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingRoot output E history state))
    (vacant : body[thread]? = some none)
    (unit : ImageModelUnit output E) (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E)
    (phase : ImageProloguePhase output E thread (.next pointer) (ir.ms.1.view thread) state)
    (reached : MaskedAgreement phase.reads phase.writes phase.finish (ir.ms.1.view thread))
    (atBody : pointer = phase.lowered.bodyEntry (imagePrologueFrame output thread))
    {initialMemory : imageTSO.St} (loaded : LoadedIRImage output initialMemory)
    {rp caller : W} (returnPointer : phase.header ⟨0, by decide⟩ = some rp)
    (callerFrame : phase.header ⟨1, by decide⟩ = some caller) :
    let fn := some phase.root.1
    let args := envR phase.root.2
    let K := output.image.Ks - FB
    ∃ reference, WeltAt reference output.image.Y.withIdle (state.m.speicher.welt []) ∧
      output.IRFunctionSemantics reference ∧
      WIn output.image.Y.withIdle pointer.fp K K ∧
      0 < output.image.depth ∧ output.image.depth + 1 < 2 ^ 31 ∧ output.image.fp0 ≤ pointer.fp.toNat ∧
      TicketSync reference output.image.Y.withIdle pointer.fp K [] ∧
      GleichAuf (imageBodyEntryReads output E state thread phase.reads)
        (projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1 reference ∧
      PreS output.image.Y.withIdle reference pointer.pc pointer.fp K
        (frei ((declOf output.compiled.unit).mitRuhe.params fn) (functionFrame E.P.mitRuhe fn).bodyReserved)
        phase.lowered.body.1 args
        (functionFrame E.P.mitRuhe fn).bodyReserved ∧ 16 * phase.lowered.body.1.length < 2 ^ 31 ∧
      reference.rd64 (slot pointer.fp (BitVec.ofNat 64 2)) = some (BitVec.ofNat 64 output.image.depth) ∧
      Kopf output.image.Y.withIdle fn reference pointer.fp K rp caller args E.P.mitRuhe ((speicherR E.sp0).welt []) := by
  have accessible (byte : W) (read : imageBodyEntryReads output E state thread phase.reads byte) (j : Nat)
      (owned : Faeden.imageRuntimeFootprint output E state.m j byte) : j = thread :=
    matched.body_read_owner hardware accepted duties
      (fun inside => output.prologue_read_owner unit hardware accepted duties phase.declared inside) read owned
  have inside : thread ≤ output.starts.length := by
    have present := (List.getElem?_eq_some_iff.mp phase.declared).1
    rw [unit.starts, List.length_cons] at present
    omega
  obtain ⟨layout, small, positive, depthBound, stack, _⟩ := output.prologue_geometry inside
  obtain ⟨committed, world, agrees⟩ := partition.pending_world vacant accessible
  have headerFits : FB < output.image.Ks := by
    have fits := phase.entryFits
    unfold frei at fits
    unfold FB at fits ⊢
    omega
  have solo := output.loaded_root_tickets loaded.payload inside headerFits
  obtain ⟨reference, below, world, sync⟩ := WeltAt.withTicketReference output.layout_checked.1.withIdle world solo
  have same byte (read : imageBodyEntryReads output E state thread phase.reads byte) :=
    (agrees byte read).trans (below byte (output.body_entry_reads_below_locks layout.ord read)).symm
  have projected := partition.prologue_projection unit hardware accepted duties phase.declared
  have atReference := phase.boundary_agrees reached
    (fun byte read => (same byte (.inr (.inr (.inr read)))).symm.trans (projected byte read))
  obtain ⟨bodyCode, extent⟩ := phase.body_code atReference
  have header := phase.gx_frame unit atReference returnPointer callerFrame
  intro fn args K
  have codeBound : output.image.fp0 < 2 ^ 31 :=
    stack.trans_lt ((Nat.le_add_right _ _).trans_lt (layout.top.trans_lt (layout.ord.trans_lt layout.lay.2.2)))
  have separate : CodeFar (phase.lowered.bodyEntry (imagePrologueFrame output thread)).pc
      phase.lowered.body.1.length (imagePrologueFrame output thread) K :=
    ⟨extent.trans_lt (codeBound.trans (by decide)), header.1.room, extent.trans stack⟩
  have fp : pointer.fp = imagePrologueFrame output thread := congrArg T.fp atBody
  have functions := phase.functions.project atReference (codeBound.trans (by decide)).le
    (fun _ read => .inr (.inl read))
  have bounds : WIn output.image.Y.withIdle (imagePrologueFrame output thread) K K :=
    ⟨output.layout_checked.1.withIdle, output.layout_checked.2.1.withIdle, layout.top, layout.ord, layout.ks⟩
  refine ⟨reference, world, functions, fp.symm ▸ bounds, positive, depthBound, fp.symm ▸ stack, fp.symm ▸ sync, same, ?_,
    (Nat.le_add_left _ _).trans_lt (extent.trans_lt codeBound), ?_, ?_⟩
  · rw [congrArg T.pc atBody, fp]
    exact ⟨Nat.le_refl _, small, header.1, bodyCode, separate, header.2.2, trivial, wstab_true _ _⟩
  · rw [fp]
    exact (phase.entry_header atReference ⟨2, by decide⟩).trans phase.depthWord
  · rw [fp]
    exact header.2.1

/-- At the completed prologue, the actual GX body and emitting IR
    share the canonical return frame and the remaining call capacity. -/
theorem ImageIRState.prologue_body_boundary
    {history ir state thread pointer body} (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingRoot output E history state))
    (vacant : body[thread]? = some none) (unit : ImageModelUnit output E)
    (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) (gates : TorOK output.image.Y O) (visible : SichtOK O)
    (phase : ImageProloguePhase output E thread (.next pointer) (ir.ms.1.view thread) state)
    (reached : MaskedAgreement phase.reads phase.writes phase.finish (ir.ms.1.view thread))
    (atBody : pointer = phase.lowered.bodyEntry (imagePrologueFrame output thread))
    {initialMemory : imageTSO.St} (loaded : LoadedIRImage output initialMemory)
    {rp caller : W} (returnPointer : phase.header ⟨0, by decide⟩ = some rp)
    (callerFrame : phase.header ⟨1, by decide⟩ = some caller) :
    let D := declOf output.compiled.unit
    let fn : D.mitRuhe.Fn := some phase.root.1
    let args := envR phase.root.2
    let original := (speicherR E.sp0).welt []
    let K := output.image.Ks - FB
    ∃ (reference : Mem) (code : D.Fn → List II) (words : Nat),
      let frame := rumpfRahmen output.image.Y.withIdle O.mitRuhe output.image.passes E.P.mitRuhe
        (fun f => f.elim 0 output.image.A) (fun f => f.elim [] code) words (output.image.depth - 1)
        fn pointer.fp K K rp caller original args [] phase.lowered.postcondition
      GleichAuf (imageBodyEntryReads output E state thread phase.reads)
        (projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1 reference ∧
      WIn frame.L frame.fp frame.Ks frame.K ∧
      (∀ target, target ≠ none → FunSpecAt frame.L frame.A frame.C frame.R frame.dv frame.cap target) ∧
      (∀ available, FreiA available state.m thread →
        Rand frame thread [] args original available (E.P.mitRuhe.rumpf fn)
          pointer.pc reference state.m (state.m.speicher.welt []) args) := by
  intro D fn args original K
  obtain ⟨reference, world, functions, geometry, positive, depthBound, aboveCode, sync,
    agrees, pre, codeSize, storedDepth, storedHeader⟩ :=
    matched.prologue_body_frame partition vacant unit hardware accepted duties phase reached atBody
      loaded returnPointer callerFrame
  let depth := output.image.depth - 1
  have nextDepth : depth + 1 = output.image.depth := by dsimp [depth]; omega
  have smallDepth : depth < 2 ^ 64 := by omega
  obtain ⟨code, words, capacity, lowered, installed, _, calls⟩ := output.gx_call_protocol unit functions
    hardware accepted gates visible aboveCode pre.frame smallDepth
  obtain ⟨top, lower, fits⟩ := lowered phase.root.1
  have bodyFits := (phase.lowered.body_top_le lower).trans fits
  have room : phase.lowered.body.2 + (depth + 1) * words ≤ K := by
    rw [nextDepth]
    rw [Nat.add_mul, Nat.one_mul] at capacity
    dsimp only [K]
    omega
  let layout := functionFrame E.P.mitRuhe fn
  have frontier : layout.internalResult ≤ frei (D.mitRuhe.params fn) layout.bodyReserved := by
    have prefixFits := layout.protected_prefix.2
    change layout.internalResult ≤ layout.bodyParams + layout.parameterWords
    unfold FrameLayout.internalStatus at prefixFits
    omega
  have width : FB ≤ K := by
    have frames := phase.entryFits
    unfold frei at frames
    dsimp only [K]
    omega
  have depthCell : reference.rd64 (slot pointer.fp (BitVec.ofNat 64 2)) = some (BitVec.ofNat 64 depth + 1) := by
    rw [show (1 : W) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, nextDepth]
    exact storedDepth
  have envelope : Umf output.image.Y.withIdle (fun f => f.elim 0 output.image.A)
      (fun f => f.elim [] code) (BitVec.ofNat 64 depth) reference pointer.fp K K [] :=
    ⟨installed, depthCell, width, sync, geometry.top.trans geometry.ord⟩
  refine ⟨reference, code, words, agrees, geometry, ?_, ?_⟩
  · intro target real
    cases target with
    | none => exact (real rfl).elim
    | some g => exact calls (some g) (.inl ⟨g, reachB_wurzel E.P.mitRuhe (fsRuhe output.fsA.1) (some g)⟩)
  · intro available free
    exact ⟨⟨_, _, phase.lowered.gx_body_lowered unit, room, codeSize, pre, frontier, envelope,
      storedHeader, world, (fun _ absent => (List.not_mem_nil absent).elim),
      (fun _ absent => (List.not_mem_nil absent).elim)⟩,
      phase.source_boundary hardware accepted free⟩

/-- At a projected entry satisfying the body contract, register the
    pending slot and take the actual first decode step of the body. -/
theorem ImageIRState.admit_body {history ir state body thread}
    {entry : MLage (declOf output.compiled.unit).mitRuhe}
    (matched : ImageIRState output E O history ir state)
    (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingRoot output E history state))
    (vacant : body[thread]? = some none) (position : entry.Ok)
    (program : entry.B.P = E.P.mitRuhe ∧ entry.B.O = O.mitRuhe ∧
      entry.B.passes = output.image.passes ∧ entry.B.L = output.image.Y.withIdle)
    (owner : entry.thr = thread)
    (sourceHead : state.m.faeden thread = entry.M.faeden thread)
    (atBody : ir.ths[thread]? = some (some (.next entry.start)))
    (additionalReads : W → Prop)
    (readable : ∀ byte, additionalReads byte → ∀ j, Faeden.imageRuntimeFootprint output E state.m j byte → j = thread) :
    let reads := imageBodyEntryReads output E state thread additionalReads
    GleichAuf reads (projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1 entry.mb →
    let after : Cfg imageTSO (Res T) := ⟨ir.ms, ir.ths.set thread (some (IR.step entry.start))⟩
    ProcessStep imageTSO actI ir [] after ∧ ImageIRState output E O history after state := by
  intro reads memory after
  have alive := (matched.slots.1 thread).2 (List.getElem?_eq_some_iff.mp atBody).1
  have accessible (byte : W) (read : reads byte) (j : Nat) :=
    matched.body_read_owner hardware accepted duties (readable byte · j) read
  have ready := partition.register_at_boundary vacant position program owner alive (matched.ready thread) sourceHead atBody
    reads (fun _ owns => .inl owns) accessible memory
  have registered : (body.set thread (some (.next entry.start)))[thread]? = some (some (.next entry.start)) :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp vacant).1
  obtain ⟨step, retained⟩ := ready.body_decode registered
  exact ⟨step, matched.stutter (.ofStep step) rfl ⟨_, retained⟩⟩

/-- Move the live root from its completed prologue into the runtime
    relation at its actual first body decode. -/
theorem ImageIRState.enter_body
    {history ir state thread pointer body} (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingRoot output E history state))
    (vacant : body[thread]? = some none) (unit : ImageModelUnit output E)
    (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) (gates : TorOK output.image.Y O) (visible : SichtOK O)
    (phase : ImageProloguePhase output E thread (.next pointer) (ir.ms.1.view thread) state)
    (reached : MaskedAgreement phase.reads phase.writes phase.finish (ir.ms.1.view thread))
    (atBody : pointer = phase.lowered.bodyEntry (imagePrologueFrame output thread))
    {initialMemory : imageTSO.St} (loaded : LoadedIRImage output initialMemory)
    {rp caller : W} (returnPointer : phase.header ⟨0, by decide⟩ = some rp)
    (callerFrame : phase.header ⟨1, by decide⟩ = some caller)
    (running : ir.ths[thread]? = some (some (.next pointer))) :
    let after : Cfg imageTSO (Res T) := ⟨ir.ms, ir.ths.set thread (some (IR.step pointer))⟩
    ProcessStep imageTSO actI ir [] after ∧ ImageIRState output E O history after state := by
  obtain ⟨reference, code, words, agrees, geometry, calls, boundary⟩ :=
    matched.prologue_body_boundary partition vacant unit hardware accepted duties gates visible
      phase reached atBody loaded returnPointer callerFrame
  let D := declOf output.compiled.unit
  let fn : D.mitRuhe.Fn := some phase.root.1
  let args := envR phase.root.2
  let original := (speicherR E.sp0).welt []
  let K := output.image.Ks - FB
  let frame := rumpfRahmen output.image.Y.withIdle O.mitRuhe output.image.passes E.P.mitRuhe
    (fun f => f.elim 0 output.image.A) (fun f => f.elim [] code) words (output.image.depth - 1)
    fn pointer.fp K K rp caller original args [] phase.lowered.postcondition
  let available : D.mitRuhe.Lock → Prop := fun _ => False
  let callees : D.mitRuhe.Fn → Prop := fun f => f ≠ none
  let entry := MLage.atBoundary frame thread [] args original available callees (E.P.mitRuhe.rumpf fn)
    pointer.pc reference state.m (state.m.speicher.welt []) args
  have valid : entry.Ok := MLage.Ok.atBoundary (boundary available (fun _ absent => absent.elim)) geometry rfl calls
  exact matched.admit_body hardware accepted duties partition vacant valid ⟨rfl, rfl, rfl, rfl⟩
    rfl rfl running phase.reads
    (fun _ read _ owned => output.prologue_read_owner unit hardware accepted duties phase.declared read owned) agrees

/-- A running pointer decodes in its current lowered body or prologue.
    A completed prologue enters its body at this same process step. -/
theorem ImageIRState.decode_body_or_prologue
    {history ir state thread pointer} (matched : ImageIRState output E O history ir state)
    (unit : ImageModelUnit output E) (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) (gates : TorOK output.image.Y O) (visible : SichtOK O)
    {initialMemory : imageTSO.St} (loaded : LoadedIRImage output initialMemory)
    (running : ir.ths[thread]? = some (some (.next pointer))) :
    let after : Cfg imageTSO (Res T) := ⟨ir.ms, ir.ths.set thread (some (IR.step pointer))⟩
    (ProcessStep imageTSO actI ir [] after ∧ ImageIRState output E O history after state) ∨
    ∃ body, ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingRoot output E history state) ∧
      body[thread]? = some none ∧ ImageRootPhase output E history (ir.ms.1.view thread) thread (.next pointer) state := by
  intro after
  rcases matched.decode_slot running with advanced | ⟨body, partition, vacant, stub | ⟨phase, atBody, reached⟩⟩
  · exact .inl advanced
  · exact .inr ⟨body, partition, vacant, stub⟩
  · obtain ⟨_, returnPointer⟩ := phase.header_present ⟨0, by decide⟩
    obtain ⟨_, callerFrame⟩ := phase.header_present ⟨1, by decide⟩
    exact .inl (matched.enter_body partition vacant unit hardware accepted duties gates visible
      phase reached atBody loaded returnPointer callerFrame running)

/-- The emitted startup prefix installs its root's prologue while
    leaving every other admitted thread at the same position. -/
theorem ImageIRState.root_stub_enters_prologue {history before state body}
    (matched : ImageIRState output E O history before state)
    (unit : ImageModelUnit output E) (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) (site : ImageStartSite output)
    (declared : E.starts[site.thread]? = some ⟨site.fn, site.args⟩)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingRoot output E history state))
    (pending : body[site.thread]? = some none)
    (unentered : state.m.faeden site.thread = (imageSourceStart E).m.faeden site.thread)
    (initial : RootContractsAtStart E site.fn state.m.speicher) :
    let thread := site.thread
    let entry := site.entry
    let target : T := ⟨BitVec.ofNat 64 (output.image.A site.fn), imagePrologueFrame output thread⟩
    before.ths[thread]? = some (some (.next entry)) →
    ImageRootPhase output E history (before.ms.1.view thread) thread (.next entry) state →
    ∃ memory,
      let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (.next target))⟩
      ProcessPrefix imageTSO actI before [] 30 after ∧ ImageIRState output E O history after state := by
  intro thread entry target running phase
  let root : Σ f : (declOf output.compiled.unit).Fn, Env _ ((declOf output.compiled.unit).params f) :=
    ⟨site.fn, site.args⟩
  have listed : root ∈ ⟨output.compiled.main, output.args⟩ :: output.starts := by
    rw [← unit.starts]
    exact List.mem_of_getElem? declared
  have validArgs (start : _) (member : start ∈ ⟨output.compiled.main, output.args⟩ :: output.starts) :
      ∀ τ (x : Var ((declOf output.compiled.unit).params start.1) τ), ValueValid output.image.Y τ (start.2.get x) := by
    rcases List.mem_cons.mp member with rfl | worker
    · exact fun τ x => mainEnv_valid output.image.Y _ output.args output.pointers τ x
    · exact output.startPlan.starts_valid (initialWorld _ output.initialValid) output.image.Y start worker
  have alive := (matched.slots.1 thread).2 (List.getElem?_eq_some_iff.mp running).1
  have pastLoader : (Res.next entry : Res T) ≠ Runner.Beweis.t4 := by intro same; cases same
  obtain ⟨code, permissions, arguments⟩ := ImageRootPhase.payload declared phase (.inr pastLoader)
  obtain ⟨after, ran, shared, views, changed, frame, words, _, _, depth, bytes, buffered, _⟩ :=
    site.body_prefix code running permissions arguments
  have writes := imageStackFootprint_agree site.bounded changed
  have args := (envAt_encoding (reserved := 0) (L := output.image.Y) root.2).mpr ⟨validArgs root listed, words⟩
  obtain ⟨committed, world, initialReads⟩ :=
    partition.prologue_world unit hardware accepted duties pending declared
  obtain ⟨inputs, snapshots⟩ := output.prologue_sources world (fun byte read above =>
    (writes byte (fun stack => (Nat.not_le_of_lt (imageStackFootprint_before_world stack)) above)).trans
      (initialReads byte read))
  obtain ⟨entryPhase, _, _, _⟩ := output.enter_prologue unit O root declared alive unentered
    (Emitted.function_semantics_at bytes) initial inputs snapshots frame args depth
  let footprint := Faeden.imageRuntimeFootprint output E state.m
  have owns (byte : W) (stack : imageStackFootprint output thread byte) : footprint thread byte :=
    .inl (.inl stack)
  have exclusive (byte : W) (stack : imageStackFootprint output thread byte) (j : Nat)
      (other : footprint j byte) : j = thread :=
    imageStackFootprint_owner (fun _ _ h => Faeden.imageRuntimeFootprint_placed output.layout_checked.1.withIdle h)
      stack other
  have kept := partition.advance_pending_stack
    (after := ⟨after, before.ths.set thread (some (.next target))⟩) (r := .next target)
    owns pending rfl (.inr ⟨entryPhase⟩) shared views
    (buffered footprint (fun byte stack => ⟨owns byte stack, fun j => exclusive byte stack j⟩) partition.1) writes
  exact ⟨after, ran, matched.stutter ran shared ⟨body, kept⟩⟩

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
    (quiet : let x := positions thread
      Segment x.B.O x.B.passes x.B.R x.Agl x.Cg carriers x.eb x.σ x.ρ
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
  obtain ⟨next, reached, slots, foreign, runtime, trace, ready, owners⟩ :=
    image_body_publish partition.1 partition.2.1 matched.slots matched.foreignTrace related
      partition.2.2.2 pastLoader indices registered quiet control boundary agree free covers permissions
  have footprint : Faeden.imageRuntimeFootprint output E next.m = Faeden.imageRuntimeFootprint output E state.m := by
    funext issuer byte
    simp only [Faeden.imageRuntimeFootprint, Faeden.imageProtectedFootprint, Faeden.protectedCellFootprint, owners]
  obtain ⟨tickets, registry⟩ := matched.locks
  have keeps := registry.transport (nextMemory := ir.ms.1.m) output.layout_checked.2.2.withIdle bound
    (fun _ byte _ => GleichAt.refl _ byte) (fun lock issuer => by rw [owners issuer])
  refine ⟨next, ⟨slots, foreign, ?_, ⟨tickets, keeps⟩, ready.symm ▸ matched.ready⟩, reached, trace⟩
  rw [footprint]
  exact runtime

end Gabbro.Stage0
