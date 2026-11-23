module

public import Stage0.Senke.Bild.Ruf.Entry.Prologue
public import Stage0.Senke.Bild.Ruf.Entry.Buffer
public import Stage0.Senke.Bild.Mehr.Ort.LockFootprint
public import Stage0.Senke.Bild.Ruf.Idle.CallProtocol
import Stage0.Senke.Bild.Ruf.Idle.Bodies
import Grammatik.Nebenlaeufigkeit.Sperren.Ruhe.MitRuheSemantik.T4
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz
  Gabbro.Grammatik.Parser.UebersetzeAllg Senke Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)} {memory : imageTSO.St}

/-- An IR segment either stays silent or ends at its first host
    observation. The observed answer is checked at that exact endpoint,
    before any later segment can reuse the result area. -/
inductive ImageIRSegment : Cfg imageTSO (Res T) → List Ev → Cfg imageTSO (Res T) → Prop where
  | silent {before after count} :
    ProcessPrefix imageTSO actI before [] count after → ImageIRSegment before [] after
  | observed {before cut after count event} :
    ProcessPrefix imageTSO actI before [] count cut →
    ProcessStep imageTSO actI cut [event] after → ImageIRSegment before [event] after

/-- Segment refinement at the compiler boundary. The endpoint of a
    silent segment may lie inside any generated block. -/
structure ImageIRRefinement (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (memory : imageTSO.St) where
  related : List Ev → Cfg imageTSO (Res T) → FadenMaschine (declOf output.compiled.unit).mitRuhe → Prop
  initial : related [] (output.irEntry memory) (imageSourceStart E)
  consistent : ∀ history ir state, related history ir state →
    ImageSlotsMatch output E O history ir state ∧ ImageForeignTrace output history state ∧
      ImageRuntimeMatches output E O history ir state (ImagePendingRoot output E history state)
  segment : ∀ {history before state events after}, related history before state →
    ImageIRSegment before events after →
    ∃ next, related (history ++ events) after next ∧ ImageReach output E O state next ∧
      (events = [] → imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf) ∧
      ∀ event ∈ events, ImageObservation output E O state next after event
  stop : ∀ {history before state last ending}, related history before state →
    Tr imageTSO actI before last ending 1 → ending ≠ .lauf →
    ∃ next, ImageReach output E O state next ∧ ImageStopMatches output O next history last ending

/-- The runtime relation uses the ownership footprint of the current GX
    state. Its lock words, pending roots and bodies refer to the same IR
    configuration and history. -/
structure ImageIRState (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (O : Orakel (declOf output.compiled.unit))
    (history : List Ev) (ir : Cfg imageTSO (Res T))
    (source : FadenMaschine (declOf output.compiled.unit).mitRuhe) : Prop where
  slots : ImageSlotsMatch output E O history ir source
  foreignTrace : ImageForeignTrace output history source
  runtime : ImageRuntimeMatchesAt (Faeden.imageRuntimeFootprint output E source.m)
    output E O history ir source (ImagePendingEntry output E history source)
  locks : ∃ tickets : (declOf output.compiled.unit).mitRuhe.Lock → Faeden.Zustand (output.starts.length + 1),
    Faeden.ImageTicketStates output.image.Y.withIdle ir.ms.1.m source.m tickets
  ready : ∀ thread, source.wartet thread = []
  allocatedBuffers : ImageIdleBuffers ir

theorem ImageIRState.consistent {history ir source} (matched : ImageIRState output E O history ir source) :
    ImageSlotsMatch output E O history ir source ∧ ImageForeignTrace output history source ∧
      ImageRuntimeMatches output E O history ir source (ImagePendingRoot output E history source) := by
  obtain ⟨body, partition⟩ := matched.runtime
  exact ⟨matched.slots, matched.foreignTrace, _, body, partition.map_pending ImagePendingEntry.forget⟩

/-- The loaded production image establishes the runtime relation with
    empty foreign history and the initial state of every ticket lock. -/
theorem LoadedIRImage.refinement_start (loaded : LoadedIRImage output memory)
    (unit : ImageModelUnit output E)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true) :
    ImageIRState output E O [] (output.irEntry memory) (imageSourceStart E) := by
  obtain ⟨slots, foreign, ⟨body, partition⟩, tickets⟩ := loaded.initial_lock_projection unit accepted O
  exact ⟨slots, foreign, ⟨body, partition.map_pending (fun {_ thread _} stub =>
      .inl ⟨stub, RootEntrySource.initial E thread⟩)⟩, ⟨_, tickets⟩, fun _ => rfl,
    fun thread _ => loaded.emptyBuffers thread⟩

/-- Every reachable GX callee has exactly the code installed by the
    production compiler in the same table and frame budget. -/
theorem Emitted.installed_gx_call_graph {actual : Mem} (unit : ImageModelUnit output E)
    (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (functions : output.IRFunctionSemantics actual) (root : (declOf output.compiled.unit).Fn) :
    ∃ (code : (declOf output.compiled.unit).Fn → List II) (frameWords : Nat),
      FB + (output.image.depth + 1) * frameWords ≤ output.image.Ks ∧
      ∀ target : (declOf output.compiled.unit).mitRuhe.Fn,
        reachB E.P.mitRuhe (fsRuhe output.fsA.1) (some root) target = true →
        ∃ fn top, target = some fn ∧
          lowFun output.image.passes E.P.mitRuhe (fun f => f.elim 0 output.image.A)
            output.image.Y.withIdle target = some (code fn, top) ∧ top ≤ frameWords ∧
          CodeAt actual (BitVec.ofNat 64 (output.image.A fn)) (code fn) ∧
          output.image.A fn + 16 * (code fn).length ≤ output.image.fp0 := by
  obtain ⟨code, frameWords, space, definitions, _⟩ := functions
  refine ⟨code, frameWords, space, ?_⟩
  intro target reachable
  cases target with
  | none =>
    rw [output.checked_calls_exclude_idle hardware accepted root] at reachable
    cases reachable
  | some fn =>
    obtain ⟨top, lowered, fitsFrame, installed, fitsCode⟩ := definitions fn
    refine ⟨fn, top, rfl, ?_, fitsFrame, installed, fitsCode⟩
    rw [unit.program, lowFun_withIdle]
    exact lowered

/-- The code table in the checked image satisfies the actual call-frame
    premise at every allocated stack address. Its protocol uses the
    same code table and capacity as the production lowering. -/
theorem Emitted.IRFunctionSemantics.installed_call_frame {actual : Mem}
    (functions : output.IRFunctionSemantics actual)
    {fp : W} {K : Nat} (stack : output.image.fp0 ≤ fp.toNat) (frame : FrameOK actual fp K) :
    ∃ (code : (declOf output.compiled.unit).Fn → List II) (frameWords : Nat),
      FB + (output.image.depth + 1) * frameWords ≤ output.image.Ks ∧
      (∀ fn, ∃ top, lowFun output.image.passes output.compiled.program output.image.A output.image.Y fn =
        some (code fn, top) ∧ top ≤ frameWords) ∧
      PCode actual output.image.A code fp K ∧
      ∀ (oracle : Orakel (declOf output.compiled.unit)), TorOK output.image.Y oracle → SichtOK oracle →
        ∀ depth, depth < 2 ^ 64 →
          FunSpec output.image.Y output.image.A code
            (rufAt output.compiled.program oracle output.image.passes depth)
            (BitVec.ofNat 64 depth) ((depth + 1) * frameWords) := by
  obtain ⟨code, frameWords, space, definitions, protocol⟩ := functions
  have present : PCode actual output.image.A code fp K := by
    intro fn
    obtain ⟨_, _, _, installed, below⟩ := definitions fn
    have fits := below.trans stack |>.trans_lt fp.isLt
    have numeric : (BitVec.ofNat 64 (output.image.A fn)).toNat = output.image.A fn := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨installed, by
      unfold CodeFar
      rw [numeric]
      exact ⟨fits, frame.room, below.trans stack⟩⟩
  exact ⟨code, frameWords, space, (fun fn => let ⟨top, lower, fits, _, _⟩ := definitions fn; ⟨top, lower, fits⟩),
    present, protocol⟩

/-- The emitted function table supplies the GX call protocol for every
    real callee, using the installed addresses and common frame capacity. -/
theorem Emitted.gx_call_protocol {actual : Mem} (unit : ImageModelUnit output E)
    (functions : output.IRFunctionSemantics actual)
    (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (gates : TorOK output.image.Y O) (visible : SichtOK O)
    {fp : W} {K depth : Nat} (stack : output.image.fp0 ≤ fp.toNat)
    (frame : FrameOK actual fp K) (depthFits : depth < 2 ^ 64) :
    let gx := rufAt E.P.mitRuhe O.mitRuhe output.image.passes depth
    ∃ (code : (declOf output.compiled.unit).Fn → List II) (frameWords : Nat),
      FB + (output.image.depth + 1) * frameWords ≤ output.image.Ks ∧
      (∀ fn, ∃ top, lowFun output.image.passes output.compiled.program output.image.A output.image.Y fn =
        some (code fn, top) ∧ top ≤ frameWords) ∧
      PCode (D := (declOf output.compiled.unit).mitRuhe) actual
        (fun f => f.elim 0 output.image.A) (fun f => f.elim [] code) fp K ∧
      output.image.Y.withIdle.fa = (fun f => f.elim 0 output.image.A) ∧
      ∀ target : (declOf output.compiled.unit).mitRuhe.Fn,
        ((∃ root : (declOf output.compiled.unit).Fn,
          reachB E.P.mitRuhe (fsRuhe output.fsA.1) (some root) target = true) ∨
          ∃ n, ∃ pointer : Wert (declOf output.compiled.unit).mitRuhe (.fnptr (n + 1)), pointer.1 = target) →
        FunSpecAt output.image.Y.withIdle (fun g => g.elim 0 output.image.A) (fun g => g.elim [] code)
          gx (BitVec.ofNat 64 depth) ((depth + 1) * frameWords) target := by
  intro gx
  obtain ⟨code, frameWords, space, lowered, installed, protocol⟩ := functions.installed_call_frame stack frame
  have spec := protocol O gates visible depth depthFits
  have addresses : PCode actual output.image.Y.fa code fp K := spec.addr.symm ▸ installed
  have idle := addresses.withIdle frame.room
  change PCode (D := (declOf output.compiled.unit).mitRuhe) actual
    (fun f => f.elim 0 output.image.Y.fa) (fun f => f.elim [] code) fp K at idle
  rw [spec.addr] at idle
  have transport : RufRu (rufAt output.compiled.program O output.image.passes depth) gx := by
    dsimp only [gx]
    rw [unit.program]
    exact rufAt_mitRuhe output.compiled.program O output.image.passes depth
  have layoutAddresses : output.image.Y.withIdle.fa = (fun f => f.elim 0 output.image.A) := by
    change (fun f : (declOf output.compiled.unit).mitRuhe.Fn => f.elim 0 output.image.Y.fa) = _
    rw [spec.addr]
  refine ⟨code, frameWords, space, lowered, idle, layoutAddresses, ?_⟩
  intro target eligible
  apply FunSpecAt.of_real_target (spec.run_withIdle transport output.layout_checked.1 output.layout_checked.2.1)
  rcases eligible with ⟨root, reached⟩ | ⟨_, pointer, rfl⟩
  · intro synthetic
    rw [synthetic, output.checked_calls_exclude_idle hardware accepted root] at reached
    cases reached
  · exact idle_pointer_ne_none pointer

private theorem processStep_eventCount {M : MemSys} {θ : Type} {act : θ → Res θ}
    {before after : Cfg M θ} {events : List Ev} (step : ProcessStep M act before events after) :
    events.length ≤ 1 := by
  have counted := (step.prepend (.nil after)).events_le_steps
  simpa only [List.append_nil, Nat.zero_add] using counted

private theorem singleObservation {before after : Cfg imageTSO (Res T)} {events : List Ev}
    (step : ProcessStep imageTSO actI before events after) : events = [] ∨ ∃ event, events = [event] := by
  have length := processStep_eventCount step
  cases events with
  | nil => exact .inl rfl
  | cons event rest =>
    have empty : rest = [] := List.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ length))
    exact .inr ⟨event, congrArg (event :: ·) empty⟩

/-- A host observation keeps its issuing source site when preceded by
    source steps that contribute no foreign call. -/
theorem ImageObservation.prepend_silent
    {before site after : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {returned : Cfg imageTSO (Res T)} {event : Ev}
    (advanced : ImageReach output E O before site)
    (quiet : imageSourceForeignEvents site.m.lauf = imageSourceForeignEvents before.m.lauf)
    (observed : ImageObservation output E O site after returned event) :
    ImageObservation output E O before after returned event := by
  rcases observed with gate | ⟨internal, same⟩
  · obtain ⟨anchor, store, routine, world, args, reached, remained, alive, key, trace, shared, reply⟩ := gate
    exact .inl ⟨anchor, store, routine, world, args, imageReach_trans advanced reached, remained,
      alive, key, trace.trans (congrArg (· ++ [(event.1, routine)]) quiet), shared, reply⟩
  · exact .inr ⟨internal, same.trans quiet⟩

/-- Construct segment refinement by checking each continuing process step
    at its actual endpoint. The silent prefix is traversed without losing
    the trace equality needed to position the final observation. -/
def ImageIRRefinement.of_step
    (related : List Ev → Cfg imageTSO (Res T) →
      FadenMaschine (declOf output.compiled.unit).mitRuhe → Prop)
    (initial : related [] (output.irEntry memory) (imageSourceStart E))
    (consistent : ∀ history ir state, related history ir state →
      ImageSlotsMatch output E O history ir state ∧ ImageForeignTrace output history state ∧
      ImageRuntimeMatches output E O history ir state (ImagePendingRoot output E history state))
    (step : ∀ {history before state events after}, related history before state →
      ProcessStep imageTSO actI before events after →
      ∃ next, related (history ++ events) after next ∧ ImageReach output E O state next ∧
        (events = [] → imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf) ∧
        ∀ event ∈ events, ImageObservation output E O state next after event)
    (stop : ∀ {history before state last ending}, related history before state →
      Tr imageTSO actI before last ending 1 → ending ≠ .lauf →
      ∃ next, ImageReach output E O state next ∧ ImageStopMatches output O next history last ending) :
    ImageIRRefinement output E O memory where
  related := related
  initial := initial
  consistent := consistent
  stop := stop
  segment := by
    have silent {before after : Cfg imageTSO (Res T)} {events : List Ev} {count : Nat}
        (path : ProcessPrefix imageTSO actI before events count after) :
        events = [] → ∀ {history state}, related history before state →
          ∃ next, related history after next ∧ ImageReach output E O state next ∧
            imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf := by
      induction path with
      | nil =>
        intro _ history state matched
        exact ⟨state, matched, .start, rfl⟩
      | cons first _ rest =>
        intro quiet history state matched
        obtain ⟨noEvent, tailQuiet⟩ := List.append_eq_nil_iff.mp quiet
        obtain ⟨middle, matched', advanced, withoutCall, _⟩ := step matched first
        rw [noEvent, List.append_nil] at matched'
        obtain ⟨next, endpoint, reached, same⟩ := rest tailQuiet matched'
        exact ⟨next, endpoint, imageReach_trans advanced reached, same.trans (withoutCall noEvent)⟩
    intro history before state events after matched segment
    cases segment with
    | silent path =>
      obtain ⟨next, endpoint, advanced, quiet⟩ := silent path rfl matched
      exact ⟨next, by simpa only [List.append_nil] using endpoint, advanced, fun _ => quiet,
        fun _ member => nomatch member⟩
    | observed path returned =>
      obtain ⟨site, matched', reached, quiet⟩ := silent path rfl matched
      obtain ⟨next, endpoint, advanced, _, observations⟩ := step matched' returned
      refine ⟨next, endpoint, imageReach_trans reached advanced, ?_, ?_⟩
      · intro empty
        cases empty
      · intro event member
        exact (observations event member).prepend_silent reached quiet

/-- Silent IR stretches preserve the allocation and retirement of slots.
    An advancing GX segment keeps the retirement evidence for every
    source head it leaves in place. -/
theorem ImageSlotsMatch.follow_silent {history : List Ev}
    {before after : Cfg imageTSO (Res T)} {count : Nat}
    {state next : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (slots : ImageSlotsMatch output E O history before state)
    (execution : ProcessPrefix imageTSO actI before [] count after)
    (advanced : ImageReach output E O state next) (live : next.lebt = state.lebt)
    (heads : ∀ thread, before.ths[thread]? = some none → next.m.faeden thread = state.m.faeden thread) :
    ImageSlotsMatch output E O history after next := by
  have retired_unchanged (thread : Nat) : after.ths[thread]? = some none → before.ths[thread]? = some none := by
    have setPreserves {slots : List (Option (Res T))} {issuer : Nat} {previous control : Res T}
        (active : slots[issuer]? = some (some previous))
        (retired : (slots.set issuer (some control))[thread]? = some none) : slots[thread]? = some none := by
      by_cases owns : thread = issuer
      · subst thread
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp active).1] at retired
        cases retired
      · rwa [List.getElem?_set_ne (Ne.symm owns)] at retired
    have noRetire {a b : Cfg imageTSO (Res T)} {events : List Ev}
        (step : ProcessStep imageTSO actI a events b) (quiet : events = [])
        (retired : b.ths[thread]? = some none) : a.ths[thread]? = some none := by
      cases step with
      | tau => exact retired
      | priv active _ | ask active _ _ _ _ => exact setPreserves active retired
      | exit | cloneNo | clone => cases quiet
    have follow {a b : Cfg imageTSO (Res T)} {events : List Ev} {steps : Nat}
        (path : ProcessPrefix imageTSO actI a events steps b) :
        events = [] → b.ths[thread]? = some none → a.ths[thread]? = some none := by
      induction path with
      | nil => exact fun _ retired => retired
      | cons step _ ih =>
        intro quiet retired
        obtain ⟨first, rest⟩ := List.append_eq_nil_iff.mp quiet
        exact noRetire step first (ih rest retired)
    exact follow execution rfl
  refine ⟨fun thread => by rw [execution.silent_slots rfl, live]; exact slots.1 thread, ?_⟩
  intro thread retired
  have beforeSlot := retired_unchanged thread retired
  rcases slots.2 thread beforeSlot with finished | ⟨atExit, req, earlier, reached, since, head, binding, number, last⟩
  · left
    unfold FertigG at finished ⊢
    rw [heads thread beforeSlot]
    exact finished
  · exact .inr ⟨atExit, req, earlier, reached, imageReach_trans since advanced,
      (heads thread beforeSlot).trans head, binding, number, last⟩

/-- Decoding and other silent transitions with unchanged committed
    memory preserve the slots, foreign history and lock words when
    their body and root partition advances. -/
theorem ImageIRState.stutter {history before after state count}
    (matched : ImageIRState output E O history before state)
    (path : ProcessPrefix imageTSO actI before [] count after)
    (committed : after.ms.1.m = before.ms.1.m)
    (runtime : ImageRuntimeMatchesAt (Faeden.imageRuntimeFootprint output E state.m)
      output E O history after state (ImagePendingEntry output E history state)) :
    ImageIRState output E O history after state :=
  ⟨matched.slots.follow_silent path .start rfl (fun _ _ => rfl), matched.foreignTrace, runtime,
    committed.symm ▸ matched.locks, matched.ready, matched.allocatedBuffers.follow path⟩

/-- Compose entire silent stretches of the IR execution at its
    observations. Only the last stretch can end inside a block without
    reaching another observation. -/
theorem ImageIRRefinement.follow (refinement : ImageIRRefinement output E O memory)
    {history events : List Ev} {before after : Cfg imageTSO (Res T)} {count : Nat}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (run : ProcessPrefix imageTSO actI before events count after)
    (initial : refinement.related history before state) :
    ∃ next, refinement.related (history ++ events) after next ∧ ImageReach output E O state next := by
  suffices follow :
      ∀ {current finish : Cfg imageTSO (Res T)} {future : List Ev} {steps : Nat},
        ProcessPrefix imageTSO actI current future steps finish →
        ∀ {anchor silentSteps previous origin},
          ProcessPrefix imageTSO actI anchor [] silentSteps current →
          refinement.related previous anchor origin →
          ∃ next, refinement.related (previous ++ future) finish next ∧ ImageReach output E O origin next
    from follow run (.nil before) initial
  intro current finish future steps path
  induction path with
  | nil =>
    intro anchor silentSteps previous origin silent matched
    obtain ⟨next, endpoint, reached, _, _⟩ := refinement.segment matched (.silent silent)
    exact ⟨next, endpoint, reached⟩
  | cons step _ tail =>
    intro anchor silentSteps previous origin silent matched
    rcases singleObservation step with quiet | ⟨event, observed⟩
    · subst_vars
      exact tail (silent.trans (.ofStep step)) matched
    · subst_vars
      obtain ⟨middle, advanced, first, _, _⟩ := refinement.segment matched (.observed silent step)
      obtain ⟨next, endpoint, rest⟩ := tail (.nil _) advanced
      exact ⟨next, by simpa only [List.append_assoc] using endpoint, imageReach_trans first rest⟩

theorem ImageIRRefinement.terminal_from (refinement : ImageIRRefinement output E O memory)
    {history events : List Ev} {ending : Ende} {count : Nat} {ir : Cfg imageTSO (Res T)}
    {source : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (matched : refinement.related history ir source)
    (run : Tr imageTSO actI ir events ending count) (stopped : ending ≠ .lauf) :
    ∃ earlier last state, events = earlier ++ last ∧ ImageReach output E O source state ∧
      ImageStopMatches output O state (history ++ earlier) last ending := by
  obtain ⟨_, earlier, last, _, path, finish, eventsEq, _⟩ := run.split_stop stopped
  obtain ⟨_, retained, reached⟩ := refinement.follow path matched
  obtain ⟨next, advanced, exactStop⟩ := refinement.stop retained finish stopped
  exact ⟨earlier, last, next, eventsEq, imageReach_trans reached advanced, exactStop⟩

theorem ImageIRRefinement.terminal (refinement : ImageIRRefinement output E O memory)
    {events : List Ev} {ending : Ende} {count : Nat}
    (run : Tr imageTSO actI (output.irEntry memory) events ending count) (stopped : ending ≠ .lauf) :
    ∃ earlier last state, events = earlier ++ last ∧
      ImageReach output E O (imageSourceStart E) state ∧ ImageStopMatches output O state earlier last ending := by
  simpa only [List.nil_append] using refinement.terminal_from refinement.initial run stopped

/-- A terminal IR microstep either sees a stopped control already in
    its slot or executes the actual process exit. An answer to a request
    installs its continuation before that continuation can stop. -/
theorem image_ir_terminal_step {ir : Cfg imageTSO (Res T)} {events : List Ev} {ending : Ende}
    (run : Tr imageTSO actI ir events ending 1) (stopped : ending ≠ .lauf) :
    (events = [] ∧ ∃ (i : Nat) (control : Res T), ir.ths[i]? = some (some control) ∧
      Res.ende control = some ending) ∨
      ∃ (i : Nat) (request : Req) (resume : Ans → Res T), ir.ths[i]? = some (some (.ask (.sys request) resume)) ∧
        request.nr.toNat = NR_EXIT_GROUP ∧ events = [(i, request, none)] ∧ ending = .exit request.a1 := by
  have zero {c : Cfg imageTSO (Res T)} {l : List Ev} {e : Ende} (tail : Tr imageTSO actI c l e 0) :
      e = .lauf := by cases tail; rfl
  cases run with
  | tau _ tail => exact (stopped (zero tail)).elim
  | priv _ _ tail => exact (stopped (zero tail)).elim
  | ask _ _ _ _ _ tail => exact (stopped (zero tail)).elim
  | exit _ _ _ tail => exact (stopped (zero tail)).elim
  | cloneNo _ _ _ _ _ tail => exact (stopped (zero tail)).elim
  | clone _ _ _ _ _ _ tail => exact (stopped (zero tail)).elim
  | stop ready termination =>
    rename_i i control
    have exactStop : Res.ende control = some ending := by
      cases control <;> exact termination
    exact .inl ⟨rfl, i, control, ready, exactStop⟩
  | askStop ready action ordinary answered termination =>
    rename_i control o resume reply memory
    cases control <;> cases action
    cases termination
  | cloneNoStop ready action answered negative termination =>
    rename_i control resume reply memory
    cases control <;> cases action
    cases termination
  | exitGroup ready action number =>
    rename_i i control request resume
    cases control <;> cases action
    exact .inr ⟨i, request, _, ready, number, rfl, rfl⟩

/-- Every successful production compilation exports the model unit
    accepted by the checker and refines every execution of its exact IR.
    The conclusion contains the full GX goal on every matched endpoint. -/
def Stage0Correct : Prop :=
  ∀ (source : String) (reserve : Nat) (options : Profil.Options) (bytes : List B),
    irBild source reserve options = .ok bytes →
    ∃ output : Emitted source reserve options,
      let E := output.checkedUnit.unit
      emit source reserve options = .ok output ∧ output.bytes = bytes ∧
      CanonicalSourceProgram output.compiled ∧ ImageModelUnit output E ∧
      akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true ∧
      ∀ (O : Orakel (declOf output.compiled.unit)),
        CallSitePflicht E → ForeignVertrag E O →
        HardwareAnnahmenHw O E.Q → TorOK output.image.Y O → ImageGateAnswers output.image.Y O →
        ImageFutexAnswers → SichtOK O →
        ∀ (memory : imageTSO.St), LoadedIRImage output memory →
        output.IRFunctionSemantics memory.1.m ∧
          (∀ finish events count, ProcessPrefix imageTSO actI (output.irEntry memory) events count finish →
            ∃ state, ImageReach output E O (imageSourceStart E) state ∧
              ImageSlotsMatch output E O events finish state ∧ ImageForeignTrace output events state ∧
              ImageRuntimeMatches output E O events finish state (ImagePendingRoot output E events state) ∧
              ImageGoalAt output E O state) ∧
          (∀ events ending count, Tr imageTSO actI (output.irEntry memory) events ending count →
            ending ≠ .fault ∧ ending ≠ .unk ∧
            (ending ≠ .lauf → ∃ earlier last state, events = earlier ++ last ∧
              ImageReach output E O (imageSourceStart E) state ∧
              ImageStopMatches output O state earlier last ending ∧ ImageGoalAt output E O state))

/-- The production checker and canonical AST discharge the source side.
    A segment proof over the Lean IR supplies the execution side for the
    same model unit and initialized image. -/
theorem stage0_correct_of_ir_refinement
    (refineIR : ∀ (source : String) (reserve : Nat) (options : Profil.Options)
      (output : Emitted source reserve options), emit source reserve options = .ok output →
      let E := output.checkedUnit.unit
      ∀ (O : Orakel (declOf output.compiled.unit)),
        CallSitePflicht E → ForeignVertrag E O →
        HardwareAnnahmenHw O E.Q → TorOK output.image.Y O → ImageGateAnswers output.image.Y O →
        ImageFutexAnswers → SichtOK O →
        ∀ (memory : imageTSO.St), LoadedIRImage output memory →
          Nonempty (ImageIRRefinement output E O memory)) :
    Stage0Correct := by
  intro source reserve options bytes wrote
  obtain ⟨output, emitted, payload, canonical, model, accepted, posts, duties⟩ := irBild_checkImageUnit wrote
  let E := output.checkedUnit.unit
  refine ⟨output, emitted, payload, canonical, model, accepted, ?_⟩
  intro oracle calls foreign hardware gates answers futex visibility memory loaded
  obtain ⟨refinement⟩ := refineIR source reserve options output emitted oracle calls foreign hardware gates
    answers futex visibility memory loaded
  have goal {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
      (reached : ImageReach output E oracle (imageSourceStart E) state) : ImageGoalAt output E oracle state :=
    gabbro_ziel akzeptiertX_pruefer _ E output.fsA output.lsA output.csA accepted duties calls posts oracle
      foreign hardware output.image.passes _ _ (laufzeit_initRuhe E) _ _ reached
  refine ⟨loaded.function_semantics, ?_, ?_⟩
  · intro finish events count run
    obtain ⟨state, matched, reached⟩ := refinement.follow run refinement.initial
    obtain ⟨slots, observations, runtime⟩ := refinement.consistent events finish state matched
    exact ⟨state, reached, slots, observations, runtime, goal reached⟩
  · intro events ending count run
    have stops (stopped : ending ≠ .lauf) := refinement.terminal run stopped
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      obtain ⟨_, _, _, _, _, _, _, _, _, impossible, _⟩ := stops (by decide)
      cases impossible
    · rintro rfl
      obtain ⟨_, _, _, _, _, _, _, _, _, impossible, _⟩ := stops (by decide)
      cases impossible
    · intro stopped
      obtain ⟨earlier, last, state, trace, reached, matched⟩ := stops stopped
      exact ⟨earlier, last, state, trace, reached, matched, goal reached⟩

end Gabbro.Stage0
