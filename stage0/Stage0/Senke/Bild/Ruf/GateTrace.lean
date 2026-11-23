module

public import Stage0.Senke.Images.Correctness
import Stage0.Senke.Bild.Mehr.ImageTransition
import Stage0.Senke.Welt.Spans.IdleValue
import Grammatik.Nebenlaeufigkeit.Sperren.Ruhe.MitRuheSemantik.T2
import Grammatik.Nebenlaeufigkeit.Sperren.Ruhe.MitRuheSperre.Teil1
import Mathlib.Data.List.Forall2

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz
  Gabbro.Grammatik.Parser.UebersetzeAllg Gabbro.Stage0.Senke Runner Runner.IR Runner.Beweis Runner.Mach
open Gabbro.Stage0.Senke.BildMehr

variable {src : String} {reserve : Nat} {options : Profil.Options}

/-- A non-internal host event requires an appended source call in the
    current observation relation. -/
theorem ImageObservation.source_call [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {before after : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {returned : Cfg imageTSO (Res T)} {event : Ev}
    (observed : ImageObservation output E O before after returned event)
    (external : imageCanBeInternal event = false) :
    ∃ routine, imageSourceForeignEvents after.m.lauf =
      imageSourceForeignEvents before.m.lauf ++ [(event.1, routine)] := by
  rcases observed with gate | ⟨internal, _⟩
  · obtain ⟨_, _, routine, _, _, _, _, _, _, recorded, _⟩ := gate
    exact ⟨routine, recorded⟩
  · rw [external] at internal
    cases internal

/-- A guarded oracle call contributes exactly one source foreign event.
    Reading the arguments and recording the declared writes retain their
    order in the full run without adding another foreign event. -/
theorem imageSourceForeignEvents_call {D : Deklaration} {O : Orakel D} (oracle : GutO O)
    (thread : Faden) (routine : D.Ax) (before : World D) (held : List (Res D))
    (reads : List (D.Tab ⊕ D.Glob)) (arguments : Env D (D.aparams routine))
    (writeTabs : ∀ t, D.aschreibt routine t = true → ∀ l, Sum.inl l ∈ D.braucht t → l ∈ before.haelt)
    (writeGlobs : ∀ g, D.agschreibt routine g = true → ∀ l, Sum.inl l ∈ D.gbraucht g → l ∈ before.haelt)
    {added : List (Ereignis D)}
    (events : (O.wirkt routine ((before.lese held reads).fragt (.inl routine)) arguments).1.spur =
      added ++ before.spur) :
    imageSourceForeignEvents (rufEigenG thread added) = [(thread, routine)] := by
  let readEvent : D.Tab ⊕ D.Glob → Ereignis D := fun carrier => match carrier with
    | .inl table => .zugriff table false held before.haelt
    | .inr global => .gzugriff global false held before.haelt
  let question := (before.lese held reads).fragt (.inl routine)
  have sameHeld : question.haelt = before.haelt := by
    change (before.lese held reads).haelt = before.haelt
    exact lese_haelt before held reads
  obtain ⟨tabs, globs, visible, _, _, _, _, _, _, written⟩ :=
    (oracle routine question arguments).2.2 (sameHeld.symm ▸ writeTabs) (sameHeld.symm ▸ writeGlobs)
  let writes := axiomSpur tabs globs routine visible question.haelt
  have logEq : added = writes ++ [.fremd (.inl routine)] ++ reads.map readEvent := by
    apply List.append_cancel_right (bs := before.spur)
    change (O.wirkt routine question arguments).1.spur = added ++ before.spur at events
    rw [← events, written]
    simp only [question, writes, World.fragt, World.lese, World.merke, readEvent, List.append_assoc] <;> rfl
  let observation : Ereignis D → Option (Faden × D.Ax) := fun event => match event with
    | .fremd (.inl called) => some (thread, called)
    | _ => none
  have readsSilent : (reads.map readEvent).filterMap observation = [] := by
    rw [List.filterMap_map]
    apply List.filterMap_eq_nil_iff.mpr
    intro carrier _
    cases carrier <;> rfl
  have writesSilent : writes.filterMap observation = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro event member
    rcases axiomSpur_mem member with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have projected : ((writes ++ [Ereignis.fremd (.inl routine)] ++ reads.map readEvent).reverse).filterMap
      observation = [(thread, routine)] := by
    simp only [List.reverse_append, List.filterMap_append, List.filterMap_reverse,
      readsSilent, writesSilent, List.reverse_nil, List.nil_append, List.append_nil]
    rfl
  rw [logEq, imageSourceForeignEvents, rufEigenG, List.filterMap_map]
  exact projected

/-- Internal runner requests leave the foreign history intact when the
    corresponding GX segment adds no foreign event. -/
theorem ImageForeignTrace.appendInternal {output : Emitted src reserve options}
    {history events : List Ev} {before after : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (matched : ImageForeignTrace output history before)
    (internal : ∀ event ∈ events, imageCanBeInternal event = true)
    (silent : imageSourceForeignEvents after.m.lauf = imageSourceForeignEvents before.m.lauf) :
    ImageForeignTrace output (history ++ events) after := by
  have noCalls : ImageForeignTraceAlignment output events [] := by
    induction events with
    | nil => exact .nil
    | cons event rest ih =>
      exact .internal (internal event List.mem_cons_self)
        (ih (fun later member => internal later (List.mem_cons_of_mem _ member)))
  unfold ImageForeignTrace at matched ⊢
  rw [silent, ← List.append_nil (imageSourceForeignEvents before.m.lauf)]
  exact matched.append noCalls

/-- A matched host response extends the global trace by the call taken
    by the actual issuing GX thread. -/
theorem ImageForeignTrace.appendGate [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {history : List Ev} {event : Ev} {returned : Cfg imageTSO (Res T)}
    {before after : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (matched : ImageForeignTrace output history before)
    (call : ImageGateEvent output E O before after returned event) :
    ImageForeignTrace output (history ++ [event]) after := by
  obtain ⟨_, _, routine, _, _, _, _, _, _, log, _, gate, _, _, present, number, _⟩ := call
  unfold ImageForeignTrace at matched ⊢
  rw [log]
  exact matched.append (.gate rfl present number .nil)

/-- A G step on presented memory commits exactly its written carriers to GX. -/
private theorem image_presented_step {D : Deklaration} {P : Programm D} {O : Orakel D}
    {passes thread : Nat} {shared : D.Tab ⊕ D.Glob → Prop}
    {state executed : RufMaschineG D} {presented : Speicher D}
    (step : RufSchrittG P O passes (mitSpeicher state presented) thread executed)
    (carriers : ∀ c, ¬ shared c → TraegerGleich presented state.speicher c) :
    ∃ next, RufSchrittGX P O passes shared state thread next ∧
      next.faeden = executed.faeden ∧ next.lauf = executed.lauf ∧
      (executed.speicher = state.speicher → next.speicher = state.speicher) := by
  classical
  let writes := SchreibG (mitSpeicher state presented) executed thread
  let memory : Speicher D := ⟨
    fun t => if writes (.inl t) then executed.speicher.slots t else state.speicher.slots t,
    fun g => if writes (.inr g) then executed.speicher.globs g else state.speicher.globs g⟩
  refine ⟨mitSpeicher executed memory, ⟨presented, executed, step, carriers, ?_, ?_, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  · intro c written
    cases c with
    | inl t => exact if_pos written
    | inr g => exact if_pos written
  · intro c kept
    cases c with
    | inl t => exact if_neg kept
    | inr g => exact if_neg kept
  · intro same
    apply speicher_ext
    intro carrier
    cases carrier <;> simp only [mitSpeicher, memory, TraegerGleich, same, ite_self]

/-- A returning plain binding advances the source with the exact presented
    memory and commits just the writes of that GX step. -/
theorem image_bindAxiom_source [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe} {thread : Nat}
    {routine : (declOf output.compiled.unit).mitRuhe.Ax} {l Γ Λ τ}
    {arguments : Args (declOf output.compiled.unit).mitRuhe Γ Λ
      ((declOf output.compiled.unit).mitRuhe.aparams routine)}
    {root : RufFadenG (declOf output.compiled.unit).mitRuhe}
    {he : (declOf output.compiled.unit).mitRuhe.aerg routine = some τ} {hw hg hd hgd}
    {rest : Endblock _ (vertragVon _ root.kopf.f) l (τ :: Γ) Λ}
    {env : Env (declOf output.compiled.unit).mitRuhe Γ}
    (active : state.m.faeden thread = root)
    (head : root.kopf.rest =
      ⟨l, Γ, Λ, env, .ende (.bindAxiom routine arguments he hw hg hd hgd rest)⟩)
    (live : state.lebt thread = true) (ready : state.wartet thread = [])
    (held : HeldIn Λ (offen (state.m.faeden thread).spur))
    (oracle : GutO O.mitRuhe) (presented : Speicher (declOf output.compiled.unit).mitRuhe)
    (carriers : ∀ c, ¬ GeteiltV (D := declOf output.compiled.unit) E.P E.ws c →
      TraegerGleich presented state.m.speicher c)
    (reply : let before := (mitSpeicher state.m presented).weltVon thread
      let read := before.lese Λ arguments.orte
      (axiomAntwort O.mitRuhe routine read (evalArgs read arguments read env)).2.isSome = true) :
    let before := (mitSpeicher state.m presented).weltVon thread
    let read := before.lese Λ arguments.orte
    let answered := axiomAntwort O.mitRuhe routine read (evalArgs read arguments read env)
    ∃ next, ∃ (value : ErgVal (declOf output.compiled.unit).mitRuhe ((declOf output.compiled.unit).mitRuhe.aerg routine)),
      ImageReach output E O state next ∧ next = { state with m := next.m } ∧
      next.lebt = state.lebt ∧ next.wartet = state.wartet ∧
      (∀ j, j ≠ thread → next.m.faeden j = state.m.faeden j) ∧
      (answered.1.speicher = state.m.speicher → next.m.speicher = state.m.speicher) ∧ answered.2 = some value ∧
      next.m.faeden thread = ⟨root.stapel,
        ⟨root.kopf.f, root.kopf.rho, root.kopf.s0, ⟨l, τ :: Γ, Λ, .cons (ergWert he value) env, .ende rest⟩⟩,
        answered.1.spur, root.log⟩ ∧
      imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf ++ [(thread, routine)] := by
  subst root
  let source := mitSpeicher state.m presented
  let before := source.weltVon thread
  let read := before.lese Λ arguments.orte
  let args := evalArgs read arguments read env
  let question := read.fragt (.inl routine)
  have locks : question.haelt = before.haelt := (fragt_haelt read _).trans (lese_haelt before _ _)
  let D := (declOf output.compiled.unit).mitRuhe
  have tables (t : D.Tab) (write : D.aschreibt routine t = true)
      (lock : D.Lock) (guard : Sum.inl lock ∈ D.braucht t) : lock ∈ before.haelt := by
    exact held lock (hd t write _ guard)
  have globals (g : D.Glob) (write : D.agschreibt routine g = true)
      (lock : D.Lock) (guard : Sum.inl lock ∈ D.gbraucht g) : lock ∈ before.haelt := by
    exact held lock (hgd g write _ guard)
  obtain ⟨tabs, globs, visible, _, _, _, _, _, _, recorded⟩ :=
    (oracle routine question args).2.2 (locks.symm ▸ tables) (locks.symm ▸ globals)
  have reads : ∃ events, read.spur = events ++ before.spur := by
    unfold read World.lese World.merke
    exact ⟨_, rfl⟩
  obtain ⟨reads, readTrace⟩ := reads
  let added := axiomSpur tabs globs routine visible question.haelt ++ [.fremd (.inl routine)] ++ reads
  have seen : (O.mitRuhe.wirkt routine question args).1.spur = added ++ before.spur := by
    rw [recorded]
    have questionTrace : question.spur = [.fremd (.inl routine)] ++ read.spur := rfl
    rw [questionTrace, readTrace]
    simp only [added, List.append_assoc]
  obtain ⟨value, decoded⟩ := Option.isSome_iff_exists.mp reply
  have answered : axiomAntwort O.mitRuhe routine read args = ((O.mitRuhe.wirkt routine question args).1, some value) :=
    Prod.ext rfl decoded
  have step := RufSchrittG.g1 (RufSchrittG1.endeBindAxiom (P := E.P.mitRuhe)
    (passes := output.image.passes) source thread l Γ Λ τ routine arguments he hw hg hd hgd rest env
    head read rfl _ value answered added seen held)
  obtain ⟨machine, reached, heads, trace, keeps⟩ := image_presented_step step carriers
  refine ⟨{state with m := machine}, value, .schritt _ _ .start (.lauf state thread machine live ready reached),
    rfl, rfl, rfl, gxSchritt_fremd reached, keeps, decoded, ?_, ?_⟩
  · rw [heads]
    exact rufUpdateG_self _ _ _
  · rw [trace]
    change imageSourceForeignEvents (state.m.lauf ++ rufEigenG thread added) = _
    rw [imageSourceForeignEvents, List.filterMap_append]
    exact congrArg (imageSourceForeignEvents state.m.lauf ++ ·)
      (imageSourceForeignEvents_call oracle thread routine before Λ arguments.orte args tables globals seen)

private theorem isPtr_tyR (type : Ty) : isPtr (tyR type) = isPtr type := by
  cases type <;> rfl

/-- The same physical register arguments represent the source call
    and its renumbered version in GX. -/
theorem Senke.ArgsW.withIdle_iff {D : Deklaration} {L : Senke.Lay D} :
    {types : List Ty} → (args : Env D types) → ∀ (registers : Nat → W),
      ArgsW L.withIdle registers (envR args) ↔ ArgsW L registers args
  | [], .nil, _ => Iff.rfl
  | τ :: _, .cons value rest, registers => by
    simp only [envR, ArgsW, isPtr_tyR]
    refine and_congr ?_ (ArgsW.withIdle_iff rest _)
    split
    · exact Iff.rfl
    · exact Enc.withIdle_iff L (registers 0) τ value

theorem Senke.SichtOK.withIdle {D : Deklaration} {O : Orakel D} (visible : SichtOK O) :
    SichtOK O.mitRuhe :=
  ⟨fun global world => (sichtbar_mitRuhe_welt O global world).trans (visible.sicht global (worldZ world))⟩

private theorem image_host_answer [Kern] {before : Cfg imageTSO (Res T)} {after : imageTSO.St}
    {thread : Nat} {req : Req} {answer : Ans} (ordinary : (Op.sys req).special = false)
    (answered : imageTSO.ans before.ms thread (.sys req) answer after) :
    Kern.ans req (before.ms.1.view thread) answer (after.1.view thread) ∧ after.1.buf = before.ms.1.buf := by
  have notClone : req ≠ cloneReq := by
    rintro rfl
    exact (by decide : ¬ (Op.sys cloneReq).special = false) ordinary
  have external := answered.2
  change (if req = cloneReq then _ else
    Kern.ans req (before.ms.1.view thread) answer (after.1.view thread) ∧
      after.1.buf = before.ms.1.buf) at external
  rw [if_neg notClone] at external
  exact external

/-- A host response preserving the buffer and the issuer's view also
    preserves committed bytes that the issuer does not forward. -/
private theorem image_gate_committed {before after : TSt} {footprint : Nat → W → Prop}
    {thread : Nat} {byte : W} (buffers : PrivateBuffers footprint before)
    (sameBuffers : after.buf = before.buf) (outside : ¬ footprint thread byte)
    (sameView : GleichAt (before.view thread) (after.view thread) byte) :
    GleichAt before.m after.m byte := by
  have untouched (store : W × W) (queued : store ∈ before.buf thread) : ¬ fenster store.1 byte :=
    fun touched => outside (buffers thread store queued byte touched).1
  have current : GleichAt (after.view thread) after.m byte := by
    apply view_agrees_at
    intro store queued
    rw [sameBuffers] at queued
    exact untouched store queued
  exact (view_agrees_at untouched).symm.trans (sameView.trans current)

/-- A real response to a returning scalar gate supplies the observed
    word and the model answer on the exact issuing thread and call. -/
theorem image_plain_gate_answer [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    (answers : ImageGateAnswers output.image.Y O)
    {before : Cfg imageTSO (Res T)} {memory : imageTSO.St} {thread : Nat}
    {req : Req} {resume : Ans → Res T} {answer : Ans}
    (waiting : before.ths[thread]? = some (some (.ask (.sys req) resume)))
    (ordinary : (Op.sys req).special = false)
    (answered : imageTSO.ans before.ms thread (.sys req) answer memory)
    (routine : (declOf output.compiled.unit).Ax) (gate : TorB)
    (selected : output.image.Y.tor routine = some gate)
    (transport : torGut gate ((declOf output.compiled.unit).aparams routine).length = true)
    (scalar : ptrParam ((declOf output.compiled.unit).aparams routine) = none)
    (world : World (declOf output.compiled.unit))
    (args : Env (declOf output.compiled.unit) ((declOf output.compiled.unit).aparams routine))
    (number : req.nr = BitVec.ofNat 64 gate.nr) (registers : ArgsW output.image.Y (reqArg req) args)
    (unused : ∀ i, ((declOf output.compiled.unit).aparams routine).length ≤ i → i < 6 → reqArg req i = 0)
    (represented : WeltAt (before.ms.1.view thread) output.image.Y world)
    {first site last : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (atCall : ImageReach output E O first site) (afterCall : ImageReach output E O site last)
    (alive : site.lebt thread = true) (sourceMemory : Speicher (declOf output.compiled.unit).mitRuhe)
    (key : (mitSpeicher site.m sourceMemory).foreignCallKey thread = some ⟨routine, worldR world, envR args⟩)
    (carriers : ∀ carrier, ¬ GeteiltV (D := declOf output.compiled.unit) E.P E.ws carrier →
      TraegerGleich sourceMemory site.m.speicher carrier)
    (observed : imageSourceForeignEvents last.m.lauf = imageSourceForeignEvents first.m.lauf ++ [(thread, routine)]) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    ProcessStep imageTSO actI before [(thread, req, answer)] after ∧
      ImageGateEvent output E O first last after (thread, req, answer) ∧
      KernW output.image.Y (before.ms.1.view thread) (after.ms.1.view thread) ∧
      WeltAt (after.ms.1.view thread) output.image.Y (O.wirkt routine world args).1 ∧
      (∃ word extra, answer = some (word, extra) ∧
        (O.wirkt routine world args).2 = rohW gate ((declOf output.compiled.unit).agruende routine) word) ∧
      ∀ footprint, PrivateBuffers footprint before.ms.1 →
        GleichAuf (fun byte => ¬ footprint thread byte ∧ ¬ InWelt output.image.Y byte) before.ms.1.m after.ms.1.m := by
  intro after
  obtain ⟨answeredByHost, sameBuffers⟩ := image_host_answer ordinary answered
  obtain ⟨word, extra, response, frame, nextWorld, outcome⟩ :=
    answers.plain routine gate selected transport scalar world args req (before.ms.1.view thread)
      number registers unused represented answer (memory.1.view thread) answeredByHost
  have noArea : gate.resultArea = none := by
    have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp transport).2).2
    exact Option.isNone_iff_eq_none.mp checked
  refine ⟨.ask waiting rfl ordinary answered rfl, ?_, frame, nextWorld, ⟨word, extra, response, outcome⟩, ?_⟩
  · refine ⟨site, sourceMemory, routine, worldR world, envR args, atCall, afterCall, alive, key, observed,
      carriers, gate, word, extra, selected, number, (ArgsW.withIdle_iff args _).mpr registers, response, .inl ⟨noArea, ?_⟩⟩
    rw [wirkt_mitRuhe O]
    exact outcome
  · intro footprint buffers byte outside
    apply image_gate_committed buffers sameBuffers outside.1
    exact ⟨(frame.2.2 byte outside.2).symm,
      congrFun frame.1.symm byte, congrFun frame.2.1.symm byte⟩

private theorem foreignDecode_withIdle {D : Deklaration} (O : Orakel D) (routine : D.Ax) (raw : Int) :
    foreignDecode O.mitRuhe routine raw =
      (foreignDecode O routine raw).map (Sum.map (ergR (D.aerg routine)) id) := by
  unfold foreignDecode
  by_cases zero : D.agruende routine = 0
  · rw [if_pos (show D.mitRuhe.agruende routine = 0 from zero), if_pos zero]
    rw [einpassenErg_ru O.zeiger O.mitRuhe.zeiger (zeiger_mitRuhe O)]
    cases einpassenErg O.zeiger (D.aerg routine) raw <;> rfl
  · rw [if_neg (show D.mitRuhe.agruende routine ≠ 0 from zero), if_neg zero]
    exact sonstPasst_ru O.zeiger O.mitRuhe.zeiger (zeiger_mitRuhe O) (D.aerg routine) (D.agruende routine) raw

private theorem ergWert_withIdle {D : Deklaration} {τ : Ty} {e : Option Ty}
    (typed : e = some τ) (value : ErgVal D e) :
    ergWert (congrArg (Option.map tyR) typed) (ergR e value) = valR τ (ergWert typed value) := by
  cases typed
  rfl

/-- The idle extension retains the exact result bytes or failure tag of
    a caller-owned result area, including aggregate and function values. -/
theorem Senke.AreaReply.withIdle {D : Deklaration} {L : Senke.Lay D} {O : Orakel D}
    {routine : D.Ax} {gate : TorB} {τ : Ty} {typed : D.aerg routine = some τ}
    {world : World D} {args : Env D (D.aparams routine)} {memory : Mem} {fp tag : W} {base : Nat}
    (reply : AreaReply L O routine gate τ typed world args memory fp base tag) :
    AreaReply L.withIdle O.mitRuhe routine gate (tyR τ) (congrArg (Option.map tyR) typed)
      (worldR world) (envR args) memory fp base tag := by
  unfold AreaReply at reply ⊢
  rw [wirkt_mitRuhe O, foreignDecode_withIdle]
  rcases reply with ⟨value, decoded, classified, bytes⟩ | ⟨reason, errno, decoded, classified⟩ |
    ⟨invalid, nonzero, unknown, fallible⟩
  · refine .inl ⟨ergR (D.aerg routine) value, ?_, classified, ?_⟩
    · rw [decoded]
      rfl
    · rw [ergWert_withIdle]
      exact bytes.withIdle
  · refine .inr (.inl ⟨reason, errno, ?_, classified⟩)
    rw [decoded]
    rfl
  · refine .inr (.inr ⟨?_, nonzero, unknown, fallible⟩)
    rw [invalid]
    rfl

/-- A running gate with a hidden result register delivers the exact
    source value or error tag in the actual caller-owned memory. -/
theorem image_area_gate_answer [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    (answers : ImageGateAnswers output.image.Y O)
    {before : Cfg imageTSO (Res T)} {memory : imageTSO.St} {thread : Nat}
    {req : Req} {resume : Ans → Res T} {answer : Ans}
    (waiting : before.ths[thread]? = some (some (.ask (.sys req) resume)))
    (ordinary : (Op.sys req).special = false)
    (answered : imageTSO.ans before.ms thread (.sys req) answer memory)
    (routine : (declOf output.compiled.unit).Ax) (gate : TorB)
    (τ : Ty) (typed : (declOf output.compiled.unit).aerg routine = some τ) (slotIndex : Nat)
    (selected : output.image.Y.tor routine = some gate)
    (transport : areaGut gate ((declOf output.compiled.unit).aparams routine).length slotIndex = true)
    (world : World (declOf output.compiled.unit))
    (args : Env (declOf output.compiled.unit) ((declOf output.compiled.unit).aparams routine))
    (fp : W) (base capacity : Nat)
    (frame : FrameOK (before.ms.1.view thread) fp capacity) (fits : base + valueWords τ ≤ capacity)
    (layout : LayIn output.image.Y) (belowWorld : fp.toNat + 8 * capacity ≤ output.image.Y.lo)
    (number : req.nr = BitVec.ofNat 64 gate.nr) (registers : ArgsW output.image.Y (reqArg req) args)
    (destination : reqArg req slotIndex = slot fp (BitVec.ofNat 64 base))
    (unused : ∀ i, ((declOf output.compiled.unit).aparams routine).length ≤ i → i < 6 →
      i ≠ slotIndex → reqArg req i = 0)
    (represented : WeltAt (before.ms.1.view thread) output.image.Y world)
    {first site last : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (atCall : ImageReach output E O first site) (afterCall : ImageReach output E O site last)
    (alive : site.lebt thread = true) (sourceMemory : Speicher (declOf output.compiled.unit).mitRuhe)
    (key : (mitSpeicher site.m sourceMemory).foreignCallKey thread = some ⟨routine, worldR world, envR args⟩)
    (carriers : ∀ carrier, ¬ GeteiltV (D := declOf output.compiled.unit) E.P E.ws carrier →
      TraegerGleich sourceMemory site.m.speicher carrier)
    (observed : imageSourceForeignEvents last.m.lauf = imageSourceForeignEvents first.m.lauf ++ [(thread, routine)]) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    ProcessStep imageTSO actI before [(thread, req, answer)] after ∧
      ImageGateEvent output E O first last after (thread, req, answer) ∧
      AreaFrame output.image.Y fp base (base + valueWords τ) (before.ms.1.view thread) (after.ms.1.view thread) ∧
      WeltAt (after.ms.1.view thread) output.image.Y (O.wirkt routine world args).1 ∧
      ∀ footprint, PrivateBuffers footprint before.ms.1 →
        GleichAuf (fun byte => ¬ footprint thread byte ∧
          ¬ inSlots fp base (base + valueWords τ) byte ∧ ¬ InWelt output.image.Y byte) before.ms.1.m after.ms.1.m := by
  intro after
  obtain ⟨answeredByHost, sameBuffers⟩ := image_host_answer ordinary answered
  obtain ⟨tag, extra, response, retained, nextWorld, reply⟩ :=
    answers.area routine gate τ typed slotIndex selected transport world args req (before.ms.1.view thread)
      fp base capacity frame fits layout belowWorld number registers destination unused represented
      answer (memory.1.view thread) answeredByHost
  have hasArea : gate.resultArea = some slotIndex :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp transport).2
  refine ⟨.ask waiting rfl ordinary answered rfl,
    ⟨site, sourceMemory, routine, worldR world, envR args, atCall, afterCall, alive, key, observed, carriers,
      gate, tag, extra, selected, number, (ArgsW.withIdle_iff args _).mpr registers, response,
      .inr ⟨slotIndex, tyR τ, congrArg (Option.map tyR) typed, fp, base, hasArea, destination, reply.withIdle⟩⟩,
    retained, nextWorld, ?_⟩
  intro footprint buffers byte outside
  apply image_gate_committed buffers sameBuffers outside.1
  exact ⟨(retained.b byte outside.2.1 outside.2.2).symm,
    congrFun retained.rd.symm byte, congrFun retained.wr.symm byte⟩

/-- A pointer-buffer gate reports its actual scalar result and leaves the
    table update encoded in just the caller's reserved scratch bytes.
    The subsequent unpacking uses the proven per-cell encodings. -/
theorem image_buffer_gate_answer [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    (answers : ImageGateAnswers output.image.Y O)
    {before : Cfg imageTSO (Res T)} {memory : imageTSO.St} {thread : Nat}
    {req : Req} {resume : Ans → Res T} {answer : Ans}
    (waiting : before.ths[thread]? = some (some (.ask (.sys req) resume)))
    (ordinary : (Op.sys req).special = false)
    (answered : imageTSO.ans before.ms thread (.sys req) answer memory)
    (routine : (declOf output.compiled.unit).Ax) (gate : TorB)
    (selected : output.image.Y.tor routine = some gate)
    (transport : torGut gate ((declOf output.compiled.unit).aparams routine).length = true)
    (pointer tableNumber : Nat) (writable : Bool) (table : (declOf output.compiled.unit).Tab)
    (field : (declOf output.compiled.unit).Feld table)
    (parameter : ptrParam ((declOf output.compiled.unit).aparams routine) = some (pointer, tableNumber, writable))
    (identified : (declOf output.compiled.unit).tabNr tableNumber = some table)
    (bytes : output.image.Y.byte table = some field) (byteType : (declOf output.compiled.unit).typ table field = .int 0 255)
    (world : World (declOf output.compiled.unit))
    (args : Env (declOf output.compiled.unit) ((declOf output.compiled.unit).aparams routine))
    (number : req.nr = BitVec.ofNat 64 gate.nr) (registers : ArgsW output.image.Y (reqArg req) args)
    (unused : ∀ i, ((declOf output.compiled.unit).aparams routine).length ≤ i → i < 6 → reqArg req i = 0)
    (represented : WeltAt (before.ms.1.view thread) output.image.Y world)
    (packed : ∀ i, i < pufW ((declOf output.compiled.unit).count table).toNat →
      (before.ms.1.view thread).rd64 (reqArg req pointer + BitVec.ofNat 64 (8 * i)) =
        some (packV (fun k => wAt (before.ms.1.view thread) (output.image.Y.elem table field k))
          ((declOf output.compiled.unit).count table).toNat i 8))
    {first site last : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (atCall : ImageReach output E O first site) (afterCall : ImageReach output E O site last)
    (alive : site.lebt thread = true) (sourceMemory : Speicher (declOf output.compiled.unit).mitRuhe)
    (key : (mitSpeicher site.m sourceMemory).foreignCallKey thread = some ⟨routine, worldR world, envR args⟩)
    (carriers : ∀ carrier, ¬ GeteiltV (D := declOf output.compiled.unit) E.P E.ws carrier →
      TraegerGleich sourceMemory site.m.speicher carrier)
    (observed : imageSourceForeignEvents last.m.lauf = imageSourceForeignEvents first.m.lauf ++ [(thread, routine)]) :
    let prior := before.ms.1.view thread
    let current := memory.1.view thread
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    ProcessStep imageTSO actI before [(thread, req, answer)] after ∧
      ImageGateEvent output E O first last after (thread, req, answer) ∧
      current.rd = prior.rd ∧ current.wr = prior.wr ∧
      (∀ y, ¬ ((reqArg req pointer).toNat ≤ y.toNat ∧
        y.toNat < (reqArg req pointer).toNat + 8 * pufW ((declOf output.compiled.unit).count table).toNat) →
        current.b y = prior.b y) ∧
      WeltOhne prior output.image.Y (O.wirkt routine world args).1 table field ∧
      (∀ k, k < ((declOf output.compiled.unit).count table).toNat →
        Enc output.image.Y ((declOf output.compiled.unit).typ table field) ((O.wirkt routine world args).1.slots table k field)
          (if writable then byteOf current (reqArg req pointer) k else wAt prior (output.image.Y.elem table field k))) ∧
      ∀ footprint, PrivateBuffers footprint before.ms.1 →
        GleichAuf (fun byte => ¬ footprint thread byte ∧ ¬ ((reqArg req pointer).toNat ≤ byte.toNat ∧
          byte.toNat < (reqArg req pointer).toNat + 8 * pufW ((declOf output.compiled.unit).count table).toNat))
          before.ms.1.m after.ms.1.m := by
  intro prior current after
  obtain ⟨answeredByHost, sameBuffers⟩ := image_host_answer ordinary answered
  obtain ⟨word, extra, response, readable, writableMap, outside, remaining, cells, outcome⟩ :=
    answers.buffer routine gate selected transport pointer tableNumber writable table field
      parameter identified bytes byteType world args req prior number registers unused represented packed
      answer current answeredByHost
  have noArea : gate.resultArea = none :=
    Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp transport).2).2
  refine ⟨.ask waiting rfl ordinary answered rfl, ?_, readable, writableMap, outside, remaining, cells, ?_⟩
  · refine ⟨site, sourceMemory, routine, worldR world, envR args, atCall, afterCall, alive, key, observed,
      carriers, gate, word, extra, selected, number, (ArgsW.withIdle_iff args _).mpr registers, response, .inl ⟨noArea, ?_⟩⟩
    rw [wirkt_mitRuhe O]
    exact outcome
  · intro footprint buffers byte untouched
    apply image_gate_committed buffers sameBuffers untouched.1
    exact ⟨(outside byte untouched.2).symm,
      congrFun readable.symm byte, congrFun writableMap.symm byte⟩

end Gabbro.Stage0
