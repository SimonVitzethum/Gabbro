module

public import Stage0.Senke.Bild.Ruf.RootAdmission
import Stage0.Senke.Bild.Ruf.GateTrace
import Stage0.Senke.Bild.Ruf.StartSite
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Gabbro.Stage0.Senke Gabbro.Stage0.Senke.BildMehr Runner Runner.IR Runner.Beweis Runner.Mach

/-- The actual refusal keeps the source and its slot partition at the
    same boundary. The parent continues in the emitted result store
    with the negative return word recorded in the host trace. -/
theorem image_refused_worker [Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
    {O : Orakel (declOf output.compiled.unit)} {history : List Ev} {before after : Cfg imageTSO (Res T)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {footprint : Nat → W → Prop} {body : List (Option (Res T))}
    {parent child : T} {id extra : W}
    {phaseAt : List Ev → Mem → Nat → Res T → Prop}
    (partition : ImageRuntimePartition footprint output E O history before state body (phaseAt history))
    (slots : ImageSlotsMatch output E O history before state)
    (trace : ImageForeignTrace output O history state)
    (pending : body[0]? = some none) (site : ImageRootInstruction output 0 parent)
    (waiting : before.ths[0]? = some (some (.ask (.sys cloneReq) fun answer =>
      opt answer fun pair => if pair.1 = 0 then .next child else ret1 parent pair.1)))
    (parentPhase : ImageRootPhase output E history (before.ms.1.view 0) 0
      (.ask (.sys cloneReq) fun answer =>
        opt answer fun pair => if pair.1 = 0 then .next child else ret1 parent pair.1) state)
    (rootPhase : ImageRootPhase output E (history ++ [(0, cloneReq, some (id, extra))])
        (before.ms.1.view 0) 0 (ret1 parent id) state →
      phaseAt (history ++ [(0, cloneReq, some (id, extra))]) (before.ms.1.view 0) 0 (ret1 parent id))
    (otherPhase : ∀ {m thread r}, thread ≠ 0 → phaseAt history m thread r →
      phaseAt (history ++ [(0, cloneReq, some (id, extra))]) m thread r)
    (refused : id.toInt < 0)
    (observed : ProcessStep imageTSO actI before [(0, cloneReq, some (id, extra))] after) :
    let event : Ev := (0, cloneReq, some (id, extra))
    ImageSlotsMatch output E O (history ++ [event]) after state ∧
      ImageForeignTrace output O (history ++ [event]) state ∧ ImageObservation output E O state state after event ∧
      ImageRuntimePartition footprint output E O (history ++ [event]) after state body
        (phaseAt (history ++ [event])) := by
  intro event
  have exactAfter : after = ⟨before.ms, before.ths.set 0 (some (ret1 parent id))⟩ := by
    simpa only [ite_eq_right (not_lt_of_ge refused.le), List.append_nil] using (image_clone_response waiting observed).2
  have root := rootPhase (parentPhase.resume_clone (id := id) (extra := extra) site (after := state) rfl)
  have internal : imageCanBeInternal event = true := by
    simp only [event, imageCanBeInternal, true_or, decide_true]
  have trace' := trace.appendInternal (events := [event])
    (fun name found => (List.mem_singleton.mp found).symm ▸ internal) rfl
  rw [exactAfter]
  have parentPresent := (List.getElem?_eq_some_iff.mp waiting).1
  obtain ⟨buffers, length, bodies, roots⟩ := partition
  refine ⟨⟨?_, ?_⟩, trace', .inr (.inl ⟨internal, rfl⟩), buffers, by simpa only [List.length_set] using length,
    bodies, ?_⟩
  · intro thread
    simpa only [List.length_set] using slots.1 thread
  · intro thread retired
    have other : thread ≠ 0 := by
      rintro rfl
      rw [List.getElem?_set_self parentPresent] at retired
      cases retired
    rw [List.getElem?_set_ne (Ne.symm other)] at retired
    rcases slots.2 thread retired with finished | ⟨atExit, req, prior, reached, since, head, binding, kind, last⟩
    · exact .inl finished
    · refine .inr ⟨atExit, req, prior, reached, since, head, binding, kind, ?_⟩
      simp only [event, List.filter_append, List.filter_cons, beq_eq_false_iff_ne.mpr (Ne.symm other),
        Bool.false_eq_true, ite_false, List.filter_nil, List.append_nil, last]
  · intro thread
    by_cases own : thread = 0
    · subst thread
      exact .inr ⟨_, pending, List.getElem?_set_self parentPresent, root⟩
    · have same : (before.ths.set 0 (some (ret1 parent id)))[thread]? = before.ths[thread]? :=
        List.getElem?_set_ne (Ne.symm own)
      rcases roots thread with identical | ⟨used, idle, running, active⟩
      · exact .inl (identical.trans same.symm)
      · exact .inr ⟨used, idle, same.trans running, otherPhase own active⟩

/-- Every actual memory prefix of the emitted clone-refusal guard
    that reaches the host issues the specified process exit. -/
theorem image_refused_worker_terminal [kernel : Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {O : Orakel (declOf output.compiled.unit)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe} {history : List Ev}
    {before : Cfg imageTSO (Res T)} {request : Req} {resume : Ans → Res T} {id extra : W}
    {index : Nat} {view savedView : Mem} {savedPointer : T}
    (declared : index < output.starts.length)
    (loaded : BytesAt view codeBase (output.image.code.flatMap encII))
    (frame : FrameOK view (BitVec.ofNat 64 output.image.fp0) output.image.Ks)
    (refused : id.toInt < 0)
    (last : (history.filter (fun event => event.1 == 0)).getLast? = some (0, cloneReq, some (id, extra)))
    (running : before.ths[0]? = some (some (.ask (.sys request) resume)))
    (ran : SoloLauf savedPointer savedView (.ask (.sys request) resume) (before.ms.1.view 0)) :
    let pc := BitVec.ofNat 64 (codeBase + 16 * (10 * index))
    let fp := BitVec.ofNat 64 output.image.fp0
    let parent : T := ⟨pc + BitVec.ofNat 64 (16 * 2), fp⟩
    RunP (ret1 parent id) view (.next savedPointer) savedView →
    let observed : List Ev := [(0, request, none)]
    Tr imageTSO actI before observed (.exit request.a1) 1 ∧
      ImageStopMatches output O state history observed (.exit request.a1) := by
  intro pc fp parent stored observed
  have stop := ((output.clone_reply_boundary (id := id) declared loaded frame).2 stored).2.2 refused.le
  obtain ⟨number, status⟩ := SoloLauf.stop_matches (kernel := kernel) stop ran
  have exits : request.nr.toNat = NR_EXIT_GROUP := by
    rw [number]
    rfl
  obtain ⟨prior, previous⟩ := List.getLast?_eq_some_iff.mp last
  exact ⟨.exitGroup running rfl exits, 0, request, rfl, exits, rfl,
    .inr (.inr (.inr (.inl ⟨rfl, status, prior, id, extra, previous, refused⟩)))⟩

theorem ImageRuntimePartition.advance_pending [Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
    {O : Orakel (declOf output.compiled.unit)} {history : List Ev} {before after : Cfg imageTSO (Res T)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {footprint : Nat → W → Prop} {body : List (Option (Res T))} {i : Nat} {r : Res T}
    {pendingPhase : Mem → Nat → Res T → Prop}
    (partition : ImageRuntimePartition footprint output E O history before state body pendingPhase)
    (pending : body[i]? = some none) (threads : after.ths = before.ths.set i (some r))
    (phase : pendingPhase (after.ms.1.view i) i r)
    (views : ∀ j, j ≠ i → after.ms.1.view j = before.ms.1.view j)
    (buffers : PrivateBuffers footprint after.ms.1)
    (preserveWorld : WeltAt (projectSCState footprint before.ms).1 output.image.Y.withIdle (state.m.speicher.welt []) →
      WeltAt (projectSCState footprint after.ms).1 output.image.Y.withIdle (state.m.speicher.welt []))
    (preserveBodies : ∀ {snapshots positions committed},
      MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
        ⟨(projectSCState footprint before.ms).1, body⟩ state snapshots positions committed →
      (∀ j s, snapshots j = some s → SoloFootprint footprint j s) →
      ∃ updated, MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
        ⟨(projectSCState footprint after.ms).1, body⟩ state snapshots positions updated) :
    ImageRuntimePartition footprint output E O history after state body pendingPhase := by
  obtain ⟨_, length, admitted, roots⟩ := partition
  refine ⟨buffers, by rw [threads, List.length_set, length], ?_, ?_⟩
  · rcases admitted with ⟨empty, world⟩ | ⟨snapshots, positions, committed, related, indices⟩
    · exact .inl ⟨empty, preserveWorld world⟩
    · obtain ⟨updated, retained⟩ := preserveBodies related (fun j s known => (indices j s known).2)
      exact .inr ⟨snapshots, positions, updated, retained, indices⟩
  · intro j
    by_cases issuer : j = i
    · subst j
      have inside := length ▸ (List.getElem?_eq_some_iff.mp pending).1
      exact .inr ⟨r, pending, threads.symm ▸ List.getElem?_set_self inside, phase⟩
    · have unchanged : after.ths[j]? = before.ths[j]? := threads.symm ▸ List.getElem?_set_ne (Ne.symm issuer)
      rcases roots j with same | ⟨control, idle, live, phase⟩
      · exact .inl (same.trans unchanged.symm)
      · exact .inr ⟨control, idle, unchanged.trans live, by rw [views j issuer]; exact phase⟩

/-- Starting an installed instruction changes only the pending root's
    control. Its first request is the one selected by the Lean decoder. -/
theorem image_pending_root_begin [Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
    {O : Orakel (declOf output.compiled.unit)} {history : List Ev} {before : Cfg imageTSO (Res T)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {footprint : Nat → W → Prop} {body : List (Option (Res T))} {i : Nat} {pointer : T}
    {pendingPhase : Mem → Nat → Res T → Prop}
    (partition : ImageRuntimePartition footprint output E O history before state body pendingPhase)
    (pending : body[i]? = some none) (running : before.ths[i]? = some (some (.next pointer)))
    (phase : ImageRootPhase output E history (before.ms.1.view i) i (.next pointer) state)
    (keepsRoot : ∀ {m r}, ImageRootPhase output E history m i r state → pendingPhase m i r)
    (site : ImageRootInstruction output i pointer) :
    let after : Cfg imageTSO (Res T) := ⟨before.ms, before.ths.set i (some (IR.step pointer))⟩
    ProcessStep imageTSO actI before [] after ∧
      ImageRuntimePartition footprint output E O history after state body pendingPhase := by
  intro after
  have continued : ImageRootPhase output E history (after.ms.1.view i) i (IR.step pointer) state := by
    obtain ⟨_, loader, _⟩ | ⟨start, declared, head, code, frame, fits, args, _⟩ := phase
    · cases loader
    exact .inr ⟨start, declared, head, code, frame, fits, args, pointer, site,
      .inr (.inl (fun _ _ => RunP.refl _ _))⟩
  exact ⟨.priv running rfl, ImageRuntimePartition.advance_pending partition pending rfl (keepsRoot continued)
    (fun _ _ => rfl) partition.1 (fun world => world) (fun related _ => ⟨_, related⟩)⟩

/-- A pending root can enqueue a store anywhere inside its private stack.
    This preserves the source world's bytes and every admitted body. -/
theorem ImageRuntimePartition.pending_store [Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
    {O : Orakel (declOf output.compiled.unit)} {history : List Ev} {before : Cfg imageTSO (Res T)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe} {memory : imageTSO.St}
    {footprint : Nat → W → Prop} {body : List (Option (Res T))} {pendingPhase : Mem → Nat → Res T → Prop}
    {i : Nat} {address word : W} {resume : Ans → Res T}
    (partition : ImageRuntimePartition footprint output E O history before state body pendingPhase)
    (placed : ∀ thread byte, footprint thread byte → imageStackFootprint output thread byte ∨
      output.image.Y.lo ≤ byte.toNat ∧ byte.toNat < output.image.Y.hi)
    (ownsStack : ∀ byte, imageStackFootprint output i byte → footprint i byte)
    (pending : body[i]? = some none)
    (within : ∀ byte, fenster address byte → imageStackFootprint output i byte)
    (running : before.ths[i]? = some (some (.ask (.wr address word) resume)))
    (answered : imageTSO.ans before.ms i (.wr address word) (some (0, 0)) memory)
    (phase : pendingPhase (memory.1.view i) i (resume (some (0, 0)))) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set i (some (resume (some (0, 0))))⟩
    ProcessStep imageTSO actI before [] after ∧
      ImageRuntimePartition footprint output E O history after state body pendingPhase := by
  intro after
  obtain ⟨_, _, views⟩ := (tso_store_updates_view answered.1).resolve_left (fun denied => by cases denied.1)
  have owns (byte : W) (written : fenster address byte) :
      footprint i byte ∧ ∀ j, footprint j byte → j = i := by
    have available := within byte written
    exact ⟨ownsStack byte available, fun _ own => imageStackFootprint_owner placed available own⟩
  have buffered := PrivateBuffers.answer partition.1 (request := .wr address word) rfl answered.1 (by
    intro _ _ store byte changed
    cases store
    exact owns byte changed)
  have written := projectSCState_store answered.1 footprint owns
  have bytes : (projectSCState footprint memory).1 =
      Mem.write (projectSCState footprint before.ms).1 address 8 word.toNat := by
    rcases written with ⟨_, refused, _⟩ | ⟨m, placed, _, exactMemory⟩
    · cases refused
    · rw [wr64_eq] at placed
      split at placed
      · exact exactMemory.trans (Option.some.inj placed).symm
      · cases placed
  have preserve {m : Mem} (world : WeltAt m output.image.Y.withIdle (state.m.speicher.welt [])) :
      WeltAt (Mem.write m address 8 word.toNat) output.image.Y.withIdle (state.m.speicher.welt []) := by
    have writes := write_nurIn m address word.toNat
    have layout := output.layout_checked.1.withIdle
    have stable (byte : W) (worldByte : output.image.Y.withIdle.lo ≤ byte.toNat) :
        (Mem.write m address 8 word.toNat).b byte = m.b byte ∧
          (Mem.write m address 8 word.toNat).rd byte = m.rd byte := by
      have outside : ¬ fenster address byte :=
        fun hit => (Nat.not_le_of_lt (imageStackFootprint_before_world (within byte hit))) worldByte
      exact ⟨(writes.gleichAt outside).1, (writes.gleichAt outside).2.1⟩
    refine ⟨?_, ?_, WeltWr.keep world.2.2 writes.wr⟩
    · intro table field index valid
      obtain ⟨first, last⟩ := layout.1 table field index valid
      exact ValueAt.congr_read_bytes (last.trans_lt (layout.2.2.trans (by decide)))
        (fun byte lower _ => stable byte (first.trans lower)) (world.1 table field index valid)
    · intro global
      obtain ⟨first, last⟩ := layout.2.1 global
      exact ValueAt.congr_read_bytes (last.trans_lt (layout.2.2.trans (by decide)))
        (fun byte lower _ => stable byte (first.trans lower)) (world.2.1 global)
  refine ⟨.ask running rfl rfl answered rfl, ImageRuntimePartition.advance_pending partition pending rfl phase views buffered ?_ ?_⟩
  · rw [show after.ms = memory from rfl, bytes]
    exact preserve
  · intro snapshots positions committed related indices
    have disjoint (j : Nat) (s : Solo) (known : snapshots j = some s) (byte : W)
        (written : fenster address byte) (readable : s.F byte) : False := by
      have same := (indices j s known).read byte readable i (owns byte written).1
      subst j
      have live := related.zustand i s known
      change body[i]? = some (some s.r) at live
      rw [pending] at live
      cases live
    refine ⟨Mem.write committed address 8 word.toNat, ?_⟩
    rw [show after.ms = memory from rfl, bytes]
    exact related.commit_disjoint_store disjoint (preserve related.welt)

/-- A root's startup prefix can publish its stack writes at once. The
    source world and all existing body snapshots are preserved. -/
theorem ImageRuntimePartition.advance_pending_stack [Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
    {O : Orakel (declOf output.compiled.unit)} {history : List Ev} {before after : Cfg imageTSO (Res T)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {footprint : Nat → W → Prop} {body : List (Option (Res T))} {i : Nat} {r : Res T}
    {pendingPhase : Mem → Nat → Res T → Prop}
    (partition : ImageRuntimePartition footprint output E O history before state body pendingPhase)
    (ownsStack : ∀ byte, imageStackFootprint output i byte → footprint i byte)
    (pending : body[i]? = some none) (threads : after.ths = before.ths.set i (some r))
    (phase : pendingPhase (after.ms.1.view i) i r) (shared : after.ms.1.m = before.ms.1.m)
    (views : ∀ j, j ≠ i → after.ms.1.view j = before.ms.1.view j)
    (buffers : PrivateBuffers footprint after.ms.1)
    (privateWrites : GleichAuf (fun byte => ¬ imageStackFootprint output i byte)
      (after.ms.1.view i) (before.ms.1.view i)) :
    ImageRuntimePartition footprint output E O history after state body pendingPhase := by
  classical
  let stack := imageStackFootprint output i
  let projected := (projectSCState footprint after.ms).1
  have unchanged := imageProjection_agree (footprint := footprint) shared views privateWrites
  have world {first next : Mem}
      (same : GleichAuf (fun byte => ¬ stack byte) next first)
      (stored : WeltAt first output.image.Y.withIdle (state.m.speicher.welt [])) :
      WeltAt next output.image.Y.withIdle (state.m.speicher.welt []) := by
    have layout := output.layout_checked.1.withIdle
    have stable (byte : W) (above : output.image.Y.lo ≤ byte.toNat) :=
      same byte (fun member => (Nat.not_le_of_lt (imageStackFootprint_before_world member)) above)
    refine ⟨?_, ?_, ?_⟩
    · intro table field index present
      obtain ⟨beginAt, endAt⟩ := layout.1 table field index present
      exact ValueAt.congr_read_bytes (endAt.trans_lt (layout.2.2.trans (by decide)))
        (fun byte first _ => let eq := stable byte (beginAt.trans first); ⟨eq.1, eq.2.1⟩)
        (stored.1 table field index present)
    · intro global
      obtain ⟨beginAt, endAt⟩ := layout.2.1 global
      exact ValueAt.congr_read_bytes (endAt.trans_lt (layout.2.2.trans (by decide)))
        (fun byte first _ => let eq := stable byte (beginAt.trans first); ⟨eq.1, eq.2.1⟩) (stored.2.1 global)
    · intro address lower upper
      have fits := upper.trans (layout.2.2.trans (by decide : (2 : Nat) ^ 31 < 2 ^ 64))
      have above : output.image.Y.lo ≤ (BitVec.ofNat 64 address).toNat := by
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
      exact (stable _ above).2.2.trans (stored.2.2 address lower upper)
  refine partition.advance_pending pending threads phase views buffers (world unchanged) ?_
  intro snapshots positions committed related indices
  let published : Mem :=
    ⟨fun byte => if stack byte then projected.b byte else committed.b byte,
      fun byte => if stack byte then projected.rd byte else committed.rd byte,
      fun byte => if stack byte then projected.wr byte else committed.wr byte⟩
  have preserved : GleichAuf (fun byte => ¬ stack byte) published committed := by
    intro byte excluded
    simp only [GleichAt, published, if_neg excluded, and_self]
  have updated : GleichAuf stack projected published := by
    intro byte included
    simp only [GleichAt, published, if_pos included, and_self]
  have disjoint j s (present : snapshots j = some s) byte (inside : stack byte) (readable : s.F byte) : False := by
    have same := (indices j s present).read byte readable i (ownsStack byte inside)
    subst j
    have active := related.zustand i s present
    change body[i]? = some (some s.r) at active
    rw [pending] at active
    cases active
  exact ⟨published, related.commit_disjoint_update disjoint unchanged preserved updated (world preserved related.welt)⟩

/-- The emitted startup stores instantiate the private pending-root transition. -/
theorem image_pending_root_store [Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
    {O : Orakel (declOf output.compiled.unit)} {history : List Ev} {before : Cfg imageTSO (Res T)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe} {memory : imageTSO.St}
    {footprint : Nat → W → Prop} {body : List (Option (Res T))}
    {i index : Nat} {next : T} {word : W} {answer : Ans}
    {pendingPhase : Mem → Nat → Res T → Prop}
    (partition : ImageRuntimePartition footprint output E O history before state body pendingPhase)
    (placed : ∀ thread byte, footprint thread byte → imageStackFootprint output thread byte ∨
      output.image.Y.lo ≤ byte.toNat ∧ byte.toNat < output.image.Y.hi)
    (ownsStack : ∀ byte, imageStackFootprint output i byte → footprint i byte)
    (pending : body[i]? = some none)
    (declared : i ≤ output.starts.length) (inside : index < output.image.Ks)
    (successor : ImageRootInstruction output i next)
    (keepsRoot : ∀ {m r}, ImageRootPhase output E history m i r state → pendingPhase m i r)
    (apart : ∀ start, E.starts[i]? = some start →
      ∀ n, n < (encodeEnv output.image.Y start.2).length → index ≠ FB + FB + n) :
    let fp := BitVec.ofNat 64 (output.image.fp0 + 8 * (output.image.Ks * i))
    let address := slot fp (BitVec.ofNat 64 index)
    before.ths[i]? = some (some (wr64 address word next)) →
    ImageRootPhase output E history (before.ms.1.view i) i (wr64 address word next) state →
    imageTSO.ans before.ms i (.wr address word) answer memory →
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set i (some (.next next))⟩
    ProcessStep imageTSO actI before [] after ∧
      ImageRuntimePartition footprint output E O history after state body pendingPhase := by
  intro fp address running current answered
  obtain ⟨rfl, phase, _⟩ := ImageRootPhase.store declared inside successor apart current answered
  exact partition.pending_store placed ownsStack pending
    (fun _ written => imageStackFootprint_slot declared inside written) running answered (keepsRoot phase)

/-- A scoped startup read advances only the pending root, using the
    actual TSO response and leaving every body snapshot intact. -/
theorem image_pending_root_read [Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
    {O : Orakel (declOf output.compiled.unit)} {history : List Ev} {before : Cfg imageTSO (Res T)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe} {memory : imageTSO.St}
    {footprint : Nat → W → Prop} {body : List (Option (Res T))}
    {i width : Nat} {address : W} {resume : Ans → Res T} {answer : Ans}
    {pendingPhase : Mem → Nat → Res T → Prop}
    (partition : ImageRuntimePartition footprint output E O history before state body pendingPhase)
    (pending : body[i]? = some none)
    (running : before.ths[i]? = some (some (.ask (.rd width address) resume)))
    (phase : ImageRootPhase output E history (before.ms.1.view i) i (.ask (.rd width address) resume) state)
    (keepsRoot : ∀ {m r}, ImageRootPhase output E history m i r state → pendingPhase m i r)
    (pastLoader : i ≠ 0 ∨ Res.ask (.rd width address) resume ≠ Runner.Beweis.t4)
    (scope : ∀ byte, byteWindow (readWidth width) address byte → imageRootReads output i byte)
    (answered : imageTSO.ans before.ms i (.rd width address) answer memory) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set i (some (resume answer))⟩
    ProcessStep imageTSO actI before [] after ∧
      ImageRuntimePartition footprint output E O history after state body pendingPhase := by
  intro after
  obtain ⟨unchanged, continued⟩ := phase.read pastLoader scope answered
  refine ⟨.ask running rfl rfl answered rfl,
    ImageRuntimePartition.advance_pending partition pending rfl (keepsRoot continued) ?_ ?_ ?_ ?_⟩
  · intro j _
    rw [show after.ms = memory from rfl, unchanged]
  · rw [show after.ms = memory from rfl, unchanged]
    exact partition.1
  · rw [show after.ms = memory from rfl, unchanged]
    exact fun current => current
  · intro snapshots positions committed related _
    rw [show after.ms = memory from rfl, unchanged]
    exact ⟨committed, related⟩

end Gabbro.Stage0
