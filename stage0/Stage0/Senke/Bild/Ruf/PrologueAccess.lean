module

public import Stage0.Senke.Bild.Ruf.RootProlog
public import Stage0.Senke.Bild.Mehr.Ort.LockFootprint
import Stage0.Senke.Bild.Ruf.Idle.Lowering

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Gabbro.Stage0.Senke Gabbro.Stage0.Senke.BildMehr Gabbro.Stage0.Senke.Faeden
  Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options}

/-- The source storage of a pending root retains the carriers used by
    its entry test and by the snapshots of its postcondition. -/
def RootContractsAtStart {D : Deklaration} (E : Einheit D) (f : D.Fn) (storage : Speicher D.mitRuhe) : Prop :=
  ∀ carrier, carrier ∈ (E.P.mitRuhe.requires (some f)).orte ∨
    carrier ∈ (E.P.mitRuhe.ensures (some f)).orte → TraegerGleich storage (speicherR E.sp0) carrier

theorem RootContractsAtStart.initial {D : Deklaration} (E : Einheit D) (f : D.Fn) :
    RootContractsAtStart E f (imageSourceStart E).m.speicher :=
  fun carrier _ => traegerGleich_refl _ carrier

/-- The local source frame and world inputs needed before a root starts
    its compiled function. They can persist while other roots run. -/
structure RootEntrySource {D : Deklaration} (E : Einheit D) (thread : Nat)
    (machine : RufMaschineG D.mitRuhe) : Prop where
  head : machine.faeden thread = (imageSourceStart E).m.faeden thread
  contracts : ∀ {root}, E.starts[thread]? = some root → RootContractsAtStart E root.1 machine.speicher

theorem RootEntrySource.initial {D : Deklaration} (E : Einheit D) (thread : Nat) :
    RootEntrySource E thread (imageSourceStart E).m :=
  ⟨rfl, fun {root} _ => RootContractsAtStart.initial E root.1⟩

theorem RootEntrySource.transport {D : Deklaration} {E : Einheit D} {thread : Nat}
    {before after : RufMaschineG D.mitRuhe} (start : RootEntrySource E thread before)
    (head : after.faeden thread = before.faeden thread)
    (storage : after.speicher = before.speicher) : RootEntrySource E thread after := by
  refine ⟨head.trans start.head, ?_⟩
  rw [storage]
  exact start.contracts

/-- Commit a source step issued by another thread while this root is
    still in its startup code. Its entry contract values stay fixed. -/
theorem RootContractsAtStart.other_step {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    (hardware : HardwareAnnahmenHw O E.Q)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) {thread issuer : Nat} (different : thread ≠ issuer)
    {root : Σ f : (declOf output.compiled.unit).Fn, Env _ ((declOf output.compiled.unit).params f)}
    (declared : E.starts[thread]? = some root)
    {before after : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (reached : ImageReach output E O (imageSourceStart E) before)
    (stepped : RufSchrittGX E.P.mitRuhe O.mitRuhe output.image.passes
      (GeteiltV (D := declOf output.compiled.unit) E.P E.ws) before.m issuer after.m)
    (initial : RootContractsAtStart E root.1 before.m.speicher) :
    RootContractsAtStart E root.1 after.m.speicher :=
  output.root_initial_contract_other_step hardware accepted duties different declared
    (fadenErreichbarX_GX reached) stepped initial

/-- A committed run of one issuer preserves every other pending root's
    entry contract and snapshot, including across several source steps. -/
theorem RootContractsAtStart.other_run {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    (hardware : HardwareAnnahmenHw O E.Q)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) {thread issuer : Nat} (different : thread ≠ issuer)
    {root : Σ f : (declOf output.compiled.unit).Fn, Env _ ((declOf output.compiled.unit).params f)}
    (declared : E.starts[thread]? = some root)
    {before after : RufMaschineG (declOf output.compiled.unit).mitRuhe}
    (ran : RufLaufG E.P.mitRuhe O.mitRuhe output.image.passes issuer before after) :
    RufErreichbarGX E.P.mitRuhe O.mitRuhe output.image.passes
      (GeteiltV (D := declOf output.compiled.unit) E.P E.ws) (imageSourceStart E).m before →
    RootContractsAtStart E root.1 before.speicher → RootContractsAtStart E root.1 after.speicher := by
  induction ran with
  | refl => exact fun _ initial => initial
  | schritt step _ ih =>
    intro reached initial
    have gx := gx_aus_g (P := E.P.mitRuhe) (Tg := GeteiltV (D := declOf output.compiled.unit) E.P E.ws) step
    exact ih (.schritt _ _ issuer reached gx)
      (output.root_initial_contract_other_step hardware accepted duties different declared reached gx initial)

theorem RootEntrySource.other_run {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    (hardware : HardwareAnnahmenHw O E.Q)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) {thread issuer : Nat} (different : thread ≠ issuer)
    {before : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {after : RufMaschineG (declOf output.compiled.unit).mitRuhe}
    (reached : ImageReach output E O (imageSourceStart E) before)
    (inputs : RootEntrySource E thread before.m)
    (ran : RufLaufG E.P.mitRuhe O.mitRuhe output.image.passes issuer before.m after) :
    RootEntrySource E thread after :=
  ⟨(rufLaufG_fremd ran thread different).trans inputs.head,
    fun {root} declared => RootContractsAtStart.other_run hardware accepted duties different declared
      ran (fadenErreichbarX_GX reached) (inputs.contracts declared)⟩

/-- A dormant worker has never issued a source step. All of its
    declared contract inputs still have their initial values. -/
theorem RootContractsAtStart.dormant {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    (hardware : HardwareAnnahmenHw O E.Q)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) {thread : Nat}
    {root : Σ f : (declOf output.compiled.unit).Fn, Env _ ((declOf output.compiled.unit).params f)}
    (declared : E.starts[thread]? = some root)
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (reached : ImageReach output E O (imageSourceStart E) state)
    (notStarted : state.lebt thread = false) :
    RootContractsAtStart E root.1 state.m.speicher := by
  induction reached with
  | start => exact RootContractsAtStart.initial E root.1
  | schritt before after reached step ih =>
    cases step with
    | lauf issuer _ alive _ stepped =>
      have different : thread ≠ issuer := by
        intro same
        subst issuer
        rw [show before.lebt thread = false from notStarted] at alive
        cases alive
      exact RootContractsAtStart.other_step hardware accepted duties different declared reached stepped (ih notStarted)
    | start _ children _ _ _ _ =>
      by_cases member : thread ∈ children
      · simp only [if_pos member, Bool.true_eq_false] at notStarted
      · exact ih (by simpa only [if_neg member] using notStarted)
    | kind _ child _ _ _ =>
      by_cases same : thread = child
      · simp only [if_pos same, Bool.true_eq_false] at notStarted
      · exact ih (by simpa only [if_neg same] using notStarted)
    | join => exact ih notStarted

/-- A dormant source thread still has its full prepared entry. -/
theorem RootEntrySource.dormant {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    (hardware : HardwareAnnahmenHw O E.Q)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) {thread : Nat} {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (reached : ImageReach output E O (imageSourceStart E) state) (inactive : state.lebt thread = false) :
    RootEntrySource E thread state.m :=
  ⟨(fadenInvX_erreichbar reached).schlaeft thread inactive,
    fun {root} declared => RootContractsAtStart.dormant hardware accepted duties declared reached inactive⟩

theorem RootContractsAtStart.requires {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} (unit : ImageModelUnit output E)
    {storage : Speicher (declOf output.compiled.unit).mitRuhe}
    {root : Σ f : (declOf output.compiled.unit).Fn, Env _ ((declOf output.compiled.unit).params f)}
    {thread : Nat} (declared : E.starts[thread]? = some root)
    (initial : RootContractsAtStart E root.1 storage) :
    ReqAmEintritt output.compiled.program root.1 (worldZ (storage.welt [])) root.2 := by
  have listed := List.mem_of_getElem? declared
  rw [unit.starts] at listed
  have original : ReqAmEintritt E.P root.1 (E.sp0.welt []) root.2 := by
    rw [unit.program, unit.memory]
    exact output.startRequires root listed
  have lifted := (req_mitRuhe_iff E.P root.1 (E.sp0.welt []) root.2).mpr original
  have worlds : OrtGleich (fun carrier => carrier ∈ (E.P.mitRuhe.requires (some root.1)).orte)
      (storage.welt []) ((speicherR E.sp0).welt []) :=
    ⟨rfl, fun table read => initial (.inl table) (.inl read),
      fun global read => initial (.inr global) (.inl read)⟩
  have current : ReqAmEintritt E.P.mitRuhe (some root.1) (storage.welt []) (envR root.2) := by
    unfold ReqAmEintritt at lifted ⊢
    rw [worlds.wert _ (fun _ read => read) (envR root.2)]
    exact lifted
  rw [← unit.program]
  apply (req_mitRuhe_iff E.P root.1 (worldZ (storage.welt [])) root.2).mp
  rwa [worldR_worldZ]

theorem RootContractsAtStart.snapshot {D : Deklaration} {E : Einheit D}
    {f : D.Fn} {storage : Speicher D.mitRuhe} (initial : RootContractsAtStart E f storage)
    (cell : Zelle D.mitRuhe) (captured : cell ∈ oldCells (E.P.mitRuhe.ensures (some f))) :
    cell.val (storage.welt []) = cell.val ((speicherR E.sp0).welt []) := by
  have same := initial cell.carrier (.inr (oldCells_carrier _ cell captured))
  cases cell with
  | glob global => exact same
  | elem table field key => exact congrFun (congrFun same key) field

/-- A solo reference can use the sequential ticket words while
    retaining the committed world, code and frames below them. -/
theorem WeltAt.withTicketReference {D : Deklaration} {layout : Lay D}
    {world : World D} {committed tickets : Mem} {fp : W} {slots : Nat} {held : List D.Lock}
    (geometry : LayIn layout) (stored : WeltAt committed layout world)
    (solo : TicketSync tickets layout fp slots held) :
    ∃ reference, GleichAuf (fun byte => byte.toNat < layout.hi) reference committed ∧
      WeltAt reference layout world ∧ TicketSync reference layout fp slots held := by
  let reference : Mem :=
    ⟨fun byte => if byte.toNat < layout.hi then committed.b byte else tickets.b byte,
      fun byte => if byte.toNat < layout.hi then committed.rd byte else tickets.rd byte,
      fun byte => if byte.toNat < layout.hi then committed.wr byte else tickets.wr byte⟩
  have below : GleichAuf (fun byte => byte.toNat < layout.hi) reference committed := by
    intro byte inside
    simp only [GleichAt, reference, if_pos inside, and_self]
  have worldLimit := geometry.2.2.trans (by decide : (2 : Nat) ^ 31 < 2 ^ 64)
  have sameWorld : WeltAt reference layout world := by
    refine ⟨?_, ?_, ?_⟩
    · intro table field index present
      have last := (geometry.1 table field index present).2
      exact ValueAt.congr_read_bytes (last.trans_lt worldLimit)
        (fun byte _ inside => let same := below byte (inside.trans_le last); ⟨same.1, same.2.1⟩)
        (stored.1 table field index present)
    · intro global
      have last := (geometry.2.1 global).2
      exact ValueAt.congr_read_bytes (last.trans_lt worldLimit)
        (fun byte _ inside => let same := below byte (inside.trans_le last); ⟨same.1, same.2.1⟩)
        (stored.2.1 global)
    · intro address start finish
      have exactAddress : (BitVec.ofNat 64 address).toNat = address := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (finish.trans worldLimit)]
      have inside : (BitVec.ofNat 64 address).toNat < layout.hi := by rwa [exactAddress]
      exact (below _ inside).2.2.trans (stored.2.2 address start finish)
  have sameWord (lock : D.Lock) (k : Nat) (fits : k ≤ 2) (offset : Nat) (inside : offset < 8) :
      GleichAt reference tickets (BitVec.ofNat 64 (layout.lk lock + 8 * k) + BitVec.ofNat 64 offset) := by
    obtain ⟨first, last⟩ := solo.lay lock
    have limit := solo.sye.trans (by decide : (2 : Nat) ^ 31 < 2 ^ 64)
    have address : (BitVec.ofNat 64 (layout.lk lock + 8 * k) + BitVec.ofNat 64 offset).toNat =
        layout.lk lock + 8 * k + offset := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have outside : ¬ (BitVec.ofNat 64 (layout.lk lock + 8 * k) + BitVec.ofNat 64 offset).toNat < layout.hi := by
      omega
    simp only [GleichAt, reference, if_neg outside, and_self]
  have sameRead (lock : D.Lock) (k : Nat) (fits : k ≤ 2) :
      reference.rd64 (BitVec.ofNat 64 (layout.lk lock + 8 * k)) =
        tickets.rd64 (BitVec.ofNat 64 (layout.lk lock + 8 * k)) := by
    unfold Mem.rd64
    rw [Mem.all_congr (fun j hj => (sameWord lock k fits j hj).2.1),
      Mem.le_congr (fun j hj => (sameWord lock k fits j hj).1)]
  refine ⟨reference, below, sameWorld, ⟨solo.sb31, solo.st, solo.st31, solo.lo, solo.room,
    solo.band, solo.lay, solo.sye, solo.dis, ?_, ?_⟩⟩
  · intro lock k fits
    rw [Mem.all_congr (fun j hj => (sameWord lock k fits j hj).2.2)]
    exact solo.wr lock k fits
  · intro lock
    obtain ⟨next, serving, nextWord, servingWord, waitingWord, mine, free⟩ := solo.zust lock
    exact ⟨next, serving, (sameRead lock 0 (by decide)).trans nextWord,
      (sameRead lock 1 (by decide)).trans servingWord, (sameRead lock 2 (by decide)).trans waitingWord, mine, free⟩

/-- Each stack's solo ticket view comes from the loaded initial image. -/
theorem Emitted.loaded_root_tickets [Kern] (output : Emitted src reserve options)
    {memory : Mem} (loaded : BytesAt memory Runner.Prog.IMG output.bytes) {thread : Nat}
    (declared : thread ≤ output.starts.length) (header : FB < output.image.Ks) :
    TicketSync memory output.image.Y.withIdle
      (slot (BitVec.ofNat 64 (output.image.fp0 + 8 * (output.image.Ks * thread))) (BitVec.ofNat 64 FB))
      (output.image.Ks - FB) [] := by
  obtain ⟨_, _, _, _, _, roots, _, _⟩ := bild_lage output.emission output.funktionen_voll
    (fun base bound => layU_in output.compiled.unit output.tor base bound)
    (fun base => layU_dis output.compiled.unit output.tor base)
    (fun base => by simp only [layU]; omega)
    (fun base => layU_sync output.compiled.unit output.tor base)
  have stack : thread ≤ output.image.roots.length := by
    simpa only [roots, List.length_map, Emitted.starts] using declared
  have base := (bild_initialized_loaded_u output.initialValid output.emission output.funktionen_voll loaded).2.2.1
    thread stack
  have sync := base.call header
  exact ⟨sync.sb31, sync.st, sync.st31, sync.lo, sync.room, sync.band,
    sync.lay, sync.sye, sync.dis, sync.wr, sync.zust⟩

/-- The private root stack, installed code, required carriers and entry snapshots
    supply the read bytes of the root prologue. -/
def imagePrologueReads (output : Emitted src reserve options) (thread : Nat)
    (f : (declOf output.compiled.unit).Fn) (byte : W) : Prop :=
  imageStackFootprint output thread byte ∨ byte.toNat < output.image.fp0 ∨
    ∃ cell : Zelle (declOf output.compiled.unit), cell.da output.image.Y ∧
      (cell.carrier ∈ (output.compiled.program.requires f).orte ∨
        cell ∈ oldCells (output.compiled.program.ensures f)) ∧
      cell.adr output.image.Y ≤ byte.toNat ∧ byte.toNat < cell.adr output.image.Y + cell.bytes

def imageBodyEntryReads (output : Emitted src reserve options)
    (E : Einheit (declOf output.compiled.unit)) (state : FadenMaschine (declOf output.compiled.unit).mitRuhe)
    (thread : Nat) (additional : W → Prop) (byte : W) : Prop :=
  imageRuntimeFootprint output E state.m thread byte ∨ byte.toNat < output.image.fp0 ∨
    imagePlainRootReads output E thread byte ∨ additional byte

theorem Emitted.body_entry_reads_below_locks [Kern] (output : Emitted src reserve options)
    {E : Einheit (declOf output.compiled.unit)} {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {thread : Nat} {f : (declOf output.compiled.unit).Fn} {byte : W}
    (order : output.image.Y.lo ≤ output.image.Y.hi)
    (read : imageBodyEntryReads output E state thread (imagePrologueReads output thread f) byte) :
    byte.toNat < output.image.Y.hi := by
  have codeBefore : output.image.fp0 ≤ output.image.Y.hi := by
    have bounded := output.stackReservation_bounds.1
    omega
  rcases read with owns | installed | plain | stack | installed | ⟨cell, present, _, first, last⟩
  · rcases imageRuntimeFootprint_placed output.layout_checked.1.withIdle owns with stack | world
    · exact (imageStackFootprint_before_world stack).trans_le order
    · exact world.2
  · exact installed.trans_le codeBefore
  · exact (carrierFootprint_bounds output.layout_checked.1.withIdle plain).2
  · exact (imageStackFootprint_before_world stack).trans_le order
  · exact installed.trans_le codeBefore
  · exact (carrierFootprint_bounds output.layout_checked.1
      (carriers := fun _ => True) ⟨cell, present, trivial, first, last⟩).2

/-- Every buffered-byte owner allowed by the checked image footprint is
    the reader itself whenever the prologue can read that byte. -/
theorem Emitted.prologue_read_owner [Kern] (output : Emitted src reserve options)
    {E : Einheit (declOf output.compiled.unit)} (unit : ImageModelUnit output E)
    (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) {thread writer : Nat}
    {root : Σ f : (declOf output.compiled.unit).Fn, Env _ ((declOf output.compiled.unit).params f)}
    (declared : E.starts[thread]? = some root)
    {source : RufMaschineG (declOf output.compiled.unit).mitRuhe} {byte : W}
    (readable : imagePrologueReads output thread root.1 byte)
    (owned : imageRuntimeFootprint output E source writer byte) : writer = thread := by
  have placed (owner : Nat) (x : W) (owns : imageRuntimeFootprint output E source owner x) :=
    imageRuntimeFootprint_placed output.layout_checked.1.withIdle owns
  rcases readable with stack | code | ⟨cell, valid, reads, first, last⟩
  · exact imageStackFootprint_owner placed stack owned
  · exact ((Nat.not_le_of_lt code) (imageFootprint_after_code placed owned)).elim
  have readsContract : cell.carrier ∈ (E.P.requires root.1).orte ∨ cell.carrier ∈ (E.P.ensures root.1).orte := by
    rw [unit.program]
    exact reads.elim Or.inl (fun captured => .inr (oldCells_carrier _ cell captured))
  have listed : root.1 ∈ E.ws := by
    unfold Einheit.ws
    exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? declared)))
  let physical := cell.withIdle
  have allocated := (cell.withIdle_da output.image.Y).mpr valid
  have begins : physical.adr output.image.Y.withIdle ≤ byte.toNat := by
    simpa only [physical, Zelle.withIdle_adr] using first
  have ends : byte.toNat < physical.adr output.image.Y.withIdle + physical.bytes := by
    simpa only [physical, Zelle.withIdle_adr, Zelle.withIdle_bytes] using last
  have separated := output.layout_checked.2.1.withIdle
  have unguarded : ∀ lock, ¬ Bewacht physical.carrier lock := by
    have noGuard := output.root_contract_unguarded hardware accepted listed readsContract
    cases cell <;> exact noGuard
  rcases owned with (stack | guarded) | plain
  · have world := carrierFootprint_bounds output.layout_checked.1.withIdle
      (carriers := fun _ => True) ⟨physical, allocated, trivial, begins, ends⟩
    exact ((Nat.not_le_of_lt (imageStackFootprint_before_world stack)) world.1).elim
  · obtain ⟨other, present, lower, higher, lock, _⟩ := guarded
    have equal : physical = other := by
      by_contra different
      rcases separated.spans physical other allocated present different with left | right <;> omega
    obtain ⟨guard, guards⟩ := lock
    exact (unguarded guard (equal.symm ▸ guards)).elim
  · have entry : (initRuhe E.starts thread).1 = some root.1 := by
      change (initRuhe E.starts thread).1 = _
      rw [initRuhe, declared]
    have reached : kVon E.P.mitRuhe (fsRuhe output.fsA.1) (initRuhe E.starts) thread (some root.1) = true := by
      rw [← entry]
      exact reachB_wurzel E.P.mitRuhe (fsRuhe output.fsA.1) (initRuhe E.starts thread).1
    have known : physical.carrier ∈ (E.P.mitRuhe.requires (some root.1)).orte ∨
        physical.carrier ∈ (E.P.mitRuhe.ensures (some root.1)).orte := by
      cases cell <;> simpa only [physical, Zelle.withIdle, Zelle.carrier,
        requires_mitRuhe_orte, ensures_mitRuhe_orte] using readsContract
    have inFootprint : physical.carrier ∈ fussOrteG E.P.mitRuhe (some root.1) :=
      fuss_teilG _ _ (known.elim (fun read => fuss_req _ _ read) (fun read => fuss_ens _ _ read))
    exact plainWriterFootprint_access hardware accepted duties separated allocated begins ends plain reached
      (.inl inFootprint)

/-- Every prologue read sees the same bytes in the projected memory and
    in the issuer's actual TSO view. -/
theorem ImageRuntimePartition.prologue_projection [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} (unit : ImageModelUnit output E)
    (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) {O : Orakel (declOf output.compiled.unit)}
    {history : List Ev} {machine : Cfg imageTSO (Res T)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {body : List (Option (Res T))} {pendingPhase : Mem → Nat → Res T → Prop}
    (partition : ImageRuntimePartition (imageRuntimeFootprint output E state.m)
      output E O history machine state body pendingPhase)
    {thread : Nat}
    {root : Σ f : (declOf output.compiled.unit).Fn, Env _ ((declOf output.compiled.unit).params f)}
    (declared : E.starts[thread]? = some root) :
    GleichAuf (imagePrologueReads output thread root.1)
      (projectSCState (imageRuntimeFootprint output E state.m) machine.ms).1 (machine.ms.1.view thread) := by
  intro byte read
  exact mergedView_accessible_at machine.ms.1 _ thread byte
    (fun issuer store queued address touched => (partition.1 issuer store queued address touched).1)
    (fun _ owned => output.prologue_read_owner unit hardware accepted duties declared read owned)

/-- The committed source world agrees with the projected runtime on
    the bytes accessible to a pending root. -/
theorem ImageRuntimePartition.pending_world [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {history : List Ev} {machine : Cfg imageTSO (Res T)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {body : List (Option (Res T))} {pendingPhase : Mem → Nat → Res T → Prop}
    (partition : ImageRuntimePartition (imageRuntimeFootprint output E state.m)
      output E O history machine state body pendingPhase)
    {thread : Nat} (pending : body[thread]? = some none) {reads : W → Prop}
    (accessible : ∀ byte, reads byte → ∀ owner, imageRuntimeFootprint output E state.m owner byte → owner = thread) :
    ∃ committed, WeltAt committed output.image.Y.withIdle (state.m.speicher.welt []) ∧
      GleichAuf reads (projectSCState (imageRuntimeFootprint output E state.m) machine.ms).1 committed := by
  rcases partition.2.2.1 with ⟨_, world⟩ | ⟨snapshots, positions, committed, related, indices⟩
  · exact ⟨_, world, fun byte _ => GleichAt.refl _ byte⟩
  · refine ⟨committed, related.welt, fun byte read => related.aussen byte ?_⟩
    intro issuer snapshot known written
    have actual := accessible byte read issuer ((indices issuer snapshot known).2.write byte written)
    subst issuer
    have live := related.zustand thread snapshot known
    change body[thread]? = some (some snapshot.r) at live
    rw [pending] at live
    cases live

/-- The pending root reads the exact committed model values for its prologue. -/
theorem ImageRuntimePartition.prologue_world [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} (unit : ImageModelUnit output E)
    (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) {O : Orakel (declOf output.compiled.unit)}
    {history : List Ev} {machine : Cfg imageTSO (Res T)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {body : List (Option (Res T))} {pendingPhase : Mem → Nat → Res T → Prop}
    (partition : ImageRuntimePartition (imageRuntimeFootprint output E state.m)
      output E O history machine state body pendingPhase)
    {thread : Nat} (pending : body[thread]? = some none)
    {root : Σ f : (declOf output.compiled.unit).Fn, Env _ ((declOf output.compiled.unit).params f)}
    (declared : E.starts[thread]? = some root) :
    ∃ committed, WeltAt committed output.image.Y (worldZ (state.m.speicher.welt [])) ∧
      GleichAuf (imagePrologueReads output thread root.1) (machine.ms.1.view thread) committed := by
  let footprint := imageRuntimeFootprint output E state.m
  have accessible (byte : W) (read : imagePrologueReads output thread root.1 byte)
      (owner : Nat) (owned : footprint owner byte) : owner = thread :=
    output.prologue_read_owner unit hardware accepted duties declared read owned
  obtain ⟨committed, world, agrees⟩ := partition.pending_world pending accessible
  have projected := partition.prologue_projection unit hardware accepted duties declared
  refine ⟨committed, ?_, fun byte read => (projected byte read).symm.trans (agrees byte read)⟩
  ·
    apply WeltAt.withIdle_iff.mp
    rwa [worldR_worldZ]

/-- The reading thread receives the complete canonical words for its
    precondition and snapshots from the committed world at this boundary. -/
theorem Emitted.prologue_sources [Kern] (output : Emitted src reserve options)
    {thread : Nat} {f : (declOf output.compiled.unit).Fn} {committed view : Mem}
    {world : World (declOf output.compiled.unit)}
    (stored : WeltAt committed output.image.Y world)
    (agrees : ∀ byte, imagePrologueReads output thread f byte → output.image.Y.lo ≤ byte.toNat →
      GleichAt view committed byte) :
    WorldOnAt view output.image.Y world (· ∈ (output.compiled.program.requires f).orte) ∧
      ∀ cell ∈ oldCells (output.compiled.program.ensures f), cell.da output.image.Y →
        ValueAt output.image.Y view (BitVec.ofNat 64 (cell.adr output.image.Y)) 0 cell.ty (cell.val world) := by
  let L := output.image.Y
  have layout := output.layout_checked.1
  have value (cell : Zelle (declOf output.compiled.unit)) (valid : cell.da L)
      (reads : cell.carrier ∈ (output.compiled.program.requires f).orte ∨
        cell ∈ oldCells (output.compiled.program.ensures f)) :
      ValueAt L view (BitVec.ofNat 64 (cell.adr L)) 0 cell.ty (cell.val world) := by
    have written : ValueAt L committed (BitVec.ofNat 64 (cell.adr L)) 0 cell.ty (cell.val world) := by
      cases cell with
      | glob g => exact stored.2.1 g
      | elem t field index => exact stored.1 t field index valid
    have placed : L.lo ≤ cell.adr L ∧ cell.adr L + 8 * valueWords cell.ty ≤ L.hi := by
      cases cell with
      | glob g => exact layout.2.1 g
      | elem t field index => exact layout.1 t field index valid
    have bound := placed.2.trans_lt (layout.2.2.trans (by decide : (2 : Nat) ^ 31 < 2 ^ 64))
    refine ValueAt.congr_read_bytes bound (fun byte first last => ?_) written
    have exactBytes := agrees byte (.inr (.inr ⟨cell, valid, reads, first, by cases cell <;> exact last⟩))
      (placed.1.trans first)
    exact ⟨exactBytes.1, exactBytes.2.1⟩
  exact ⟨⟨fun t read field index valid => value (.elem t field index) valid (.inl read),
    fun g read => value (.glob g) trivial (.inl read)⟩,
    fun cell read valid => value cell valid (.inr read)⟩

end Gabbro.Stage0
