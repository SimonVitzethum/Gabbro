module

public import Stage0.Senke.Bild.Mehr.Ort.AtomicExchange
public import Stage0.Senke.Bild.Mehr.Ort.LockFootprint
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0.Senke.BildMehr

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg Gabbro.Stage0.Senke.Faeden
  Gabbro.Stage0.Senke Gabbro.Stage0.Senke.BildLauf
  Runner Runner.IR Runner.Mem Runner.Mach Runner.Beweis

/-- The load cell of the emitted `awaits` reads the address from its
    destination slot, where the preceding instruction saved it. -/
theorem image_awaits_prefix [Kern]
    {machine : Cfg imageTSO (Res T)} {code tail : List II} {base frame : W}
    {thread position scratch address : Nat}
    (atCode : At code position ([ci 1 scratch address 0, ci 15 scratch scratch 0] ++ tail))
    (encoded : CodeAt (machine.ms.1.view thread) base code)
    (sized : scratch < 2 ^ 31)
    (saved : (machine.ms.1.view thread).rd64 (slot frame (BitVec.ofNat 64 scratch)) =
      some (BitVec.ofNat 64 address))
    (running : machine.ths[thread]? = some (some (.next
      ⟨base + BitVec.ofNat 64 (16 * (position + 1)), frame⟩))) :
    let pointer := T.mk (base + BitVec.ofNat 64 (16 * (position + 1))) frame
    ProcessPrefix imageTSO actI machine [] 4
      ⟨machine.ms, machine.ths.set thread
        (some (.ask (.rd 8 (BitVec.ofNat 64 address)) (fun reply => opt reply fun pair => ret1 pointer pair.1)))⟩ := by
  have cell : code[position + 1]? = some (ci 15 scratch scratch 0) :=
    atCode.get (j := 1) rfl
  refine image_load_at running encoded rfl cell ?_
  rw [sx_nat sized]
  exact saved

/-- The source position after binding the value of a publication load. -/
def AwaitedBlock {D : Deklaration} (source : RufMaschineG D) (thread : Faden) (old : RufFadenG D) (global : D.Glob)
    {Γ : Ctx} {Λ Λ' : List (Res D)} {l : Bool} (env : Env D Γ)
    (body : Block D (vertragVon D old.kopf.f) l (D.gtyp global :: Γ) Λ Λ')
    (tail : GRest D (vertragVon D old.kopf.f) l Γ Λ') (next : RufMaschineG D) : Prop :=
  let input := source.weltVon thread
  let observed := (input.fragt (.inr (.inr global))).lese Λ [.inr global]
  next.faeden thread = ⟨old.stapel, ⟨old.kopf.f, old.kopf.rho, old.kopf.s0,
    ⟨l, D.gtyp global :: Γ, Λ, .cons (input.globs global) env, .dann body (.schrumpf tail)⟩⟩, observed.spur, old.log⟩

/-- Linearize the answer to an emitted publication load in GX. -/
theorem image_awaits_GX [Kern] {D : Deklaration} {layout : Senke.Lay D}
    {P : Programm D} {O : Orakel D} [SichtOK O] {passes : Nat} {shared : D.Tab ⊕ D.Glob → Prop}
    {machine : Cfg imageTSO (Res T)} {memory : imageTSO.St} {reply : Ans} {resume : Ans → Res T}
    {thread : Nat} {global : D.Glob} {source : FadenMaschine D} {old : RufFadenG D} {footprint : Nat → W → Prop}
    {Γ : Ctx} {Λ Λ' : List (Res D)} {l : Bool}
    (allowed : gdarf D global Λ) (atomic : D.atomar global = true)
    (located : source.m.faeden thread = old)
    (body : Block D (vertragVon D old.kopf.f) l (D.gtyp global :: Γ) Λ Λ')
    (tail : GRest D (vertragVon D old.kopf.f) l Γ Λ')
    (env : Env D Γ)
    (head : old.kopf.rest =
      ⟨l, Γ, Λ, env, .dann (.awaits global (D.nutzlast global) rfl allowed atomic body) tail⟩)
    (live : source.lebt thread = true) (ready : source.wartet thread = [])
    (held : Gabbro.Grammatik.HeldIn Λ (offen old.spur))
    (single : aggregateFits (D.gtyp global) = true)
    (represented : ValueAt layout (projectSCState footprint machine.ms).1
      (BitVec.ofNat 64 (layout.ga global)) 0 (D.gtyp global) ((source.m.weltVon thread).globs global))
    (buffers : PrivateBuffers footprint machine.ms.1)
    (outside : ∀ byte, fenster (BitVec.ofNat 64 (layout.ga global)) byte → ∀ owner, ¬ footprint owner byte)
    (waiting : machine.ths[thread]? = some (some (.ask (.rd 8 (BitVec.ofNat 64 (layout.ga global))) resume)))
    (answered : imageTSO.ans machine.ms thread (.rd 8 (BitVec.ofNat 64 (layout.ga global))) reply memory) :
    let input := source.m.weltVon thread
    let question := input.fragt (.inr (.inr global))
    let observed := question.lese Λ [.inr global]
    ProcessStep imageTSO actI machine [] ⟨memory, machine.ths.set thread (some (resume reply))⟩ ∧
    memory = machine.ms ∧
    (∃ word extra, reply = some (word, extra) ∧ Enc layout (D.gtyp global) (input.globs global) word) ∧
    ∃ next, FadenSchrittX P O passes shared source { source with m := next } ∧
      next.speicher = source.m.speicher ∧ PrivateSourceTrace source.m.lauf next.lauf ∧
      (∀ i, i ≠ thread → next.faeden i = source.m.faeden i) ∧
      (∀ i, offen (next.faeden i).spur = offen (source.m.faeden i).spur) ∧
      AwaitedBlock source.m thread old global env body tail next := by
  subst old
  intro input question observed
  let address := BitVec.ofNat 64 (layout.ga global)
  obtain ⟨word, read, encoded⟩ := ValueAt.cellWord (aggregateFits_compat single) represented
  have agrees : GleichAuf (fenster address) (projectSCState footprint machine.ms).1 machine.ms.1.m :=
    fun byte hit => mergedView_committed_at machine.ms.1 footprint byte
      (fun ⟨owner, claimed⟩ => outside byte hit owner claimed)
  have committed : machine.ms.1.m.rd64 address = some word := (gleich_rd64 agrees).symm.trans read
  obtain ⟨ran, unchanged, extra, returned⟩ :=
    image_shared_word_reply committed buffers (fun byte hit => outside byte hit thread) waiting answered
  let appended := leseEv question Λ [.inr global] ++ [.fremd (.inr (.inr global))]
  have trace : observed.spur = appended ++ (source.m.faeden thread).spur := by
    change (question.lese Λ [.inr global]).spur = _
    rw [lese_spur] <;> rfl
  have step := RufSchrittG5.dannAwaits (P := P) (O := O) (passes := passes)
    source.m thread l Γ Λ Λ' global (D.nutzlast global) rfl allowed atomic body tail env head
    (SichtOK.sicht (O := O) (g := global) (σ := question)) observed rfl appended trace held
  have gstep := RufSchrittG.g5 step
  have privateTrace : PrivateSourceTrace source.m.lauf (source.m.lauf ++ rufEigenG thread appended) := by
    refine ⟨_, rfl, ?_⟩
    intro event present called
    obtain ⟨sourceEvent, whereIn, rfl⟩ := List.mem_map.mp present
    have listed := List.mem_reverse.mp whereIn
    change sourceEvent ∈ [Ereignis.gzugriff global false Λ question.haelt, .fremd (.inr (.inr global))] at listed
    rcases List.mem_cons.mp listed with rfl | rest
    · intro impossible
      cases impossible
    · obtain rfl := List.mem_singleton.mp rest
      intro impossible
      cases impossible
  refine ⟨ran, unchanged, ⟨word, extra, returned, encoded⟩, _, .lauf source thread _ live ready (gx_aus_g gstep),
    rfl, privateTrace, rufSchrittG_fremd gstep, ?_, ?_⟩
  · intro i
    by_cases current : i = thread
    · subst i
      simp only [rufUpdateG_self]
      rw [(Erw.lese question Λ [.inr global]).offen]
      rfl
    · rw [rufSchrittG_fremd gstep i current]
  · simp only [AwaitedBlock, rufUpdateG_self] <;> rfl

/-- Uncommitted writes in other carriers do not affect the projected
    value of an unguarded atomic. The committed source value is present
    in the very projection used for registered bodies. -/
theorem MTRel.shared_atomic_cell [Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
    {O : Orakel (declOf output.compiled.unit)} {ir : Cfg imageTSO (Res T)}
    {source : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {body : List (Option (Res T))} {snapshots : Nat → Option Solo}
    {positions : Nat → MLage (declOf output.compiled.unit).mitRuhe} {committed : Mem}
    (related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (imageRuntimeFootprint output E source.m) ir.ms).1, body⟩
      source snapshots positions committed)
    (indices : ∀ i s, snapshots i = some s → SoloFootprint (imageRuntimeFootprint output E source.m) i s)
    {global : (declOf output.compiled.unit).mitRuhe.Glob}
    (atomic : (declOf output.compiled.unit).mitRuhe.atomar global = true)
    (unguarded : ∀ lock, ¬ Bewacht (.inr global) lock)
    (thread : Faden) :
    let layout := output.image.Y.withIdle
    ValueAt layout (projectSCState (imageRuntimeFootprint output E source.m) ir.ms).1
      (BitVec.ofNat 64 (layout.ga global)) 0 ((declOf output.compiled.unit).mitRuhe.gtyp global)
      ((source.m.weltVon thread).globs global) := by
  intro layout
  have placed := output.layout_checked.1.withIdle
  have bound : layout.ga global + 8 * valueWords ((declOf output.compiled.unit).mitRuhe.gtyp global) ≤
      layout.hi := (placed.2.1 global).2
  have below : layout.hi < 2 ^ 31 := placed.2.2
  have addressSpace : layout.ga global + 8 * valueWords ((declOf output.compiled.unit).mitRuhe.gtyp global) <
      2 ^ 64 := by omega
  apply ValueAt.congr_read_bytes addressSpace _ (related.welt.2.1 global)
  intro byte first last
  have same := related.aussen byte (fun owner solo active written =>
    imageRuntimeFootprint_shared_atomic atomic unguarded first last owner ((indices owner solo active).write byte written))
  exact ⟨same.1, same.2.1⟩

/-- The actual, projected and committed views agree on a shared atomic
    request. The word has no private owner and is writable in the image. -/
theorem MTRel.shared_atomic_request [Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
    {O : Orakel (declOf output.compiled.unit)} {ir : Cfg imageTSO (Res T)}
    {source : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    {body : List (Option (Res T))} {snapshots : Nat → Option Solo}
    {positions : Nat → MLage (declOf output.compiled.unit).mitRuhe} {committed : Mem}
    (related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (imageRuntimeFootprint output E source.m) ir.ms).1, body⟩ source snapshots positions committed)
    (indices : ∀ i s, snapshots i = some s → SoloFootprint (imageRuntimeFootprint output E source.m) i s)
    {global : (declOf output.compiled.unit).mitRuhe.Glob}
    (atomic : (declOf output.compiled.unit).mitRuhe.atomar global = true)
    (unguarded : ∀ lock, ¬ Bewacht (.inr global) lock)
    (single : aggregateFits ((declOf output.compiled.unit).mitRuhe.gtyp global) = true) :
    let footprint := imageRuntimeFootprint output E source.m
    let address := BitVec.ofNat 64 (output.image.Y.withIdle.ga global)
    (∀ byte, fenster address byte → ∀ owner, ¬ footprint owner byte) ∧
    GleichAuf (fenster address) (projectSCState footprint ir.ms).1 committed ∧
    Mem.all ir.ms.1.m.wr address 8 = true := by
  intro footprint address
  let layout := output.image.Y.withIdle
  have placed := output.layout_checked.1.withIdle
  have width := aggregateFits_width single
  have start : layout.lo ≤ layout.ga global := (placed.2.1 global).1
  have finish : layout.ga global + 8 ≤ layout.hi := by
    simpa only [width, Nat.mul_one] using (placed.2.1 global).2
  have below : layout.hi < 2 ^ 31 := placed.2.2
  have fits : layout.ga global + 8 ≤ 2 ^ 64 := by omega
  have outside (byte : W) (hit : fenster address byte) (owner : Nat) : ¬ footprint owner byte := by
    obtain ⟨first, last⟩ := fenster_bounds fits hit
    apply imageRuntimeFootprint_shared_atomic atomic unguarded first _ owner
    rw [width, Nat.mul_one]
    exact last
  have same : GleichAuf (fenster address) (projectSCState footprint ir.ms).1 committed :=
    fun byte hit => related.aussen byte (fun owner solo active written =>
      outside byte hit owner ((indices owner solo active).write byte written))
  refine ⟨outside, same, Mem.all_of ?_⟩
  intro offset inside
  let byte := address + BitVec.ofNat 64 offset
  have hit : fenster address byte := fenster_add address inside
  obtain ⟨first, last⟩ := fenster_bounds fits hit
  have allowed := related.welt.2.2 byte.toNat (start.trans first) (last.trans_le finish)
  have writable : committed.wr byte = true := by
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using allowed
  have actual := mergedView_committed_at ir.ms.1 footprint byte (fun ⟨owner, claimed⟩ =>
    outside byte hit owner claimed)
  exact actual.2.2.symm.trans ((same byte hit).2.2.trans writable)

/-- The actual publication-load prefix computes the shared address in
    the binding slot and reaches the load without reading its value. -/
theorem awaits_load_reference [Kern] {D : Deklaration} {layout : Lay D} {global : D.Glob}
    {memory : Mem} {pointer : T} {K reserved : Nat} {Γ : Ctx} {env : Env D Γ} {suffix : List II}
    {scope : Res T → Prop}
    (sized : layout.ga global < 2 ^ 31)
    (space : frei Γ reserved < K)
    (pre : PreS layout memory pointer.pc pointer.fp K (frei Γ reserved)
      ([ci 1 (frei Γ reserved) (layout.ga global) 0, ci 15 (frei Γ reserved) (frei Γ reserved) 0] ++ suffix)
      env reserved)
    (opcode : ∀ current : T, current = pointer ∨ current = nxt pointer →
      ∀ resume, scope (rd8 current.pc resume))
    (operand : ∀ current : T, current = pointer ∨ current = nxt pointer →
      ∀ offset : W, offset = 4 ∨ offset = 8 → ∀ resume, scope (rd32 (current.pc + offset) resume))
    (store : ∀ resume, scope (.ask (.wr (slot pointer.fp (BitVec.ofNat 64 (frei Γ reserved)))
      (BitVec.ofNat 64 (layout.ga global))) resume))
    (addressSlot : ∀ resume, scope (rd64 (slot pointer.fp (BitVec.ofNat 64 (frei Γ reserved))) resume)) :
    let load := nxt pointer
    let address := BitVec.ofNat 64 (layout.ga global)
    ∃ localView, ScopedStarM scope 1 pointer memory load localView ∧
      Agree pointer.fp (frei Γ reserved) K memory localView ∧
      PreS layout localView load.pc load.fp K (frei Γ reserved)
        ([ci 15 (frei Γ reserved) (frei Γ reserved) 0] ++ suffix) env reserved ∧
      ScopedRunP scope (step load) localView
        (.ask (.rd 8 address) (fun reply => opt reply fun pair => ret1 load pair.1)) localView := by
  intro load address
  let index := frei Γ reserved
  let localView := Mem.write memory (slot pointer.fp (BitVec.ofNat 64 index)) 8 address.toNat
  have size : index < 2 ^ 31 := by
    have small := pre.small
    omega
  have indexField : sx (II.f (index : Int)) = BitVec.ofNat 64 index := sx_nat size
  have addressField : sx (II.f (layout.ga global : Int)) = address := sx_nat sized
  obtain ⟨_, read, writes⟩ := wr_slot pre.frame space address
  have first := pre.code 0 (by simp)
  have installed : InsAt memory pointer.pc 1 (II.f (index : Int)) (II.f (layout.ga global : Int)) (II.f 0) := by
    simpa [ci, II.o, index] using first
  have ran := constantInstruction_scoped installed (by rw [indexField]; exact pre.frame.wr index space)
    (opcode pointer (.inl rfl)) (operand pointer (.inl rfl)) (by rw [indexField, addressField]; exact store)
  rw [indexField, addressField] at ran
  have tail := pre.next (a := [ci 1 index (layout.ga global) 0]) writes (Nat.le_refl index) space.le
  have loadCode := tail.code 0 (by simp)
  have loadInstalled : InsAt localView load.pc 15 (II.f (index : Int)) (II.f (index : Int)) (II.f 0) := by
    simpa [ci, II.o, index, load, nxt, localView] using loadCode
  exact ⟨localView, .next ran (.refl _ _), writes, tail, loadRequest_reference loadInstalled (by
    rw [indexField]; exact read) (opcode load (.inr rfl)) (operand load (.inr rfl) 8 (.inr rfl))
    (by rw [indexField]; exact addressSlot)⟩

/-- The private requests preparing a publication load, and the code
    operands they are allowed to read. -/
structure AwaitCodeScope (s : Solo) (pointer : T) (slot address : W) : Prop where
  opcode : ∀ current : T, current = pointer ∨ current = nxt pointer →
    ∀ resume, MemoryScopedControl s.F s.Wr (rd8 current.pc resume)
  operand : ∀ current : T, current = pointer ∨ current = nxt pointer →
    ∀ offset : W, offset = 4 ∨ offset = 8 →
    ∀ resume, MemoryScopedControl s.F s.Wr (rd32 (current.pc + offset) resume)
  store : ∀ resume, MemoryScopedControl s.F s.Wr (.ask (.wr slot address) resume)
  addressSlot : ∀ resume, MemoryScopedControl s.F s.Wr (rd64 slot resume)

/-- The two installed instructions and the single owned destination
    suffice for every request preceding the shared read. -/
theorem AwaitCodeScope.of_bytes {s : Solo} {pointer : T} {destination address : W}
    (code : ∀ offset : Nat, offset < 32 → s.F (pointer.pc + BitVec.ofNat 64 offset))
    (writes : ∀ byte, fenster destination byte → s.Wr byte)
    (writeReads : ∀ byte, s.Wr byte → s.F byte) :
    AwaitCodeScope s pointer destination address := by
  have codeWindow {start width : Nat} (fits : start + width ≤ 32) {byte : W}
      (inCode : byteWindow width (pointer.pc + BitVec.ofNat 64 start) byte) : s.F byte := by
    let base := pointer.pc + BitVec.ofNat 64 start
    let offset := (byte - base).toNat
    have inside : offset < width := inCode
    have location : byte = base + BitVec.ofNat 64 offset := by
      simp only [offset, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm base,
        BitVec.sub_add_cancel]
    rw [location]
    change s.F (pointer.pc + BitVec.ofNat 64 start + BitVec.ofNat 64 offset)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code (start + offset) (by omega)
  constructor
  · intro current site resume
    refine ⟨rfl, ?_, fun impossible => by cases impossible⟩
    intro byte reads
    rcases site with rfl | rfl
    · exact codeWindow (start := 0) (width := 1) (by decide)
        (by simpa only [fussOp, readWidth, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using reads)
    · exact codeWindow (start := 16) (width := 1) (by decide) reads
  · intro current site offset field resume
    refine ⟨rfl, ?_, fun impossible => by cases impossible⟩
    intro byte reads
    rcases site with rfl | rfl
    · rcases field with rfl | rfl
      · exact codeWindow (start := 4) (width := 4) (by decide) reads
      · exact codeWindow (start := 8) (width := 4) (by decide) reads
    · rcases field with rfl | rfl
      · exact codeWindow (start := 20) (width := 4) (by decide)
          (by simpa only [fussOp, readWidth, nxt, BitVec.add_assoc,
            show (16 : W) + 4 = BitVec.ofNat 64 20 from by decide] using reads)
      · exact codeWindow (start := 24) (width := 4) (by decide)
          (by simpa only [fussOp, readWidth, nxt, BitVec.add_assoc,
            show (16 : W) + 8 = BitVec.ofNat 64 24 from by decide] using reads)
  · intro resume
    exact ⟨rfl, fun byte hit => writeReads byte (writes byte hit), fun _ => writes⟩
  · intro resume
    exact ⟨rfl, fun byte hit => writeReads byte (writes byte hit), fun impossible => by cases impossible⟩

/-- If the active publication load asks outside the solo region, the
    request is exactly the emitted shared read, with its unchanged
    private operand view. -/
theorem awaits_actualSite [Kern] {D : Deklaration} {layout : Lay D} {global : D.Glob}
    {memory : Mem} {pointer : T} {K reserved : Nat} {Γ : Ctx} {env : Env D Γ}
    {suffix : List II} {s : Solo}
    (actual : SlotLauf pointer memory s) (outside : ¬ ImFuss s)
    (unowned : ¬ s.F (BitVec.ofNat 64 (layout.ga global)))
    (sized : layout.ga global < 2 ^ 31) (space : frei Γ reserved < K)
    (pre : PreS layout memory pointer.pc pointer.fp K (frei Γ reserved)
      ([ci 1 (frei Γ reserved) (layout.ga global) 0, ci 15 (frei Γ reserved) (frei Γ reserved) 0] ++ suffix)
      env reserved)
    (scope : AwaitCodeScope s pointer (slot pointer.fp (BitVec.ofNat 64 (frei Γ reserved)))
      (BitVec.ofNat 64 (layout.ga global))) :
    let load := nxt pointer
    let address := BitVec.ofNat 64 (layout.ga global)
    s.r = .ask (.rd 8 address) (fun reply => opt reply fun pair => ret1 load pair.1) ∧
      Agree pointer.fp (frei Γ reserved) K memory s.m ∧
      PreS layout s.m load.pc load.fp K (frei Γ reserved)
        ([ci 15 (frei Γ reserved) (frei Γ reserved) 0] ++ suffix) env reserved := by
  intro load address
  have nonlocal : ¬ MemoryScopedControl s.F s.Wr s.r := by
    intro withinScope
    apply outside
    intro request resume asked
    rw [asked] at withinScope
    exact withinScope.2
  rcases actual with ran | ⟨_, _, privateTail⟩
  · obtain ⟨localView, setup, writes, remainder, request⟩ :=
      awaits_load_reference sized space pre scope.opcode scope.operand scope.store scope.addressSlot
    have shared : ¬ MemoryScopedControl s.F s.Wr
        (.ask (.rd 8 address) (fun reply => opt reply fun pair => ret1 load pair.1)) := by
      intro within
      exact unowned (within.2.1 address (by
        simpa only [fussOp, byteWindow, fenster, show readWidth 8 = 8 from rfl] using fenster_self address))
    obtain ⟨control, memory⟩ := ScopedSoloLauf.at_blocked_request setup request shared ran nonlocal
    exact ⟨control, memory.symm ▸ writes, memory.symm ▸ remainder⟩
  · exact (nonlocal (privateTail (.refl _ _))).elim

/-- The emitted load's result copy produces the typed block environment
    from the word observed at the shared read, even if the saved view has
    an older value at the global's address. -/
theorem awaits_result_frame [Kern] {D : Deklaration} {layout : Lay D} {global : D.Glob}
    {memory : Mem} {pointer : T} {K reserved : Nat} {Γ : Ctx} {env : Env D Γ}
    {suffix : List II} {word : W} {value : Wert D (D.gtyp global)}
    (single : aggregateFits (D.gtyp global) = true)
    (space : frei Γ reserved < K)
    (pre : PreS layout memory pointer.pc pointer.fp K (frei Γ reserved)
      ([ci 15 (frei Γ reserved) (frei Γ reserved) 0] ++ suffix) env reserved)
    (encoded : Enc layout (D.gtyp global) value word) :
    let index := frei Γ reserved
    let destination := slot pointer.fp (BitVec.ofNat 64 index)
    let finish := Mem.write memory destination 8 word.toNat
    memory.rd32 (pointer.pc + 4) = some (II.f (index : Int)) ∧
    Mem.all memory.wr destination 8 = true ∧
    Agree pointer.fp index K memory finish ∧
    PreS layout finish (nxt pointer).pc pointer.fp K (frei (D.gtyp global :: Γ) reserved)
      suffix (.cons value env) reserved := by
  intro index destination finish
  obtain ⟨_, read, writes⟩ := wr_slot pre.frame space word
  have opcode := pre.code 0 (by simp)
  have next := pre.next writes (Nat.le_refl index) space.le
  have result := ValueAt.of_enc (aggregateFits_width single) read encoded
  refine ⟨?_, pre.frame.wr index space, writes, ?_⟩
  · simpa only [ci, II.o, List.cons_append, List.nil_append, List.getElem_cons_zero, Nat.mul_zero,
      BitVec.ofNat_eq_ofNat, BitVec.add_zero] using opcode.f1
  · exact ⟨Nat.le_of_eq rfl, next.small, next.frame, next.code, next.far,
      envAt_cons next.env result, trivial, wstab_true _ _⟩

end Gabbro.Stage0.Senke.BildMehr
