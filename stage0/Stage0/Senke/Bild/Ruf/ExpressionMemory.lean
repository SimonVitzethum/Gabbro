module

public import Stage0.Senke.Ausdruck.Satz
public import Stage0.Senke.Bild.Mehr.Ort.MemoryReference
public import Stage0.Senke.Bild.Rand
public import Stage0.Senke.Bild.Mehr.Relation
public import Stage0.Senke.Bild.Block.Wahl

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Stage0.Senke.BildMehr Gabbro.Stage0.Senke.BildLauf Runner Runner.IR

/-- An expression's code, lexical environment and frame permissions
    depend only on agreement over their allocated bytes. -/
theorem expression_pre_agreement [Kern] {D : Deklaration} {L : Senke.Lay D} {Γ : Ctx}
    {memory restricted : Mem} {fp pc : W} {K d reserved : Nat} {env : Env D Γ} {code : List II}
    {reads : W → Prop} (frameReads : ∀ byte, inSlots fp 0 K byte → reads byte)
    (codeReads : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * code.length → reads byte)
    (destination : d ≤ K) (agree : MaskedAgreement reads (inSlots fp 0 K) restricted memory)
    (pre : Senke.PreS L memory pc fp K d code env reserved) :
    Senke.PreS L restricted pc fp K d code env reserved := by
  have withinFrame (index : Nat) (present : index < K) (offset : Nat) (inWord : offset < 8) :
      inSlots fp 0 K (slot fp (BitVec.ofNat 64 index) + BitVec.ofNat 64 offset) :=
    frame_slot_byte pre.frame present inWord
  obtain ⟨frames, code⟩ :=
    code_frame_of_agreement pre.code pre.frame pre.far.1 (fun _ hit => hit) frameReads codeReads agree
  refine ⟨pre.ctx, pre.small, frames, code, pre.far, ?_, trivial, Senke.wstab_true _ _⟩
  · intro ty variableAt
    have stored := pre.env ty variableAt
    refine ⟨stored.1, fun word present => ?_⟩
    have width : word < Senke.valueWords ty := by simpa only [Senke.encodeWords_length] using present
    have location := Senke.variableOffset_bound variableAt
    have slotFits : Senke.vslot variableAt reserved + word < K := by
      have frame := pre.ctx
      unfold Senke.vslot Senke.frei at *
      omega
    have sameWord (j : Nat) (inside : j < 8) :=
      agree.1 _ (frameReads _ (withinFrame _ slotFits j inside))
    change restricted.rd64 (slot fp (BitVec.ofNat 64 (Senke.vslot variableAt reserved + word))) = _
    simp only [Mem.rd64,
      Mem.all_congr (fun j inside => (sameWord j inside).2),
      Mem.le_congr (fun j inside => (sameWord j inside).1)]
    exact stored.2 word present

/-- A restricted expression memory retains the exact code and lexical
    environment provided its scope covers the code and frame. -/
theorem expression_pre_mask [Kern] {D : Deklaration} {L : Senke.Lay D} {Γ : Ctx}
    {memory : Mem} {fp pc : W} {K d reserved : Nat} {env : Env D Γ} {code : List II}
    {reads : W → Prop} (frameReads : ∀ byte, inSlots fp 0 K byte → reads byte)
    (codeReads : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * code.length → reads byte)
    (destination : d ≤ K) (pre : Senke.PreS L memory pc fp K d code env reserved) :
    Senke.PreS L (maskMemory reads (inSlots fp 0 K) memory) pc fp K d code env reserved :=
  expression_pre_agreement frameReads codeReads destination
    (maskMemory_agreement reads (inSlots fp 0 K) memory frameReads).1 pre

theorem expression_mask_value [Kern] {D : Deklaration} {L : Senke.Lay D}
    {memory : Mem} {reads writes : W → Prop} {address : Nat} {ty : Ty} {value : Wert D ty}
    (writeReads : ∀ byte, writes byte → reads byte)
    (bound : address + 8 * Senke.valueWords ty < 2 ^ 64)
    (covered : ∀ byte : W, address ≤ byte.toNat → byte.toNat < address + 8 * Senke.valueWords ty → reads byte)
    (typed : Senke.ValueAt L memory (BitVec.ofNat 64 address) 0 ty value) :
    Senke.ValueAt L (maskMemory reads writes memory) (BitVec.ofNat 64 address) 0 ty value := by
  have agree := (maskMemory_agreement reads writes memory writeReads).1
  exact Senke.ValueAt.congr_read_bytes bound (fun byte first last => agree.1 byte (covered byte first last)) typed

theorem frame_word_agrees {before after : Mem} {fp : W} {K index : Nat}
    (frame : FrameOK before fp K) (fits : index < K)
    (same : ∀ byte, inSlots fp 0 K byte → after.b byte = before.b byte ∧ after.rd byte = before.rd byte) :
    after.rd64 (slot fp (BitVec.ofNat 64 index)) = before.rd64 (slot fp (BitVec.ofNat 64 index)) := by
  have word (offset : Nat) (inside : offset < 8) := same _ (frame_slot_byte frame fits inside)
  simp only [Mem.rd64, Mem.all_congr (fun offset inside => (word offset inside).2),
    Mem.le_congr (fun offset inside => (word offset inside).1)]

/-- Every request of a branch instruction reads either its own code or
    the checked condition slot. -/
theorem branch_memory_scope [Kern] {D : Deklaration} {L : Senke.Lay D} {Γ : Ctx}
    {memory after : Mem} {fp pc : W} {size base reserved : Nat} {env : Env D Γ}
    {jump : Int} {word : W} {control : Res T} {reads : W → Prop}
    (frameReads : ∀ byte, inSlots fp 0 size byte → reads byte)
    (codeReads : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 → reads byte)
    (room : base < size)
    (pre : Senke.PreS L memory pc fp size base [Senke.ci 19 base jump 0] env reserved)
    (read : memory.rd64 (slot fp (BitVec.ofNat 64 base)) = some word)
    (prefixRun : RunP (step ⟨pc, fp⟩) memory control after) :
    HostFreeControl reads (inSlots fp 0 size) control := by
  let restricted := maskMemory reads (inSlots fp 0 size) memory
  have masks := maskMemory_agreement reads (inSlots fp 0 size) memory frameReads
  have ready := expression_pre_mask frameReads codeReads (Nat.le_of_lt room) pre
  have wordRead : restricted.rd64 (slot fp (BitVec.ofNat 64 base)) = some word := by
    rw [frame_word_agrees pre.frame room (fun byte inside => masks.1.1 byte (frameReads byte inside))]
    exact read
  have code := ready.code 0 (by simp)
  simp only [Senke.ci, II.o, List.getElem_cons_zero, Nat.mul_zero, BitVec.add_zero] at code
  have address : sx (II.f (base : Int)) = BitVec.ofNat 64 base := by
    have bound := pre.small
    exact Senke.sx_nat (by omega)
  have branch := RunM.branch (entry := ⟨pc, fp⟩) (word := word) code (by rwa [address])
  obtain ⟨_, _, _, _, covers⟩ := StarM.replay_on (.next branch (.refl _ _)) masks.2.1 masks.2.2 masks.1
  have confined := covers (StarM.refl _ _) (by decide) prefixRun
  cases control with
  | next | fault | unk => exact confined
  | ask operation continuation =>
    refine ⟨?_, confined.2⟩
    intro request system
    rw [system] at confined
    cases confined.1

/-- A complete value stored in a private frame depends only on that
    frame's readable bytes. -/
theorem frame_value_agrees {D : Deklaration} {L : Senke.Lay D} {before after : Mem} {fp : W}
    {K base : Nat} {ty : Ty} {value : Wert D ty} (frame : FrameOK before fp K)
    (fits : base + Senke.valueWords ty ≤ K)
    (same : ∀ byte, inSlots fp 0 K byte → after.b byte = before.b byte ∧ after.rd byte = before.rd byte)
    (stored : Senke.ValueAt L before fp base ty value) :
    Senke.ValueAt L after fp base ty value := by
  refine ⟨stored.1, fun index present => ?_⟩
  have width : index < Senke.valueWords ty := by simpa only [Senke.encodeWords_length] using present
  rw [frame_word_agrees frame (by omega : base + index < K) same]
  exact stored.2 index present

/-- A physical read region containing the chosen carriers
    preserves their complete value representations in the proof memory. -/
theorem expression_world_mask [Kern] {D : Deklaration} {L : Senke.Lay D} {memory : Mem}
    {reads writes : W → Prop} {world : World D} {carriers : D.Tab ⊕ D.Glob → Prop}
    (writeReads : ∀ byte, writes byte → reads byte) (layout : Senke.LayIn L)
    (authorized : ∀ cell : Senke.Zelle D, cell.da L →
      carriers cell.carrier →
      ∀ byte : W, cell.adr L ≤ byte.toNat → byte.toNat < cell.adr L + cell.bytes → reads byte)
    (values : Senke.WorldOnAt memory L world carriers) :
    Senke.WorldOnAt (maskMemory reads writes memory) L world carriers := by
  refine ⟨?_, ?_⟩
  · intro table access field index valid
    have inside := (layout.1 table field index valid).2.trans_lt layout.2.2
    exact expression_mask_value writeReads (inside.trans (by decide))
      (authorized (.elem table field index) valid access) (values.table table access field index valid)
  · intro global access
    have inside := (layout.2.1 global).2.trans_lt layout.2.2
    exact expression_mask_value writeReads (inside.trans (by decide))
      (authorized (.glob global) trivial access) (values.global global access)

/-- Every successful production expression lowering has an exact
    host-free reference. Any actual memory prefix reaches the same
    typed result when complete and cannot ask the host while incomplete. -/
theorem lowE_frameMemory [kernel : Kern] {D : Deklaration} {L : Senke.Lay D} {Λ : List (Res D)}
    {Γ : Ctx} {τ : Ty} {memory : Mem} {pc fp : W} {K d reserved top : Nat}
    {code : List II} {world initial : World D} {env : Env D Γ} {currentOld : Bool}
    (reads : W → Prop) (frameReads : ∀ byte, inSlots fp 0 K byte → reads byte)
    (codeReads : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * code.length → reads byte)
    (expression : Expr D Γ Λ τ)
    (lowered : Senke.lowE (reserved := reserved) (currentOld := currentOld) L expression d = some (code, top))
    (fits : top ≤ K)
    (pre : Senke.PreS L memory pc fp K d code env reserved)
    (valueMemory : Senke.WorldOnAt memory L world (· ∈ expression.orte))
    (worldReads : ∀ cell : Senke.Zelle D, cell.da L →
      cell.carrier ∈ expression.orte →
      ∀ byte : W, cell.adr L ≤ byte.toNat → byte.toNat < cell.adr L + cell.bytes → reads byte)
    (layout : Senke.LayIn L)
    (separated : fp.toNat + 8 * K ≤ L.lo) (entry : currentOld = true → initial = world) :
    let start : T := ⟨pc, fp⟩
    let target : T := ⟨pc + BitVec.ofNat 64 (16 * code.length), fp⟩
    let restricted := maskMemory reads (inSlots fp 0 K) memory
    ∃ count finish, @IRReference kernel.withoutSyscalls count start restricted target finish ∧
      ∀ {taken : Nat} {pointer : T} {actual : Mem},
        StarM taken start memory pointer actual → taken ≤ count →
        (taken = count → pointer = target ∧ Agree fp d K memory actual ∧
          Senke.ValueAt L actual fp d τ (eval initial expression world env)) ∧
        (taken < count → ∀ {control : Res T} {atControl : Mem},
          RunP (step pointer) actual control atControl → HostFreeControl reads (inSlots fp 0 K) control) := by
  intro start target restricted
  letI : Kern := kernel.withoutSyscalls
  have destination := Senke.lowE_top expression d code top lowered
  have masked := expression_pre_mask frameReads codeReads (by omega : d ≤ K) pre
  have scope : Senke.Pre L restricted pc fp K d code env
      (fun m => Senke.WorldOnAt m L world (· ∈ expression.orte)) reserved :=
    ⟨masked.ctx, masked.small, masked.frame, masked.code, masked.far, masked.env,
      expression_world_mask frameReads layout worldReads valueMemory, Senke.worldOnAt_stab layout separated⟩
  obtain ⟨finish, executed, preservedWords, value⟩ :=
    Senke.lowE_ok_scoped (same := entry) initial world (fun _ h => h) layout
      expression (fun _ reads => reads) d code top lowered fits restricted pc env scope
  obtain ⟨count, reference⟩ := IRReference.of_star executed
  obtain ⟨agree, readable, writable⟩ :=
    maskMemory_agreement reads (inSlots fp 0 K) memory frameReads
  refine ⟨count, finish, reference, ?_⟩
  intro taken pointer actual ran within
  obtain ⟨completed, remaining⟩ := IRReference.scoped_prefix (kernel := kernel) reference agree readable writable ran within
  refine ⟨?_, remaining⟩
  · intro exactCount
    obtain ⟨rfl, memoryEq, unwritten⟩ := completed exactCount
    obtain ⟨rdActual, wrActual⟩ := StarM.permissions ran
    refine ⟨rfl, ⟨rdActual, wrActual, ?_⟩, ?_⟩
    · intro byte outside
      by_cases inFrame : inSlots fp 0 K byte
      · have covered := frameReads byte inFrame
        exact (memoryEq.1 byte covered).1.symm.trans
          ((preservedWords.b byte outside).trans (agree.1 byte covered).1)
      · exact (unwritten byte inFrame).1
    · refine ⟨value.1, ?_⟩
      intro index inside
      let address := slot fp (BitVec.ofNat 64 (d + index))
      have loaded := value.2 index inside
      have valid := Senke.rd64_some_all loaded
      have same (offset : Nat) (inWord : offset < 8) :=
        memoryEq.1 (address + BitVec.ofNat 64 offset)
          (readable _ (by rw [← preservedWords.rd]; exact Mem.all_spec valid inWord))
      change actual.rd64 address = _
      unfold Mem.rd64 at loaded ⊢
      rwa [Mem.all_congr (fun offset h => (same offset h).2.symm),
        Mem.le_congr (fun offset h => (same offset h).1.symm)]

/-- A body can advance its source binding at the exact completed IR
    boundary. Prefixes inside the bound expression supply the same
    footprint obligation for every typed expression. -/
theorem _root_.Gabbro.Stage0.Senke.BildLauf.BodyFrame.bind_reference [kernel : Kern] {D : Deklaration} {B : BodyFrame D}
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)} {τ : Ty} {bound : Expr D Γ Λ τ}
    {rest : Endblock D (vertragVon D B.f) l (τ :: Γ) Λ}
    {pc : W} {memory : Mem} {σ : World D} {env : Env D Γ} {code : List II} {top : Nat}
    (geometry : Senke.WIn B.L B.fp B.Ks B.K) (resultOffset : B.lo = (Senke.functionFrame B.P B.f).internalResult)
    (atStart : B.RandIR (.bind bound rest) pc memory σ env)
    (lowered : Senke.lowE (reserved := B.reserved) B.L bound (Senke.frei Γ B.reserved) = some (code, top))
    (reads : W → Prop) (frameReads : ∀ byte, inSlots B.fp 0 B.Ks byte → reads byte)
    (codeReads : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * code.length → reads byte)
    (worldReads : ∀ cell : Senke.Zelle D, cell.da B.L →
      cell.carrier ∈ bound.orte →
      ∀ byte : W, cell.adr B.L ≤ byte.toNat → byte.toNat < cell.adr B.L + cell.bytes → reads byte) :
    let target := pc + BitVec.ofNat 64 (16 * code.length)
    let observed := σ.lese Λ bound.orte
    ∃ count, ∀ {solo : Solo},
      ScopedSoloLauf ⟨pc, B.fp⟩ memory solo →
      HostFreeControl reads (inSlots B.fp 0 B.Ks) solo.r ∨
      ∃ boundary : Mem, StarM count ⟨pc, B.fp⟩ memory ⟨target, B.fp⟩ boundary ∧
        ScopedSoloLauf ⟨target, B.fp⟩ boundary solo ∧
        Senke.AgreeW B.L B.fp B.lo B.K memory boundary ∧
        B.RandIR rest target boundary observed (.cons (eval observed bound observed env) env) := by
  intro target observed
  have original := atStart
  obtain ⟨all, largest, compiled, room, _, pre, _, _, _, stored, _, _⟩ := atStart
  simp only [Senke.lowEnd, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at compiled
  obtain ⟨⟨ce, te⟩, expression, ⟨tail, tailTop⟩, body, merged⟩ := compiled
  rw [lowered] at expression
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj expression)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj merged
  have floor := geometry.lo
  have fits := geometry.ks
  have evaluated := Senke.PreS.welt pre.left fits stored geometry.lay (by omega)
  have ready : Senke.PreS B.L memory pc B.fp B.Ks (Senke.frei Γ B.reserved) code env B.reserved :=
    ⟨evaluated.ctx, evaluated.small, evaluated.frame, evaluated.code, evaluated.far, evaluated.env,
      trivial, Senke.wstab_true _ _⟩
  have observedMemory : Senke.WorldOnAt memory B.L observed (· ∈ bound.orte) :=
    ⟨fun t _ f k valid => stored.1 t f k valid, fun g _ => stored.2.1 g⟩
  obtain ⟨count, _, _, prefixCorrect⟩ :=
    lowE_frameMemory (world := observed) (initial := observed) reads frameReads codeReads bound lowered
      (by omega) ready
      observedMemory worldReads geometry.lay (by omega) (fun _ => rfl)
  refine ⟨count, ?_⟩
  intro solo actual
  exact ScopedSoloLauf.split_after (fun _ => trivial) (fun ran => by
    obtain ⟨pointer, writes, value⟩ := (prefixCorrect ran (Nat.le_refl _)).1 rfl
    exact ⟨pointer, BodyFrame.finishBind geometry resultOffset original lowered writes value⟩)
    (fun ran inside part => (prefixCorrect ran inside.le).2 inside part) actual

/-- A real private prefix either still evaluates the condition or has
    reached the exact selected block, with its remaining IR suffix. -/
theorem _root_.Gabbro.Stage0.Senke.BildLauf.BodyFrame.ite_reference [kernel : Kern] {D : Deklaration}
    {B : BodyFrame D} {l : Bool} {Γ : Ctx} {Λ Λ' Λ'' : List (Res D)}
    {condition : Expr D Γ Λ .bool} {yes no : Block D (vertragVon D B.f) l Γ Λ Λ'}
    {rest : Block D (vertragVon D B.f) l Γ Λ' Λ''}
    {pc : W} {memory : Mem} {world : World D} {env : Env D Γ} {code : List II} {top : Nat} {take : Bool}
    (geometry : Senke.WIn B.L B.fp B.Ks B.K) (resultOffset : B.lo = (Senke.functionFrame B.P B.f).internalResult)
    (atStart : B.RandBIR (.cons (.ite condition yes no) rest) pc memory world env)
    (lowered : Senke.lowE (reserved := B.reserved) B.L condition (Senke.frei Γ B.reserved) = some (code, top))
    (reads : W → Prop) (frameReads : ∀ byte, inSlots B.fp 0 B.Ks byte → reads byte)
    (text : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * (code.length + 1) → reads byte)
    (worldReads : ∀ cell : Senke.Zelle D, cell.da B.L → cell.carrier ∈ condition.orte →
      ∀ byte : W, cell.adr B.L ≤ byte.toNat → byte.toNat < cell.adr B.L + cell.bytes → reads byte)
    (selected : let read := world.lese Λ condition.orte; wahr? (eval read condition read env) = take) :
    ∀ {solo : Solo}, ScopedSoloLauf ⟨pc, B.fp⟩ memory solo →
      HostFreeControl reads (inSlots B.fp 0 B.Ks) solo.r ∨
      ∃ n1 n2 target finish, ScopedSoloLauf ⟨target, B.fp⟩ finish solo ∧
        ((B.suffix n1).suffix n2).RandBIR (if take then yes else no) target finish
          (world.lese Λ condition.orte) env := by
  obtain ⟨n1, statement⟩ := BodyFrame.randBIR_stmt atStart
  have saved := statement
  obtain ⟨c, topAll, loweredAll, room, _, pre, _, _, _, stored, _, _⟩ := statement
  simp only [Senke.lowS, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at loweredAll
  obtain ⟨⟨cc, tc⟩, conditionCode, ⟨ce, te⟩, _, ⟨ct, tt⟩, _, combined⟩ := loweredAll
  change Senke.lowE (reserved := B.reserved) B.L condition (Senke.frei Γ B.reserved) = some (cc, tc) at conditionCode
  rw [lowered] at conditionCode
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj conditionCode)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj combined
  have q : Senke.PreS B.L memory pc B.fp B.K (Senke.frei Γ B.reserved)
      (code ++ ([Senke.ci 19 (Senke.frei Γ B.reserved) (16 * (ct.length + 2)) 0] ++
        (ct ++ ([Senke.ci 18 (16 * (ce.length + 1)) 0 0] ++ ce)))) env B.reserved := by
    simpa only [BodyFrame.suffix, List.append_assoc, Int.natCast_add, Int.ofNat_one] using pre
  have worldFloor := geometry.lo
  have frameFits := geometry.ks
  have loweredTop := Senke.lowE_top condition (Senke.frei Γ B.reserved) code top lowered
  change _ + B.cap ≤ B.Ks at room
  have wordRoom : Senke.frei Γ B.reserved < B.Ks := by omega
  have evaluated := Senke.PreS.welt q.left frameFits stored geometry.lay (by omega)
  have ready : Senke.PreS B.L memory pc B.fp B.Ks (Senke.frei Γ B.reserved) code env B.reserved :=
    ⟨evaluated.ctx, evaluated.small, evaluated.frame, evaluated.code, evaluated.far, evaluated.env,
      trivial, Senke.wstab_true _ _⟩
  let read := world.lese Λ condition.orte
  have observed : Senke.WorldOnAt memory B.L read (· ∈ condition.orte) :=
    ⟨fun t _ f k valid => stored.1 t f k valid, fun g _ => stored.2.1 g⟩
  obtain ⟨count, _, _, progress⟩ :=
    lowE_frameMemory (world := read) (initial := read) reads frameReads
      (fun byte low high => text byte low (by omega)) condition lowered (by omega) ready
      observed worldReads geometry.lay (by omega) (fun _ => rfl)
  let entry : T := ⟨pc, B.fp⟩
  let branchPc := pc + BitVec.ofNat 64 (16 * code.length)
  have address : branchPc.toNat = pc.toNat + 16 * code.length := by
    have fits := q.far.1
    simp only [List.length_append, List.length_cons, List.length_nil] at fits
    have noWrap : pc.toNat + 16 * code.length < 2 ^ 64 := by omega
    simp only [branchPc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * code.length < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt noWrap]
  have branchAt {pointer : T} {m : Mem} (executed : StarM count entry memory pointer m) :
      pointer = ⟨branchPc, B.fp⟩ ∧
      ∃ n target, RunM (step ⟨branchPc, B.fp⟩) m ⟨target, B.fp⟩ m ∧
        ((B.suffix n1).suffix n).RandBIR (if take then yes else no) target m read env ∧
        ∃ jump word, Senke.PreS B.L m branchPc B.fp B.Ks (Senke.frei Γ B.reserved)
          [Senke.ci 19 (Senke.frei Γ B.reserved) jump 0] env B.reserved ∧
          m.rd64 (slot B.fp (BitVec.ofNat 64 (Senke.frei Γ B.reserved))) = some word := by
    obtain ⟨pointerAt, kept, value⟩ := (progress executed (Nat.le_refl _)).1 rfl
    exact ⟨pointerAt, BodyFrame.randSIR_ite_checked (B := B.suffix n1) geometry resultOffset saved lowered kept value selected⟩
  intro solo ran
  have completed {pointer : T} {m : Mem} (executed : StarM (count + 1) entry memory pointer m) :
      ∃ n target, pointer = ⟨target, B.fp⟩ ∧
        ((B.suffix n1).suffix n).RandBIR (if take then yes else no) target m read env := by
    obtain ⟨middle, atBranch, initial, last⟩ := executed.cut count (by omega)
    obtain ⟨rfl, n, target, expected, exactBranch, _⟩ := branchAt initial
    rw [show count + 1 - count = 1 by omega] at last
    cases last with
    | next actual endOfStep =>
      cases endOfStep
      obtain ⟨rfl, rfl⟩ := expected.det actual.run
      exact ⟨n, target, rfl, exactBranch⟩
  have unfinished {used : Nat} {pointer : T} {m after : Mem} {control : Res T}
      (executed : StarM used entry memory pointer m) (inside : used < count + 1)
      (prefixRun : RunP (step pointer) m control after) : HostFreeControl reads (inSlots B.fp 0 B.Ks) control := by
    by_cases earlier : used < count
    · exact (progress executed (Nat.le_of_lt earlier)).2 earlier prefixRun
    · have atCount : used = count := by omega
      subst used
      obtain ⟨rfl, _, _, _, _, jump, word, preBranch, raw⟩ := branchAt executed
      exact branch_memory_scope frameReads (fun byte low high => text byte (by omega) (by omega))
        wordRoom preBranch raw prefixRun
  rcases ran.cut_after (fun _ => trivial) completed unfinished with pending | ⟨_, finish, _, suffix, n, target, rfl, branch⟩
  · exact .inl pending
  · exact .inr ⟨n1, n, target, finish, suffix, branch⟩

/-- An admitted binding either authorizes the current request in the
    registered region or has reached its exact continuation boundary. -/
theorem _root_.Gabbro.Stage0.Senke.BildMehr.MTRel.bind_scope [Kern]
    {D : Deklaration} {P : Programm D} {O : Orakel D} {passes : Nat} {L : Senke.Lay D}
    {program : PCfg} {source : FadenMaschine D} {snapshots : Nat → Option Solo}
    {positions : Nat → MLage D} {committed : Mem}
    (related : MTRel P O passes L program source snapshots positions committed)
    {thread : Nat} {solo : Solo} (active : snapshots thread = some solo)
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)} {τ : Ty} {bound : Expr D Γ Λ τ}
    {rest : Endblock D (vertragVon D (positions thread).B.f) l (τ :: Γ) Λ}
    {world : World D} {env : Env D Γ} {code : List II} {top : Nat}
    (boundary : let x := positions thread
      Rand x.B x.thr x.stapel x.rho x.s0 x.Agl (.bind bound rest) x.pc x.mb x.M world env)
    (lowered : let B := (positions thread).B
      Senke.lowE (reserved := B.reserved) B.L bound (Senke.frei Γ B.reserved) = some (code, top))
    (frameWrites : ∀ byte, inSlots (positions thread).B.fp 0 (positions thread).B.Ks byte → solo.Wr byte)
    (codeReads : ∀ byte, (positions thread).pc.toNat ≤ byte.toNat →
      byte.toNat < (positions thread).pc.toNat + 16 * code.length → solo.F byte)
    (worldReads : ∀ cell : Senke.Zelle D, cell.da (positions thread).B.L → cell.carrier ∈ bound.orte →
      ∀ byte : W, cell.adr (positions thread).B.L ≤ byte.toNat →
        byte.toNat < cell.adr (positions thread).B.L + cell.bytes → solo.F byte) :
    let x := positions thread
    let target := x.pc + BitVec.ofNat 64 (16 * code.length)
    let observed := world.lese Λ bound.orte
    ImFuss solo ∨ ∃ count finished sourceAfter,
      StarM count x.start x.mb ⟨target, x.B.fp⟩ finished ∧
      ScopedSoloLauf ⟨target, x.B.fp⟩ finished solo ∧
      Senke.AgreeW x.B.L x.B.fp x.B.lo x.B.K x.mb finished ∧
      RufLaufG x.B.P x.B.O x.B.passes x.thr x.M sourceAfter ∧
      Rand x.B x.thr x.stapel x.rho x.s0 x.Agl rest target finished sourceAfter
        observed (.cons (eval observed bound observed env) env) := by
  intro x target observed
  rcases related.solo thread solo active with path | ⟨_, _, _, _, scope, _⟩
  swap
  · left
    intro request resume control
    have here := scope.current
    rw [control] at here
    exact here.2
  have position := related.lage thread solo active
  have frameReads byte inFrame := related.mem.wrF thread solo active byte (frameWrites byte inFrame)
  obtain ⟨count, progress⟩ := BodyFrame.bind_reference position.geometry position.resultOffset
    boundary.1 lowered solo.F frameReads codeReads worldReads
  rcases progress path with inside | ⟨finished, ran, tail, agrees, rest⟩
  · left
    intro request resume control
    rw [control] at inside
    exact ⟨inside.2.1, fun writes byte touched => frameWrites byte (inside.2.2 writes byte touched)⟩
  · obtain ⟨sourceAfter, executed, sourceBoundary⟩ :=
      randG_bind (P := x.B.P) (O := x.B.O) (passes := x.B.passes) boundary.2
    exact .inr ⟨count, finished, sourceAfter, ran, tail, agrees, executed, rest, sourceBoundary⟩

end Gabbro.Stage0
