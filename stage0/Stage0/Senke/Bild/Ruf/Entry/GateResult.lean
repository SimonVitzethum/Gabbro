module

public import Stage0.Senke.Bild.Ruf.Entry.Control
import Stage0.Senke.Anweisung.Bindung.Answer
import Stage0.Senke.Bild.Ruf.ExpressionMemory
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

variable [kernel : Kern]

/-- The actual TSO result store starts a scoped reference through the
    emitted decoder. Its endpoint stores the source value, including
    any normalization of the raw host word. -/
theorem image_scalar_result_after_store {D : Deklaration} {L : Lay D} {O : Orakel D}
    {before : Cfg imageTSO (Res T)} {memory : imageTSO.St} {thread : Nat}
    {word pc fp : W} {base size reserved : Nat} {reply : Ans}
    {routine : D.Ax} {τ : Ty} {typed : D.aerg routine = some τ}
    {value : ErgVal D (D.aerg routine)} {Γ : Ctx} {env : Env D Γ} {code : List II}
    {reads : W → Prop}
    (running : before.ths[thread]? =
      some (some (wr64 (slot fp (BitVec.ofNat 64 base)) word ⟨pc, fp⟩)))
    (answered : imageTSO.ans before.ms thread (.wr (slot fp (BitVec.ofNat 64 base)) word) reply memory)
    (checking : chkC (some τ) base = some code)
    (frameReads : ∀ byte, inSlots fp 0 size byte → reads byte)
    (codeReads : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * code.length → reads byte)
    (pre : PreS L (before.ms.1.view thread) pc fp size base code env reserved)
    (room : base + 10 ≤ size)
    (decoded : einpassenErg O.zeiger (D.aerg routine) word.toInt = some value)
    (valid : ∀ n, τ = .ref n → 0 ≤ word.toInt →
      ValueValid L (.ref n) (Val.vonZelle word.toInt.toNat)) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (.next ⟨pc, fp⟩))⟩
    let target : T := ⟨pc + BitVec.ofNat 64 (16 * code.length), fp⟩
    let writes := inSlots fp 0 size
    ProcessStep imageTSO actI before [] after ∧
      ∃ finished, Nonempty (ScopedIRContinuation reads writes target finished (.next ⟨pc, fp⟩)
        (after.ms.1.view thread)) ∧
        Agree fp base size (maskMemory reads writes (after.ms.1.view thread)) finished ∧
        ValueAt L finished fp base τ (ergWert typed value) := by
  intro after target writes
  have writable : Mem.all before.ms.1.m.wr (slot fp (BitVec.ofNat 64 base)) 8 = true := by
    rw [← foldl_wr (before.ms.1.buf thread) before.ms.1.m]
    exact pre.frame.wr base (by omega)
  have store := answered.1
  rcases tso_store_updates_view (layout := L0) store with ⟨refused, _⟩ | ⟨accepted, view, _⟩
  · rcases store with ⟨denied, _, _⟩ | ⟨_, accepted, _⟩
    · rw [writable] at denied
      cases denied
    · rw [refused] at accepted
      cases accepted
  · let reference := maskMemory reads writes (memory.1.view thread)
    let address := slot fp (BitVec.ofNat 64 base)
    have afterStore : PreS L (memory.1.view thread) pc fp size base code env reserved := by
      rw [view]
      have written := agree_write (m := before.ms.1.view thread) pre.frame.room
        (lo := base) (j := base) (Nat.le_refl _) (by omega) word.toNat
      have preserved := Pre.next (a := []) (b := code) pre written (Nat.le_refl _) (by omega)
      have samePC : pc + BitVec.ofNat 64 (16 * ([] : List II).length) = pc := BitVec.add_zero pc
      rw [samePC] at preserved
      exact preserved
    have restricted : PreS L reference pc fp size base code env reserved :=
      expression_pre_mask frameReads codeReads (by omega) afterStore
    have readPerm : Mem.all reference.rd address 8 = true := restricted.frame.rd base (by omega)
    have mask := maskMemory_agreement reads writes (memory.1.view thread) frameReads
    have byteAgreement (i : Nat) (inside : i < 8) :
        reference.b (address + BitVec.ofNat 64 i) = (memory.1.view thread).b (address + BitVec.ofNat 64 i) ∧
        reference.rd (address + BitVec.ofNat 64 i) = (memory.1.view thread).rd (address + BitVec.ofNat 64 i) :=
      mask.1.1 _ (mask.2.1 _ (Beweis.all_spec readPerm inside))
    have readSame : reference.rd64 address = (memory.1.view thread).rd64 address := by
      simp only [Mem.rd64, Mem.all_congr (fun i inside => (byteAgreement i inside).2),
        Mem.le_congr (fun i inside => (byteAgreement i inside).1)]
    have raw : reference.rd64 address = some word := by
      rw [readSame, view]
      exact rd64_write_same (pre.frame.rd base (by omega))
    have check := @chkAnswer_ok kernel.withoutSyscalls D L _ τ typed base reserved code
      O.zeiger checking _ pc fp size Γ env word restricted room raw valid
    rw [decoded] at check
    obtain ⟨finished, checkWord, ran, frame, stored, enc⟩ := check
    obtain ⟨count, completes⟩ := @IRReference.of_star kernel.withoutSyscalls _ _ _ _ ran
    rw [accepted] at answered
    exact ⟨.ask running rfl rfl answered rfl, finished,
      ⟨ScopedIRContinuation.of_mask frameReads (.next _) ⟨count, completes⟩⟩, frame,
      ValueAt.of_enc (chkC_width checking) stored enc⟩

/-- A Boolean gate reply reserves the exact private result suffix from
    the raw store through the normalized lexical binding. -/
theorem image_boolean_result_slot {D : Deklaration} {L : Lay D}
    {s : Solo} {word pc fp : W} {base size reserved : Nat}
    {Γ : Ctx} {env : Env D Γ} {code : List II}
    (running : s.r = wr64 (slot fp (BitVec.ofNat 64 base)) word ⟨pc, fp⟩)
    (checking : chkC (some .bool) base = some code)
    (pre : PreS L s.m pc fp size base code env reserved)
    (room : base + 2 ≤ size)
    (frameReads : ∀ byte, inSlots fp 0 size byte → s.F byte)
    (frameWrites : ∀ byte, inSlots fp 0 size byte → s.Wr byte)
    (codeReads : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * code.length → s.F byte) :
    let target : T := ⟨pc + BitVec.ofNat 64 (16 * code.length), fp⟩
    ∃ finish, SlotLauf target finish s ∧ Agree fp base size s.m finish ∧
      ValueAt L finish fp base .bool (decide (word.toInt ≠ 0)) := by
  intro target
  let address := slot fp (BitVec.ofNat 64 base)
  let stored := Mem.write s.m address 8 word.toNat
  let writes := inSlots fp 0 size
  obtain ⟨writeWord, readWord, written⟩ := wr_slot pre.frame (d := base) (by omega) word
  have prepared := Pre.next (a := []) (b := code) pre written (Nat.le_refl _) (by omega)
  have samePC : pc + BitVec.ofNat 64 (16 * ([] : List II).length) = pc := BitVec.add_zero pc
  rw [samePC] at prepared
  let reference := maskMemory s.F writes stored
  have restricted : PreS L reference pc fp size base code env reserved :=
    expression_pre_mask frameReads codeReads (by omega) prepared
  have mask := maskMemory_agreement s.F writes stored frameReads
  have raw : reference.rd64 address = some word := by
    rw [frame_word_agrees prepared.frame (index := base) (by omega) (fun byte inside => mask.1.1 byte (frameReads byte inside))]
    exact readWord
  simp only [chkC, Option.some.injEq] at checking
  subst code
  obtain ⟨referenceFinish, value, decoder, changed, readResult, encoded⟩ := boolC_memory restricted room raw
  obtain ⟨finish, replay, agreement, quiet, coverage⟩ := StarM.replay_on decoder mask.2.1 mask.2.2 mask.1
  have path : ScopedStarM (MemoryScopedControl s.F s.Wr) 4 ⟨pc, fp⟩ stored target finish := by
    apply StarM.to_scoped replay
    intro taken pointer memory current control already inside partialRun
    have allowed := coverage already inside partialRun
    cases control with
    | next => trivial
    | ask => exact ⟨allowed.1, allowed.2.1, fun write byte hit => frameWrites byte (allowed.2.2 write byte hit)⟩
    | fault | unk => exact allowed
  have privateStore : MemoryScopedControl s.F s.Wr s.r := by
    rw [running]
    have atWord (byte : W) (covered : fenster address byte) : inSlots fp 0 size byte := by
      rw [← sub_add_ofNat address byte]
      exact frame_slot_byte pre.frame (by omega) covered
    exact ⟨rfl, fun byte hit => frameReads byte (atWord byte hit),
      fun _ byte hit => frameWrites byte (atWord byte hit)⟩
  have first : ScopedRunP (MemoryScopedControl s.F s.Wr) s.r s.m (.next ⟨pc, fp⟩) stored := by
    rw [running] at privateStore ⊢
    refine .ask (answer := some (0, 0)) (middle := stored) privateStore ?_ (.refl _ _)
    simp only [memAns, writeWord]
    rfl
  have keeps : Agree fp base size stored finish := by
    obtain ⟨readMap, writeMap⟩ := StarM.permissions replay
    refine ⟨readMap, writeMap, ?_⟩
    intro byte outside
    by_cases inside : writes byte
    · have clear := frameReads byte inside
      exact (agreement.1 byte clear).1.symm.trans ((changed.b byte outside).trans (mask.1.1 byte clear).1)
    · exact (quiet byte inside).1
  have finalFrame := restricted.frame.agree changed
  have normalized := ValueAt.of_enc (by decide : valueWords .bool = 1) readResult encoded
  have represented := frame_value_agrees finalFrame (by simpa only [show valueWords .bool = 1 from rfl] using
      (show base + 1 ≤ size by omega))
    (fun byte inside => ⟨(agreement.1 byte (frameReads byte inside)).1.symm,
      (agreement.1 byte (frameReads byte inside)).2.symm⟩) normalized
  exact ⟨finish, .inr ⟨running.symm ▸ blind_wr64 _ _ _, 4, _, stored, first, path⟩,
    written.trans keeps, represented⟩

end Gabbro.Stage0
