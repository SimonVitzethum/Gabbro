module

public import Stage0.Senke.Bild.Ruf.Entry.Control
import Stage0.Senke.Bild.Ruf.Entry.Commit
import Stage0.Senke.Anweisung.Bindung.Answer
import Stage0.Senke.Bild.Ruf.ExpressionMemory
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach
open Gabbro.Grammatik.Parser.UebersetzeAllg

variable [kernel : Kern]

/-- A gate that keeps the stack and text leaves its installed decoder
    ready in the actual issuing thread's memory view. -/
theorem ImageRegisteredBody.scalar_decoder_view {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
    {O : Orakel (declOf output.compiled.unit)} {history ir state thread control}
    (body : ImageRegisteredBody output E O history ir state thread control)
    {after : Cfg imageTSO (Res T)} {L : Lay (declOf output.compiled.unit).mitRuhe}
    {pc fp : W} {base size reserved : Nat} {Γ : Ctx} {env : Env (declOf output.compiled.unit).mitRuhe Γ}
    {code : List II}
    (frameScope : ∀ byte, inSlots fp 0 size byte → body.snapshot.F byte ∧ ¬ InWelt output.image.Y byte)
    (textScope : ∀ byte : W, byte.toNat < output.image.fp0 → body.snapshot.F byte)
    (installed : pc.toNat + 16 * code.length ≤ output.image.fp0)
    (frame : KernW output.image.Y (ir.ms.1.view thread) (after.ms.1.view thread))
    (pre : PreS L body.snapshot.m pc fp size base code env reserved) (room : base ≤ size) :
    PreS L (after.ms.1.view thread) pc fp size base code env reserved := by
  let reads : W → Prop := fun byte => inSlots fp 0 size byte ∨
    (pc.toNat ≤ byte.toNat ∧ byte.toNat < pc.toNat + 16 * code.length)
  have scope (byte : W) (read : reads byte) : body.snapshot.F byte ∧ ¬ InWelt output.image.Y byte := by
    rcases read with inFrame | ⟨_, inText⟩
    · exact frameScope byte inFrame
    · have inside := inText.trans_le installed
      have worldAbove := output.stackReservation_bounds.1
      exact ⟨textScope byte inside, fun worldByte => by have := worldByte.1; omega⟩
  have same (byte : W) (read : reads byte) : GleichAt (after.ms.1.view thread) body.snapshot.m byte := by
    obtain ⟨inScope, outsideWorld⟩ := scope byte read
    have available := (body.indices thread body.snapshot body.present).2.read byte inScope
    have before := mergedView_accessible_at ir.ms.1 (Faeden.imageRuntimeFootprint output E state.m) thread byte
      (fun i store pending address inside => (body.partition.1 i store pending address inside).1) available
    have solo := body.related.mem.gleich thread body.snapshot body.present byte inScope
    exact (show GleichAt (after.ms.1.view thread) (ir.ms.1.view thread) byte from
      ⟨frame.2.2 byte outsideWorld, congrFun frame.1 byte, congrFun frame.2.1 byte⟩).trans
        (before.symm.trans solo)
  have agreement : MaskedAgreement reads (inSlots fp 0 size) (after.ms.1.view thread) body.snapshot.m :=
    ⟨fun byte hit => ⟨(same byte hit).1, (same byte hit).2.1⟩,
      fun byte hit => (same byte (.inl hit)).2.2⟩
  exact expression_pre_agreement (fun _ hit => Or.inl hit) (fun _ lo hi => Or.inr ⟨lo, hi⟩) room agreement pre

/-- The actual TSO result store preserves the scoped decoder code and
    makes the exact raw word available to it. -/
theorem image_scalar_result_store {D : Deklaration} {L : Lay D}
    {before : Cfg imageTSO (Res T)} {memory : imageTSO.St} {thread : Nat}
    {word pc fp : W} {base size reserved : Nat} {reply : Ans}
    {Γ : Ctx} {env : Env D Γ} {code : List II} {reads : W → Prop}
    (running : before.ths[thread]? =
      some (some (wr64 (slot fp (BitVec.ofNat 64 base)) word ⟨pc, fp⟩)))
    (answered : imageTSO.ans before.ms thread (.wr (slot fp (BitVec.ofNat 64 base)) word) reply memory)
    (frameReads : ∀ byte, inSlots fp 0 size byte → reads byte)
    (codeReads : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * code.length → reads byte)
    (pre : PreS L (before.ms.1.view thread) pc fp size base code env reserved)
    (room : base < size) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (.next ⟨pc, fp⟩))⟩
    let reference := maskMemory reads (inSlots fp 0 size) (after.ms.1.view thread)
    ProcessStep imageTSO actI before [] after ∧ PreS L reference pc fp size base code env reserved ∧
      reference.rd64 (slot fp (BitVec.ofNat 64 base)) = some word := by
  intro after reference
  let writes := inSlots fp 0 size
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
  · let address := slot fp (BitVec.ofNat 64 base)
    have afterStore : PreS L (memory.1.view thread) pc fp size base code env reserved := by
      rw [view]
      have written := agree_write (m := before.ms.1.view thread) pre.frame.room
        (lo := base) (j := base) (Nat.le_refl _) (by omega) word.toNat
      have preserved := Pre.next (a := []) (b := code) pre written (Nat.le_refl _) (by omega)
      have samePC : pc + BitVec.ofNat 64 (16 * ([] : List II).length) = pc := BitVec.add_zero pc
      rw [samePC] at preserved
      exact preserved
    have restricted : PreS L reference pc fp size base code env reserved :=
      expression_pre_mask frameReads codeReads room.le afterStore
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
    rw [accepted] at answered
    exact ⟨.ask running rfl rfl answered rfl, restricted, raw⟩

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
  obtain ⟨store, restricted, raw⟩ :=
    image_scalar_result_store running answered frameReads codeReads pre (by omega)
  have check := @chkAnswer_ok kernel.withoutSyscalls D L _ τ typed base reserved code
    O.zeiger checking _ pc fp size Γ env word restricted room raw valid
  rw [decoded] at check
  obtain ⟨finished, checkWord, ran, frame, stored, enc⟩ := check
  obtain ⟨count, completes⟩ := @IRReference.of_star kernel.withoutSyscalls _ _ _ _ ran
  exact ⟨store, finished, ⟨ScopedIRContinuation.of_mask frameReads (.next _) ⟨count, completes⟩⟩,
    frame, ValueAt.of_enc (chkC_width checking) stored enc⟩

/-- The continuation after the host reply is already a scoped exit
    reference, including the initial write of the actual raw word. -/
theorem image_scalar_rejection_continuation {D : Deklaration} {L : Lay D}
    {actual : Mem} {word pc fp : W} {base size reserved : Nat}
    {e : Option Ty} {τ : Ty} (typed : e = some τ) {z : Int → Option D.Fn}
    {Γ : Ctx} {env : Env D Γ} {code : List II} {reads writes : W → Prop}
    (checking : chkC (some τ) base = some code)
    (within : ∀ byte, writes byte → reads byte)
    (frameWrites : ∀ byte, inSlots fp 0 size byte → writes byte)
    (codeReads : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * code.length → reads byte)
    (pre : PreS L actual pc fp size base code env reserved)
    (room : base + 10 ≤ size) (rejected : einpassenErg z e word.toInt = none) :
    ∃ request, request.nr = 231 ∧ request.a1 = 110 ∧
      ScopedIRStop reads writes request
        (wr64 (slot fp (BitVec.ofNat 64 base)) word ⟨pc, fp⟩) actual := by
  have masks := maskMemory_agreement reads writes actual within
  have restricted := expression_pre_agreement (fun byte inside => within byte (frameWrites byte inside))
    codeReads (by omega : base ≤ size) ⟨masks.1.1, fun byte inside => masks.1.2 byte (frameWrites byte inside)⟩ pre
  obtain ⟨written, read, kept⟩ := wr_slot restricted.frame (d := base) (by omega) word
  have afterStore := Pre.next (a := []) (b := code) restricted kept (Nat.le_refl _) (by omega)
  rw [show pc + BitVec.ofNat 64 (16 * ([] : List II).length) = pc from BitVec.add_zero pc] at afterStore
  exact ScopedIRStop.of_stop within (blind_wr64 _ _ _) (RunM.write64 written)
    (chkAnswer_rejected typed checking afterStore room read rejected)

/-- The installed decoder realizes an exact typed value using only memory steps. -/
def ScalarResultDecoder {D : Deklaration} (L : Lay D) (τ : Ty) (code : List II)
    (base : Nat) (word : W) (result : Wert D τ) : Prop :=
  ∀ {memory : Mem} {pc fp : W} {size reserved : Nat} {Γ : Ctx} {env : Env D Γ},
    PreS L memory pc fp size base code env reserved → base + 10 ≤ size →
    memory.rd64 (slot fp (BitVec.ofNat 64 base)) = some word →
    ∃ count finish, StarM count ⟨pc, fp⟩ memory ⟨pc + BitVec.ofNat 64 (16 * code.length), fp⟩ finish ∧
      Agree fp base size memory finish ∧ ValueAt L finish fp base τ result

theorem ScalarResultDecoder.boolean {D : Deklaration} {L : Lay D}
    {base : Nat} {word : W} {code : List II} (checking : chkC (some .bool) base = some code) :
    ScalarResultDecoder L .bool code base word (decide (word.toInt ≠ 0)) := by
  simp only [chkC, Option.some.injEq] at checking
  subst code
  intro memory pc fp size reserved Γ env pre room raw
  obtain ⟨finish, value, run, frame, stored, encoded⟩ := boolC_memory pre (by omega) raw
  exact ⟨4, finish, run, frame, ValueAt.of_enc (by decide) stored encoded⟩

theorem ScalarResultDecoder.boolean_answer {D : Deklaration} {L : Lay D}
    {base : Nat} {word : W} {code : List II} {e : Option Ty} {z : Int → Option D.Fn}
    {value : ErgVal D e} (typed : e = some .bool) (checking : chkC (some .bool) base = some code)
    (decoded : einpassenErg z e word.toInt = some value) :
    ScalarResultDecoder L .bool code base word (ergWert typed value) := by
  obtain ⟨original, matched, wordValue⟩ := einpassen_bool (z := z) typed word.toInt
  have same := Option.some.inj (decoded.symm.trans matched)
  rw [same, wordValue]
  intro memory pc fp size reserved Γ env pre room raw
  exact ScalarResultDecoder.boolean checking pre room raw

private theorem full_signed_word {lo hi : Int} (lower : lo ≤ -2 ^ 63) (upper : 2 ^ 63 - 1 ≤ hi) (word : W) :
    lo ≤ word.toInt ∧ word.toInt ≤ hi := by
  have low := BitVec.le_toInt (x := word)
  have high := BitVec.toInt_lt (x := word)
  simp only [Nat.reduceSub] at low high
  omega

/-- The signed full-word declaration admits every raw machine answer. -/
theorem signed_word_decodes {D : Deklaration} {e : Option Ty} {z : Int → Option D.Fn}
    {lo hi : Int} (typed : e = some (.int lo hi)) (lower : lo ≤ -2 ^ 63) (upper : 2 ^ 63 - 1 ≤ hi) (word : W) :
    (einpassenErg z e word.toInt).isSome = true := by
  subst e
  simp only [einpassenErg, einpassen, dif_pos (full_signed_word lower upper word)]
  rfl

/-- The signed range checks run wholly in the private frame and retain
    the exact accepted word at the declared result slot. -/
theorem ScalarResultDecoder.signed_answer {D : Deklaration} {L : Lay D}
    {base : Nat} {word : W} {code : List II} {e : Option Ty} {z : Int → Option D.Fn}
    {lo hi : Int} {value : ErgVal D e} (typed : e = some (.int lo hi))
    (checking : chkC (some (.int lo hi)) base = some code)
    (decoded : einpassenErg z e word.toInt = some value) :
    ScalarResultDecoder L (.int lo hi) code base word (ergWert typed value) := by
  have decode := einpassen_int (L := L) (z := z) typed rfl word
  have inside : lo ≤ word.toInt ∧ word.toInt ≤ hi := by
    by_contra outside
    rw [decode.2 outside] at decoded
    cases decoded
  obtain ⟨original, represented, encoding⟩ := decode.1 inside
  have same := Option.some.inj (decoded.symm.trans represented)
  subst value
  intro memory pc fp size reserved Γ env pre room raw
  obtain ⟨count, finish, ran, kept⟩ := (chkC_ok checking (pre.up (by omega)) room raw).1 inside
  have exactWord : finish.rd64 (slot fp (BitVec.ofNat 64 base)) = some word := by
    rw [agree_rd_low kept pre.frame.room (by omega) (by omega)]
    exact raw
  exact ⟨count, finish, ran, kept.mono (Nat.le_succ _), ValueAt.of_enc (chkC_width checking) exactWord encoding⟩

/-- An accepted reference word is checked by the actual nonnegative
    guard and keeps the exact reference representation supplied by the gate. -/
theorem ScalarResultDecoder.reference_answer {D : Deklaration} {L : Lay D}
    {base : Nat} {word : W} {code : List II} {e : Option Ty} {z : Int → Option D.Fn}
    {table : Nat} {value : ErgVal D e} (typed : e = some (.ref table))
    (checking : chkC (some (.ref table)) base = some code)
    (decoded : einpassenErg z e word.toInt = some value)
    (valid : 0 ≤ word.toInt → ValueValid L (.ref table) (Val.vonZelle word.toInt.toNat)) :
    ScalarResultDecoder L (.ref table) code base word (ergWert typed value) := by
  subst e
  have nonnegative : 0 ≤ word.toInt := by
    by_contra negative
    simp only [einpassenErg, einpassen, if_neg negative, reduceCtorEq] at decoded
  simp only [einpassenErg, einpassen, if_pos nonnegative] at decoded
  rw [← Option.some.inj decoded]
  have codeEq : code = loC base 0 := Option.some.inj checking.symm
  subst code
  intro memory pc fp size reserved Γ env pre room raw
  obtain ⟨count, finish, ran, kept⟩ := (loC_ok (pre.up (by omega)) (by decide) room raw).1 nonnegative
  have exactWord : finish.rd64 (slot fp (BitVec.ofNat 64 base)) = some word := by
    rw [agree_rd_low kept pre.frame.room (by omega) (by omega)]
    exact raw
  have encoding : Enc L (.ref table) (Val.vonZelle word.toInt.toNat) word := by
    refine ⟨?_, valid nonnegative⟩
    change word = BitVec.ofNat 64 word.toInt.toNat
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg nonnegative]
    exact BitVec.ofInt_toInt.symm
  exact ⟨count, finish, ran, kept.mono (Nat.le_succ _), ValueAt.of_enc (chkC_width checking) exactWord encoding⟩

/-- Every accepted register decoder accounts for the exact stored value. -/
theorem ScalarResultDecoder.of_answer {D : Deklaration} {L : Lay D}
    {base : Nat} {word : W} {code : List II} {e : Option Ty} {z : Int → Option D.Fn}
    {τ : Ty} {value : ErgVal D e} (typed : e = some τ)
    (checking : chkC (some τ) base = some code) (decoded : einpassenErg z e word.toInt = some value)
    (valid : ∀ n, τ = .ref n → 0 ≤ word.toInt → ValueValid L (.ref n) (Val.vonZelle word.toInt.toNat)) :
    ScalarResultDecoder L τ code base word (ergWert typed value) := by
  cases τ with
  | int lo hi => exact ScalarResultDecoder.signed_answer typed checking decoded
  | bool => exact ScalarResultDecoder.boolean_answer typed checking decoded
  | ref n => exact ScalarResultDecoder.reference_answer typed checking decoded (valid n rfl)
  | ptr capability =>
    subst e
    have unit : value = () := by
      change some () = some value at decoded
      exact (Option.some.inj decoded).symm
    rw [unit]
    have codeEq : code = [ci 1 base 0 0] := Option.some.inj checking.symm
    subst code
    intro memory pc fp size reserved Γ env pre room _
    obtain ⟨count, finish, ran, kept, result, read, encoding⟩ := const_memory pre (by decide) (by omega)
    exact ⟨count, finish, ran, kept, ValueAt.of_enc (chkC_width checking) read encoding⟩
  | never =>
    subst e
    cases decoded
  | _ => simp [chkC] at checking

/-- When the declared range covers the signed register, the emitted
    decoder is empty and the raw result store already holds the value. -/
theorem ScalarResultDecoder.signed_word {D : Deklaration} {L : Lay D}
    {base : Nat} {word : W} {code : List II} {e : Option Ty} {z : Int → Option D.Fn}
    {lo hi : Int} {value : ErgVal D e} (typed : e = some (.int lo hi))
    (lower : lo ≤ -2 ^ 63) (upper : 2 ^ 63 - 1 ≤ hi)
    (checking : chkC (some (.int lo hi)) base = some code)
    (decoded : einpassenErg z e word.toInt = some value) :
    ScalarResultDecoder L (.int lo hi) code base word (ergWert typed value) := by
  have width := chkC_width checking
  have emitted : chkC (some (.int lo hi)) base = some [] := by
    simp only [chkC, width, lower, upper, ite_true, List.nil_append]
  have empty := Option.some.inj (checking.symm.trans emitted)
  subst code
  intro memory pc fp size reserved Γ env pre room raw
  obtain ⟨original, represented, encoding⟩ :=
    (einpassen_int (L := L) (z := z) typed rfl word).1 (full_signed_word lower upper word)
  have same := Option.some.inj (decoded.symm.trans represented)
  subst value
  have endpoint : pc + BitVec.ofNat 64 (16 * ([] : List II).length) = pc := BitVec.add_zero pc
  rw [endpoint]
  exact ⟨0, memory, .refl _ _, Agree.refl _ _ _ _, ValueAt.of_enc width raw encoding⟩

/-- The raw store and its memory-only decoder form the exact private
    suffix through to the checked lexical binding. -/
theorem image_scalar_result_slot {D : Deklaration} {L : Lay D}
    {s : Solo} {word pc fp : W} {base size reserved : Nat}
    {Γ : Ctx} {env : Env D Γ} {code : List II} {τ : Ty} {result : Wert D τ}
    (running : s.r = wr64 (slot fp (BitVec.ofNat 64 base)) word ⟨pc, fp⟩)
    (checking : chkC (some τ) base = some code)
    (decoder : ScalarResultDecoder L τ code base word result)
    (pre : PreS L s.m pc fp size base code env reserved)
    (room : base + 10 ≤ size)
    (frameReads : ∀ byte, inSlots fp 0 size byte → s.F byte)
    (frameWrites : ∀ byte, inSlots fp 0 size byte → s.Wr byte)
    (codeReads : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * code.length → s.F byte) :
    let target : T := ⟨pc + BitVec.ofNat 64 (16 * code.length), fp⟩
    ∃ finish, SlotLauf target finish s ∧ Agree fp base size s.m finish ∧
      ValueAt L finish fp base τ result := by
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
  obtain ⟨count, referenceFinish, referenceRun, changed, normalized⟩ := decoder restricted room raw
  obtain ⟨finish, replay, agreement, quiet, coverage⟩ := StarM.replay_on referenceRun mask.2.1 mask.2.2 mask.1
  have path : ScopedStarM (MemoryScopedControl s.F s.Wr) count ⟨pc, fp⟩ stored target finish := by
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
  have width := chkC_width checking
  have represented := frame_value_agrees finalFrame (by omega : base + valueWords τ ≤ size)
    (fun byte inside => ⟨(agreement.1 byte (frameReads byte inside)).1.symm,
      (agreement.1 byte (frameReads byte inside)).2.symm⟩) normalized
  exact ⟨finish, .inr ⟨running.symm ▸ blind_wr64 _ _ _, count, _, stored, first, path⟩,
    written.trans keeps, represented⟩


/-- A scalar reply that keeps the shared memory registers its completed
    source position immediately. The pending private store and decoder
    are resumed by the ordinary runtime transition rules. -/
theorem ImageRegisteredBody.reanchor_scalar_reply
    {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
    {O : Orakel (declOf output.compiled.unit)}
    {history ir state thread request resume} {answer : Ans} {after : Cfg imageTSO (Res T)}
    {machine : RufMaschineG (declOf output.compiled.unit).mitRuhe}
    (matched : ImageIRState output E O history ir state)
    (body : ImageRegisteredBody output E O history ir state thread (.ask (.sys request) resume))
    (observed : ProcessStep imageTSO actI ir [(thread, request, answer)] after)
    (gate : ImageGateEvent output E O state { state with m := machine } after (thread, request, answer))
    (slots : ImageSlotsMatch output E O (history ++ [(thread, request, answer)]) after { state with m := machine })
    (fixed : ∀ i, i ≠ thread → machine.faeden i = state.m.faeden i)
    (holdings : ∀ i, offen (machine.faeden i).spur = offen (state.m.faeden i).spur)
    (storage : machine.speicher = state.m.speicher)
    {word pc fp : W} {base size reserved : Nat} {Γ : Ctx} {τ : Ty}
    {result : Wert (declOf output.compiled.unit).mitRuhe τ}
    {env : Env (declOf output.compiled.unit).mitRuhe Γ} {code : List II}
    (sameMemory : after.ms = ir.ms)
    (pendingWrite : after.ths = ir.ths.set thread
      (some (wr64 (slot fp (BitVec.ofNat 64 base)) word ⟨pc, fp⟩)))
    (checking : chkC (some τ) base = some code)
    (decoder : ScalarResultDecoder output.image.Y.withIdle τ code base word result)
    (pre : PreS output.image.Y.withIdle body.snapshot.m pc fp size base code env reserved)
    (room : base + 10 ≤ size)
    (frameReads : ∀ byte, inSlots fp 0 size byte → body.snapshot.F byte)
    (frameWrites : ∀ byte, inSlots fp 0 size byte → body.snapshot.Wr byte)
    (codeReads : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * code.length → body.snapshot.F byte)
    (boundary : ∀ finish, Agree fp base size body.snapshot.m finish →
      ValueAt output.image.Y.withIdle finish fp base τ result →
      ∃ position : MLage (declOf output.compiled.unit).mitRuhe,
        position.start = ⟨pc + BitVec.ofNat 64 (16 * code.length), fp⟩ ∧ position.mb = finish ∧
        position.Ok ∧ position.thr = thread ∧
        (position.B.P = E.P.mitRuhe ∧ position.B.O = O.mitRuhe ∧
          position.B.passes = output.image.passes ∧ position.B.L = output.image.Y.withIdle) ∧
        machine.faeden thread = position.M.faeden thread) :
    ImageIRState output E O (history ++ [(thread, request, answer)]) after { state with m := machine } := by
  let control := wr64 (slot fp (BitVec.ofNat 64 base)) word (⟨pc, fp⟩ : T)
  let replacement := { body.snapshot with r := control }
  have exactAfter : after = ⟨ir.ms, ir.ths.set thread (some control)⟩ := by
    cases after
    congr <;> assumption
  obtain ⟨finish, ran, frame, value⟩ := image_scalar_result_slot (s := replacement)
    rfl checking decoder pre room frameReads frameWrites codeReads
  obtain ⟨position, target, memory, valid, identity, program, head⟩ := boundary finish frame value
  have slot : SlotLauf position.start position.mb replacement := by
    rw [target, memory]
    exact ran
  have reached := matched.reanchor_answer body.partition body.related body.indices body.present
    (control := control) (exactAfter ▸ observed) fixed holdings
    ⟨exactAfter ▸ slots, matched.foreignTrace.appendGate gate⟩ storage valid identity program head slot
  rw [exactAfter]
  exact reached

end Gabbro.Stage0
