module

public import Stage0.Senke.Bild.Mehr.Ort.IRStartup
public import Stage0.Senke.Bild.Lauf

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Stage0.Senke.BildLauf Gabbro.Stage0.Senke.BildMehr Runner Runner.IR Runner.Beweis

/-- Instruction decoding depends on the bytes and read permissions of the
    installed code window. -/
theorem _root_.Gabbro.Stage0.Senke.BildMehr.MaskedAgreement.codeAt
    {reads writes : W → Prop} {reference actual : Mem} {start : W} {code : List II}
    (agreement : MaskedAgreement reads writes reference actual)
    (window : ∀ offset, offset < 16 * code.length → reads (start + BitVec.ofNat 64 offset))
    (installed : CodeAt reference start code) : CodeAt actual start code := by
  intro k hk
  let pc := start + BitVec.ofNat 64 (16 * k)
  have atByte (offset : Nat) (inside : offset < 16) : reads (pc + BitVec.ofNat 64 offset) := by
    dsimp only [pc]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact window _ (by omega)
  have same32 (offset : Nat) (inside : offset + 4 ≤ 16) :
      reference.rd32 (pc + BitVec.ofNat 64 offset) = actual.rd32 (pc + BitVec.ofNat 64 offset) := by
    have same (j : Nat) (valid : j < 4) := agreement.1 _ (atByte (offset + j) (by omega))
    simp only [BitVec.ofNat_add, ← BitVec.add_assoc] at same
    unfold Mem.rd32
    rw [Mem.all_congr (fun j hj => (same j hj).2), Mem.le_congr (fun j hj => (same j hj).1)]
  have original := installed k hk
  have opAddress : pc + BitVec.ofNat 64 0 = pc := BitVec.add_zero pc
  have opcode := agreement.1 pc (opAddress ▸ atByte 0 (by decide))
  exact ⟨by
      change actual.rd8 pc = _
      simpa only [Mem.rd8, opcode.1, opcode.2] using (show reference.rd8 pc = _ from original.op),
    (same32 4 (by decide)).symm.trans original.f1,
    (same32 8 (by decide)).symm.trans original.f2,
    (same32 12 (by decide)).symm.trans original.f3⟩

/-- The scoped projection preserves the installed functions and the same
    call specifications, with the original address table and frame bounds. -/
theorem Emitted.IRFunctionSemantics.project [Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {reference actual : Mem} {reads writes : W → Prop}
    (functions : output.IRFunctionSemantics reference)
    (agreement : MaskedAgreement reads writes reference actual)
    (bound : output.image.fp0 ≤ 2 ^ 64)
    (readable : ∀ byte, byte.toNat < output.image.fp0 → reads byte) :
    output.IRFunctionSemantics actual := by
  obtain ⟨code, frameWords, space, definitions, calls⟩ := functions
  refine ⟨code, frameWords, space, ?_, calls⟩
  intro fn
  obtain ⟨top, lowered, fitsFrame, installed, fitsCode⟩ := definitions fn
  refine ⟨top, lowered, fitsFrame, agreement.codeAt ?_ installed, fitsCode⟩
  intro offset inside
  apply readable
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The remaining instructions of an established IR region. Its current
    instruction may be between requests, and the last full instruction
    ends at the same fixed boundary in every case. -/
def IRContinuation [kernel : Kern] (target : T) (finish : Mem) (control : Res T) (memory : Mem) : Prop :=
  match control with
  | .next pointer => ∃ count, @IRReference kernel.withoutSyscalls count pointer memory target finish
  | .ask .. => ∃ next middle count,
      @Run kernel.withoutSyscalls control memory next middle ∧
      @IRReference kernel.withoutSyscalls count next middle target finish
  | .fault | .unk => False

private theorem IRContinuation.ofRun [kernel : Kern] {target next : T} {memory middle finish : Mem}
    {control : Res T} {count : Nat} (step : @Run kernel.withoutSyscalls control memory next middle)
    (remaining : @IRReference kernel.withoutSyscalls count next middle target finish) :
    IRContinuation target finish control memory := by
  cases control with
  | next pointer =>
    cases step
    exact ⟨count, remaining⟩
  | ask request resume => exact ⟨next, middle, count, step, remaining⟩
  | fault | unk => cases step

theorem IRContinuation.of_memory [kernel : Kern] {target : T} {before finish : Mem} {control : Res T}
    (suffix : RunM control before target finish) : IRContinuation target finish control before :=
  IRContinuation.ofRun (@RunM.run kernel.withoutSyscalls _ _ _ _ suffix)
    (@IRReference.start kernel.withoutSyscalls target finish)

/-- Align the actual memory-only execution with an installed reference.
    The actual control either retains the rest of that reference or
    already has an exact suffix from its completed boundary. -/
theorem _root_.Gabbro.Stage0.Senke.BildMehr.ScopedSoloLauf.align_ir_reference [kernel : Kern]
    {count : Nat} {start target : T} {initial finish : Mem} {solo : Solo}
    (actual : ScopedSoloLauf start initial solo)
    (reference : @IRReference kernel.withoutSyscalls count start initial target finish) :
    IRContinuation target finish solo.r solo.m ∨
      StarM count start initial target finish ∧ ScopedSoloLauf target finish solo := by
  letI : Kern := kernel.withoutSyscalls
  obtain ⟨used, pointer, atPointer, completed, pending⟩ := actual
  rcases Nat.lt_or_ge used count with within | enough
  · left
    have remaining := completed.run.consume_reference reference within.le
    rcases pending with ⟨control, memory⟩ | running
    · rw [control, memory]
      exact ⟨_, remaining⟩
    · have positive := Nat.sub_pos_of_lt within
      generalize count - used = left at remaining positive
      cases left with
      | zero => exact (Nat.lt_irrefl _ positive).elim
      | succ left =>
        cases remaining with
        | extend instruction tail => exact IRContinuation.ofRun (running.run.remaining_run instruction) tail
  · right
    obtain ⟨boundary, atBoundary, first, last⟩ := completed.cut count enough
    have gone := first.run.consume_reference reference (Nat.le_refl count)
    rw [Nat.sub_self] at gone
    cases gone
    exact ⟨first.run, used - count, pointer, atPointer, last, pending⟩

theorem IRContinuation.noHost [Kern] {target : T} {memory finish : Mem} {request : Req} {resume : Ans → Res T}
    (pending : IRContinuation target finish (.ask (.sys request) resume) memory) : False := by
  obtain ⟨_, _, _, instruction, _⟩ := pending
  cases instruction with
  | ask impossible _ => cases impossible
  | sys impossible _ => exact impossible

theorem IRContinuation.not_fault [Kern] {target : T} {memory finish : Mem} {control : Res T}
    (continuation : IRContinuation target finish control memory) : control ≠ .fault := by
  rintro rfl
  exact continuation

/-- A restricted continuation certifies its next request from the Lean IR
    semantics and the permissions of its reference memory. -/
theorem IRContinuation.request_scope [Kern] {target : T} {memory finish : Mem}
    {request : Op} {resume : Ans → Res T} {reads writes : W → Prop}
    (continuation : IRContinuation target finish (.ask request resume) memory)
    (blind : Blind (.ask request resume))
    (readable : ∀ byte, memory.rd byte = true → reads byte)
    (writable : ∀ byte, memory.wr byte = true → reads byte ∧ writes byte) :
    HostFreeControl reads writes (.ask request resume) := by
  have noHost (call : Req) (same : request = .sys call) : False := by
    subst request
    exact IRContinuation.noHost continuation
  obtain ⟨_, _, _, instruction, _⟩ := continuation
  cases instruction with
  | ask answered rest =>
    rename_i answer
    cases answer with
    | none =>
      rw [blind.missing] at rest
      cases rest
    | some words =>
      obtain ⟨readScope, writeScope⟩ := memAns_confined readable writable answered
      exact ⟨noHost, readScope, writeScope⟩
  | sys impossible _ => exact False.elim impossible
  | fp =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ impossible
      cases impossible
    · intro _ touched
      cases touched
    · intro writesMemory
      cases writesMemory

/-- Decoding the next instruction either opens the remaining reference
    or identifies the exact boundary where the region has finished. -/
theorem IRContinuation.decode [Kern] {target pointer : T} {memory finish : Mem}
    (continuation : IRContinuation target finish (.next pointer) memory) :
    (pointer = target ∧ memory = finish) ∨ IRContinuation target finish (IR.step pointer) memory := by
  obtain ⟨_, code⟩ := continuation
  cases code with
  | start => exact .inl ⟨rfl, rfl⟩
  | extend current remaining => exact .inr (.ofRun current remaining)

/-- Consuming an actual response preserves the restricted continuation
    and its reusable read and write permissions. -/
theorem IRContinuation.answer [kernel : Kern] {before after : imageTSO.St} {thread : Nat}
    {reads writes : W → Prop} {reference finish : Mem} {target : T}
    {request : Op} {resume : Ans → Res T} {answer : Ans}
    (continuation : IRContinuation target finish (.ask request resume) reference)
    (blind : Blind (.ask request resume))
    (readable : ∀ byte, reference.rd byte = true → reads byte)
    (writable : ∀ byte, reference.wr byte = true → reads byte ∧ writes byte)
    (agreement : MaskedAgreement reads writes reference (before.1.view thread))
    (nativeUnique : ∀ kind a b first second, request = .fp kind a b →
      NativeFPEval kind a b first → NativeFPEval kind a b second → first = second)
    (replied : imageTSO.ans before thread request answer after) :
    ∃ updated, IRContinuation target finish (resume answer) updated ∧
      MaskedAgreement reads writes updated (after.1.view thread) ∧
      updated.rd = reference.rd ∧ updated.wr = reference.wr := by
  obtain ⟨_, _, _, instruction, suffix⟩ := continuation
  cases instruction with
  | ask expected rest =>
    have memory : istSpeicherOp request = true := by
      cases request <;> first | rfl | cases expected
    rename_i normalized
    cases normalized with
    | none =>
      rw [blind.missing] at rest
      cases rest
    | some words =>
      obtain ⟨sameControl, sameView⟩ :=
        tso_scoped_memory_response blind readable writable agreement memory expected replied.1
      have permissions := memAns_nurIn expected
      exact ⟨_, .ofRun (sameControl.symm ▸ rest) suffix, sameView, permissions.rd, permissions.wr⟩
  | sys impossible _ => exact False.elim impossible
  | fp expected rest =>
    obtain ⟨rfl, word, rfl, observed⟩ := replied.1
    have same := nativeUnique _ _ _ _ _ rfl expected observed
    cases same
    exact ⟨reference, .ofRun rest suffix, agreement, rfl, rfl⟩

/-- Adjacent regions preserve the unfinished part of the current
    instruction while extending its eventual destination. -/
theorem IRContinuation.append [kernel : Kern] {control : Res T} {memory middle finish : Mem}
    {target next : T} {count : Nat}
    (first : IRContinuation target middle control memory)
    (suffix : @IRReference kernel.withoutSyscalls count target middle next finish) :
    IRContinuation next finish control memory := by
  letI : Kern := kernel.withoutSyscalls
  cases control with
  | next pointer =>
    obtain ⟨_, initial⟩ := first
    exact ⟨_, initial.append suffix⟩
  | ask request resume =>
    obtain ⟨pointer, after, _, instruction, initial⟩ := first
    exact ⟨pointer, after, _, instruction, initial.append suffix⟩
  | fault | unk => exact False.elim first

/-- An unfinished IR region together with the permissions and bytes
    needed to compare its reference with the issuing thread's view. -/
structure ScopedIRContinuation [Kern] (reads writes : W → Prop)
    (target : T) (finish : Mem) (control : Res T) (actual : Mem) where
  reference : Mem
  running : IRContinuation target finish control reference
  blind : Blind control
  readable : ∀ byte, reference.rd byte = true → reads byte
  writable : ∀ byte, reference.wr byte = true → reads byte ∧ writes byte
  agrees : MaskedAgreement reads writes reference actual

noncomputable def ScopedIRContinuation.of_mask [Kern] {reads writes : W → Prop}
    {target : T} {control : Res T} {actual finish : Mem}
    (within : ∀ byte, writes byte → reads byte) (blind : Blind control)
    (running : IRContinuation target finish control (maskMemory reads writes actual)) :
    ScopedIRContinuation reads writes target finish control actual :=
  let scope := maskMemory_agreement reads writes actual within
  ⟨maskMemory reads writes actual, running, blind, scope.2.1, scope.2.2, scope.1⟩

def ScopedIRContinuation.transport [Kern] {reads writes : W → Prop} {target : T}
    {control : Res T} {finish actual next : Mem}
    (scope : ScopedIRContinuation reads writes target finish control actual)
    (read : ∀ byte, reads byte → next.b byte = actual.b byte ∧ next.rd byte = actual.rd byte)
    (write : ∀ byte, writes byte → next.wr byte = actual.wr byte) :
    ScopedIRContinuation reads writes target finish control next :=
  ⟨scope.reference, scope.running, scope.blind, scope.readable, scope.writable,
    ⟨fun byte allowed =>
      ⟨(scope.agrees.1 byte allowed).1.trans (read byte allowed).1.symm,
        (scope.agrees.1 byte allowed).2.trans (read byte allowed).2.symm⟩,
      fun byte allowed => (scope.agrees.2 byte allowed).trans (write byte allowed).symm⟩⟩

theorem ScopedIRContinuation.decode [Kern] {reads writes : W → Prop} {target pointer : T} {actual : Mem}
    {finish : Mem} (scope : ScopedIRContinuation reads writes target finish (.next pointer) actual) :
    (pointer = target ∧ MaskedAgreement reads writes finish actual) ∨
      Nonempty (ScopedIRContinuation reads writes target finish (IR.step pointer) actual) := by
  rcases scope.running.decode with ⟨boundary, reference⟩ | progress
  · exact .inl ⟨boundary, reference ▸ scope.agrees⟩
  · exact .inr ⟨⟨scope.reference, progress, blind_step pointer,
      scope.readable, scope.writable, scope.agrees⟩⟩

theorem ScopedIRContinuation.answer [Kern] {reads writes : W → Prop} {target : T}
    {finish : Mem} {thread : Nat} {before after : imageTSO.St} {request : Op} {resume : Ans → Res T} {answer : Ans}
    (scope : ScopedIRContinuation reads writes target finish (.ask request resume) (before.1.view thread))
    (nativeUnique : ∀ kind a b first second, request = .fp kind a b →
      NativeFPEval kind a b first → NativeFPEval kind a b second → first = second)
    (response : imageTSO.ans before thread request answer after) :
    Nonempty (ScopedIRContinuation reads writes target finish (resume answer) (after.1.view thread)) := by
  obtain ⟨updated, progress, kept, readMap, writeMap⟩ := scope.running.answer
    scope.blind scope.readable scope.writable scope.agrees nativeUnique response
  exact ⟨⟨updated, progress, scope.blind.weiter answer,
    fun byte permit => scope.readable byte (by simpa only [readMap] using permit),
    fun byte permit => scope.writable byte (by simpa only [writeMap] using permit), kept⟩⟩

/-- The remainder of an IR region that can use only memory answers. -/
def IRMemoryContinuation (target : T) (finish : Mem) (control : Res T) (memory : Mem) : Prop :=
  match control with
  | .next pointer => ∃ count, StarM count pointer memory target finish
  | .ask .. => ∃ next middle count, RunM control memory next middle ∧ StarM count next middle target finish
  | .fault | .unk => False

theorem IRMemoryContinuation.of_instruction {target next : T} {finish before middle : Mem}
    {control : Res T} {count : Nat} (instruction : RunM control before next middle)
    (tail : StarM count next middle target finish) : IRMemoryContinuation target finish control before := by
  cases control with
  | next pointer =>
    cases instruction
    exact ⟨count, tail⟩
  | ask request resume => exact ⟨next, middle, count, instruction, tail⟩
  | fault | unk => cases instruction

theorem IRMemoryContinuation.toIR [kernel : Kern] {target : T} {finish before : Mem} {control : Res T}
    (continuation : IRMemoryContinuation target finish control before) :
    IRContinuation target finish control before := by
  letI : Kern := kernel.withoutSyscalls
  cases control with
  | next pointer =>
    obtain ⟨count, tail⟩ := continuation
    exact ⟨count, IRReference.of_memory tail⟩
  | ask request resume =>
    obtain ⟨next, middle, count, instruction, tail⟩ := continuation
    exact ⟨next, middle, count, instruction.run, IRReference.of_memory tail⟩
  | fault | unk => exact continuation

theorem IRMemoryContinuation.decode {target pointer : T} {finish reference : Mem}
    (continuation : IRMemoryContinuation target finish (.next pointer) reference) :
    (pointer = target ∧ reference = finish) ∨
      IRMemoryContinuation target finish (IR.step pointer) reference := by
  obtain ⟨count, run⟩ := continuation
  cases run with
  | refl => exact .inl ⟨rfl, rfl⟩
  | next head tail => exact .inr (IRMemoryContinuation.of_instruction head tail)

/-- A scoped reference whose instruction trees use only the memory. -/
structure ScopedIRMemoryContinuation [Kern] (reads writes : W → Prop)
    (target : T) (finish : Mem) (control : Res T) (actual : Mem) where
  scope : ScopedIRContinuation reads writes target finish control actual
  memoryOnly : IRMemoryContinuation target finish control scope.reference

noncomputable def ScopedIRMemoryContinuation.of_mask [Kern] {reads writes : W → Prop}
    {target : T} {finish actual : Mem} {control : Res T}
    (within : ∀ byte, writes byte → reads byte) (blind : Blind control)
    (continuation : IRMemoryContinuation target finish control (maskMemory reads writes actual)) :
    ScopedIRMemoryContinuation reads writes target finish control actual :=
  ⟨ScopedIRContinuation.of_mask within blind continuation.toIR, continuation⟩

def ScopedIRMemoryContinuation.transport [Kern] {reads writes : W → Prop} {target : T}
    {finish actual next : Mem} {control : Res T}
    (phase : ScopedIRMemoryContinuation reads writes target finish control actual)
    (read : ∀ byte, reads byte → next.b byte = actual.b byte ∧ next.rd byte = actual.rd byte)
    (write : ∀ byte, writes byte → next.wr byte = actual.wr byte) :
    ScopedIRMemoryContinuation reads writes target finish control next :=
  ⟨phase.scope.transport read write, phase.memoryOnly⟩

theorem ScopedIRMemoryContinuation.decode [Kern] {reads writes : W → Prop}
    {target pointer : T} {finish actual : Mem}
    (phase : ScopedIRMemoryContinuation reads writes target finish (.next pointer) actual) :
    (pointer = target ∧ phase.scope.reference = finish ∧ MaskedAgreement reads writes finish actual) ∨
      Nonempty (ScopedIRMemoryContinuation reads writes target finish (IR.step pointer) actual) := by
  rcases phase.memoryOnly.decode with ⟨boundary, reference⟩ | rest
  · exact .inl ⟨boundary, reference, reference ▸ phase.scope.agrees⟩
  · exact .inr ⟨⟨⟨phase.scope.reference, rest.toIR, blind_step pointer,
      phase.scope.readable, phase.scope.writable, phase.scope.agrees⟩, rest⟩⟩

theorem ScopedIRMemoryContinuation.answer [Kern] {reads writes : W → Prop} {target : T}
    {finish : Mem} {thread : Nat} {before after : imageTSO.St} {request : Op}
    {resume : Ans → Res T} {answer : Ans}
    (phase : ScopedIRMemoryContinuation reads writes target finish (.ask request resume) (before.1.view thread))
    (response : imageTSO.ans before thread request answer after) :
    Nonempty (ScopedIRMemoryContinuation reads writes target finish (resume answer) (after.1.view thread)) := by
  obtain ⟨_, _, _, instruction, tail⟩ := phase.memoryOnly
  cases instruction with
  | @ask _ _ _ middle _ expected _ answered rest =>
    have memory : istSpeicherOp request = true := by
      cases request <;> first | rfl | cases answered
    cases expected with
    | none =>
      rw [phase.scope.blind.missing] at rest
      cases rest
    | some words =>
      obtain ⟨sameControl, agreement⟩ := tso_scoped_memory_response phase.scope.blind
        phase.scope.readable phase.scope.writable phase.scope.agrees memory answered response.1
      have permissions := memAns_nurIn answered
      have remaining : IRMemoryContinuation target finish (resume answer) middle :=
        IRMemoryContinuation.of_instruction (sameControl.symm ▸ rest) tail
      exact ⟨⟨⟨middle, remaining.toIR, phase.scope.blind.weiter answer,
        fun byte permit => phase.scope.readable byte (by simpa only [permissions.rd] using permit),
        fun byte permit => phase.scope.writable byte (by simpa only [permissions.wr] using permit), agreement⟩,
        remaining⟩⟩

end Gabbro.Stage0
