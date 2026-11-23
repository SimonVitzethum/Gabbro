module

public import Stage0.Senke.Bild.Ruf.StartSite
public import Stage0.Senke.Bild.Mehr.Ort.IRCorrectness
import Stage0.Senke.Bild.Ruf.PrologueContinuation
import Stage0.Senke.Bild.Ruf.ExpressionMemory
import Stage0.Senke.Rueckkehr.Calla

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Senke.BildLauf Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options}

/-- The stores made before the installed start stub reaches its callee. -/
def ImageStartSite.callMemory [Kern] {output : Emitted src reserve options}
    (site : ImageStartSite output) (memory : Mem) : Mem :=
  let fp := site.entry.fp
  let depth := output.image.depth
  let prepared := Mem.write memory (slot fp (BitVec.ofNat 64 2)) 8
    (BitVec.ofInt 64 ((depth + 1 : Nat) : Int)).toNat
  Senke.callTailMemory output.image.A site.fn FB (site.pc + BitVec.ofNat 64 (16 * 1))
    fp (BitVec.ofNat 64 depth) prepared

private theorem ImageStartSite.callMemory_mask [Kern] {output : Emitted src reserve options}
    (site : ImageStartSite output) (memory : Mem) (reads writes : W → Prop) :
    site.callMemory (maskMemory reads writes memory) = maskMemory reads writes (site.callMemory memory) := rfl

/-- The installed start stub has a host-free reference through its
    depth initialization and call, ending at the exact relocated callee. -/
theorem ImageStartSite.call_reference [kernel : Kern] {output : Emitted src reserve options}
    (site : ImageStartSite output) {memory metadata : Mem}
    (loaded : BytesAt metadata codeBase (output.image.code.flatMap encII))
    (stubCode : CodeAt memory site.pc (startC output.image.A site.fn output.image.depth site.exit site.keep))
    (frame : FrameOK memory site.entry.fp output.image.Ks)
    (args : WordsAt memory site.entry.fp (FB + FB) (encodeEnv output.image.Y site.args))
    (valid : ∀ τ (x : Var ((declOf output.compiled.unit).params site.fn) τ),
      ValueValid output.image.Y τ (site.args.get x)) :
    let child := slot site.entry.fp (BitVec.ofNat 64 FB)
    let entry : T := ⟨BitVec.ofNat 64 (output.image.A site.fn), child⟩
    let finish := site.callMemory memory
    @Star kernel.withoutSyscalls site.entry memory entry finish ∧
      Agree site.entry.fp 0 output.image.Ks memory finish ∧
      finish.rd64 (slot child (BitVec.ofNat 64 0)) = some (site.pc + BitVec.ofNat 64 (16 * 5)) ∧
      finish.rd64 (slot child (BitVec.ofNat 64 1)) = some site.entry.fp ∧
      finish.rd64 (slot child (BitVec.ofNat 64 2)) = some (BitVec.ofNat 64 output.image.depth) ∧
      EnvAt output.image.Y finish child site.args := by
  intro child entry result
  let fp := site.entry.fp
  let depth := output.image.depth
  let call := callTail output.image.A site.fn FB
  let first : List II := [ci 1 2 ((depth + 1 : Nat) : Int) 0]
  let tail := startExitC site.fn site.exit site.keep
  obtain ⟨_, two, depthFits, room, small⟩ := site.stub loaded
  obtain ⟨_, _, _, _, _, targetFits⟩ := output.relocated_function_code loaded site.fn
  have installed : CodeAt memory site.pc (first ++ (call ++ tail)) := by
    simpa only [first, call, tail, depth, startC, List.append_assoc] using stubCode
  have separated : CodeFar site.pc (first ++ (call ++ tail)).length fp output.image.Ks := site.code_far frame
  have afterFirst := codeFar_tail (a := first) separated
  have callFar : CodeFar (site.pc + BitVec.ofNat 64 (16 * first.length)) 4 fp output.image.Ks := by
    have callLength : call.length = 4 := rfl
    exact codeFar_left (k := 3) (by
      simpa only [List.length_append, callLength, tail, startExitC_length] using afterFirst)
  let depthWord := BitVec.ofInt 64 ((depth + 1 : Nat) : Int)
  let prepared := Mem.write memory (slot fp (BitVec.ofNat 64 2)) 8 depthWord.toNat
  have changed : Agree fp 0 output.image.Ks memory prepared := agree_write frame.room (by decide) two _
  have lit : lit32 ((depth + 1 : Nat) : Int) = true := by
    simp only [lit32, Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [depth]
    omega
  have initialized : @Star kernel.withoutSyscalls site.entry memory
      ⟨site.pc + BitVec.ofNat 64 (16 * first.length), fp⟩ prepared := by
    let setup := @const_step kernel.withoutSyscalls
    exact setup (j := 2) (k := ((depth + 1 : Nat) : Int)) (codeAt_left installed) frame two small lit
  have arguments : WordsAt memory child FB (encodeEnv output.image.Y site.args) := by
    intro i bound
    change memory.rd64 (slot (slot fp (BitVec.ofNat 64 FB)) (BitVec.ofNat 64 (FB + i))) = _
    rw [slot_slot, ← Nat.add_assoc]
    exact args i bound
  have beforeScratch := startScratch_ge site.fn
  have fits : FB + FB + contextWords ((declOf output.compiled.unit).params site.fn) + 1 ≤ output.image.Ks := by omega
  have storedArgs := startEnvWords_depth (frameOffset := FB) (reserved := 0)
    (words := encodeEnv output.image.Y site.args) depthWord.toNat frame
    (by rw [encodeEnv_length]; omega) (by decide) (by simpa only [Nat.add_zero] using arguments)
  have env : EnvAt output.image.Y prepared child site.args :=
    (envAt_encoding (reserved := 0) site.args).mpr ⟨valid, storedArgs⟩
  have depthStored : prepared.rd64 (slot fp (BitVec.ofNat 64 2)) = some (BitVec.ofNat 64 depth + 1) := by
    have encoded : depthWord = BitVec.ofNat 64 depth + 1 := by
      simp only [depthWord, BitVec.ofInt_natCast, BitVec.ofNat_add]
      rfl
    rw [show prepared = Mem.write memory (slot fp (BitVec.ofNat 64 2)) 8 depthWord.toNat from rfl,
      rd_same frame two, encoded]
  let enter := @callTail_enter kernel.withoutSyscalls
  obtain ⟨finish, run, writes, returned, caller, remaining, actualArgs, effect⟩ :=
    enter (indirect := false) (A := output.image.A) (f := site.fn) (F := FB)
      (codeAt_left ((codeAt_right installed).agree changed afterFirst)) callFar (frame.agree changed)
      small (Nat.le_refl _) (Nat.le_refl _) fits targetFits depthStored env (by simp)
  have returnAddress : site.pc + BitVec.ofNat 64 (16 * first.length) + BitVec.ofNat 64 (16 * 4) =
      site.pc + BitVec.ofNat 64 (16 * 5) := by rw [BitVec.add_assoc]; rfl
  rw [returnAddress] at returned
  have completed : @Star kernel.withoutSyscalls site.entry memory entry finish := by
    letI : Kern := kernel.withoutSyscalls
    exact initialized.trans run
  rw [show result = finish from effect.symm]
  exact ⟨completed, changed.trans (writes.mono (Nat.zero_le _)), returned, caller, remaining, actualArgs⟩

private theorem ImageStartSite.scoped_call_reference [kernel : Kern] {output : Emitted src reserve options}
    (site : ImageStartSite output) {memory : Mem}
    (loaded : BytesAt memory codeBase (output.image.code.flatMap encII))
    (frame : FrameOK memory site.entry.fp output.image.Ks)
    (args : WordsAt memory site.entry.fp (FB + FB) (encodeEnv output.image.Y site.args))
    (valid : ∀ τ (x : Var ((declOf output.compiled.unit).params site.fn) τ),
      ValueValid output.image.Y τ (site.args.get x)) :
    let reads := imagePrologueReads output site.thread site.fn
    let writes := imageStackFootprint output site.thread
    let target : T := ⟨BitVec.ofNat 64 (output.image.A site.fn),
      slot site.entry.fp (BitVec.ofNat 64 FB)⟩
    ∃ count, @IRReference kernel.withoutSyscalls count site.entry (maskMemory reads writes memory)
      target (maskMemory reads writes (site.callMemory memory)) := by
  intro reads writes target
  have stack (byte : W) (inside : inSlots site.entry.fp 0 output.image.Ks byte) : writes byte := by
    simp only [inSlots, site.frame_address, Nat.mul_zero, Nat.add_zero] at inside
    refine ⟨site.bounded, inside.1, ?_⟩
    simpa only [Nat.mul_succ, Nat.mul_add, Nat.add_assoc] using inside.2
  have readable : ∀ byte, writes byte → reads byte := fun _ hit => .inl hit
  have installed := (site.stub loaded).1
  obtain ⟨maskedFrame, maskedCode⟩ := maskMemory_code_frame installed frame
    (by rw [startC_len]; exact (site.code_far frame).1) stack readable
    (by
      intro byte _ inCode
      rw [startC_len] at inCode
      exact .inr (.inl (inCode.trans_le site.extent)))
  have maskedArgs : WordsAt (maskMemory reads writes memory) site.entry.fp (FB + FB)
      (encodeEnv output.image.Y site.args) := by
    intro i inside
    have fits := (site.stub loaded).2.2.2.1
    have scratch := startScratch_ge site.fn
    rw [encodeEnv_length] at inside
    exact (frame_word_agrees frame (by omega) (fun byte hit =>
      (maskMemory_agreement reads writes memory readable).1.1 byte (readable byte (stack byte hit)))).trans
      (args i (by rwa [encodeEnv_length]))
  have run := (site.call_reference loaded maskedCode maskedFrame maskedArgs valid).1
  rw [site.callMemory_mask] at run
  letI : Kern := kernel.withoutSyscalls
  exact IRReference.of_star run

/-- The reference for the emitted stub produces an exact initial
    prologue certificate at the stub's first instruction, using the
    live source world and original serialized arguments of that root. -/
theorem ImageIRState.call_reference_at_root [kernel : Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {history before state body} (matched : ImageIRState output E O history before state)
    (unit : ImageModelUnit output E) (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) (site : ImageStartSite output)
    (declared : E.starts[site.thread]? = some ⟨site.fn, site.args⟩)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingRoot output E history state))
    (vacant : body[site.thread]? = some none)
    (unentered : state.m.faeden site.thread = (imageSourceStart E).m.faeden site.thread)
    (initial : RootContractsAtStart E site.fn state.m.speicher)
    (running : before.ths[site.thread]? = some (some (.next site.entry)))
    (phase : ImageRootPhase output E history (before.ms.1.view site.thread) site.thread (.next site.entry) state) :
    let target : T := ⟨BitVec.ofNat 64 (output.image.A site.fn), imagePrologueFrame output site.thread⟩
    ∃ memory, @Star kernel.withoutSyscalls site.entry (before.ms.1.view site.thread) target memory ∧
      Agree site.entry.fp 0 output.image.Ks (before.ms.1.view site.thread) memory ∧
      ∃ reached : ImageProloguePhase output E site.thread (.next site.entry)
          (before.ms.1.view site.thread) state,
        reached.root = ⟨site.fn, site.args⟩ ∧
        reached.header ⟨0, by decide⟩ = some (site.pc + BitVec.ofNat 64 (16 * 5)) ∧
        reached.header ⟨1, by decide⟩ = some site.entry.fp := by
  intro target
  have alive := (matched.slots.1 site.thread).2 (List.getElem?_eq_some_iff.mp running).1
  have pastLoader : (Res.next site.entry : Res T) ≠ t4 := by intro same; cases same
  obtain ⟨code, frame, args⟩ := phase.payload declared (.inr pastLoader)
  let memory := site.callMemory (before.ms.1.view site.thread)
  obtain ⟨run, changed, returnPC, caller, depth, env⟩ :=
    site.call_reference code (site.stub code).1 frame args (unit.start_arguments_valid declared)
  have unchanged := imageStackFootprint_agree site.bounded changed
  have codeAfter : BytesAt memory codeBase (output.image.code.flatMap encII) := by
    intro index inside
    have atCode := output.code_byte_before_stacks inside
    have ⟨v, r, w⟩ := unchanged _ (fun stack => (Nat.not_le_of_lt atCode)
      ((Nat.le_add_right _ _).trans stack.2.1))
    rw [v, r, w]
    exact code index inside
  have childFits : FB ≤ output.image.Ks := by
    have room := (site.stub code).2.2.2.1
    have scratch := startScratch_ge site.fn
    omega
  have child := frame_sub (frame.agree changed) childFits
  obtain ⟨entry, root, header, writes, reference⟩ := partition.at_prologue_entry unit hardware accepted duties
    vacant ⟨site.fn, site.args⟩ declared alive unentered initial unchanged codeAfter child env depth
  let reads := imagePrologueReads output site.thread site.fn
  let actual := before.ms.1.view site.thread
  have sameReads : entry.reads = reads := by
    simp only [ImageProloguePhase.reads, root, reads]
  have scope := maskMemory_agreement reads entry.writes actual (fun _ hit => .inl (writes ▸ hit))
  obtain ⟨firstCount, first⟩ := site.scoped_call_reference code frame args (unit.start_arguments_valid declared)
  have first' : @IRReference kernel.withoutSyscalls firstCount site.entry (maskMemory reads entry.writes actual)
      target entry.reference := by
    rw [reference, writes]
    exact first
  obtain ⟨_, rest⟩ := entry.running
  let append := @IRReference.append kernel.withoutSyscalls
  let reached : ImageProloguePhase output E site.thread (.next site.entry) actual state :=
    { entry with
      reference := maskMemory reads entry.writes actual
      running := ⟨_, append first' rest⟩
      blind := .next _
      readable := fun byte granted => Eq.mpr (congrFun sameReads byte) (scope.2.1 byte granted)
      writable := fun byte granted => ⟨Eq.mpr (congrFun sameReads byte) (scope.2.2 byte granted).1,
        (scope.2.2 byte granted).2⟩
      agrees := by rw [show imagePrologueReads output site.thread entry.root.1 = reads from sameReads]; exact scope.1 }
  refine ⟨memory, run, changed, reached, root, ?_, ?_⟩
  · change entry.header _ = _
    rw [header]
    exact returnPC
  · change entry.header _ = _
    rw [header]
    exact caller

/-- Enter the verified call and prologue region on the actual scheduler
    step that decodes the first instruction of the installed root stub. -/
theorem ImageIRState.decode_start_stub [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {history before state body} (matched : ImageIRState output E O history before state)
    (unit : ImageModelUnit output E) (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E output.fsA.1 output.lsA.1 output.csA.1 = true)
    (duties : StartPflicht E) (site : ImageStartSite output)
    (declared : E.starts[site.thread]? = some ⟨site.fn, site.args⟩)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history before state body (ImagePendingRoot output E history state))
    (vacant : body[site.thread]? = some none)
    (unentered : state.m.faeden site.thread = (imageSourceStart E).m.faeden site.thread)
    (initial : RootContractsAtStart E site.fn state.m.speicher)
    (running : before.ths[site.thread]? = some (some (.next site.entry)))
    (stub : ImageRootPhase output E history (before.ms.1.view site.thread) site.thread (.next site.entry) state) :
    let after : Cfg imageTSO (Res T) := ⟨before.ms, before.ths.set site.thread (some (IR.step site.entry))⟩
    ProcessStep imageTSO actI before [] after ∧ ImageIRState output E O history after state := by
  intro after
  obtain ⟨_, _, _, phase, _, _, _⟩ :=
    matched.call_reference_at_root unit hardware accepted duties site declared partition vacant
      unentered initial running stub
  rcases partition.prologue_decode vacant running phase with ⟨boundary, _⟩ | ⟨step, next⟩
  · have equalFrame : site.entry.fp = slot site.entry.fp (BitVec.ofNat 64 FB) := congrArg T.fp boundary
    have zero : (0 : W) = BitVec.ofNat 64 FB * 8 := (BitVec.add_right_inj site.entry.fp).mp
      ((BitVec.add_zero _).trans equalFrame)
    exact ((by decide : (0 : W) ≠ BitVec.ofNat 64 FB * 8) zero).elim
  · exact ⟨step, matched.stutter (.ofStep step) rfl ⟨body, next⟩⟩

end Gabbro.Stage0
