module

public import Stage0.Senke.Bild.Ruf.StartSite
public import Stage0.Senke.Bild.Mehr.Ort.IRCorrectness
import Stage0.Senke.Bild.Ruf.PrologueContinuation
import Stage0.Senke.Rueckkehr.Calla

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options}

/-- The installed start stub has a host-free reference through its
    depth initialization and call, ending at the exact relocated callee. -/
theorem ImageStartSite.call_reference [kernel : Kern] {output : Emitted src reserve options}
    (site : ImageStartSite output) {memory : Mem}
    (loaded : BytesAt memory codeBase (output.image.code.flatMap encII))
    (frame : FrameOK memory site.entry.fp output.image.Ks)
    (args : WordsAt memory site.entry.fp (FB + FB) (encodeEnv output.image.Y site.args))
    (valid : ∀ τ (x : Var ((declOf output.compiled.unit).params site.fn) τ),
      ValueValid output.image.Y τ (site.args.get x)) :
    let child := slot site.entry.fp (BitVec.ofNat 64 FB)
    let entry : T := ⟨BitVec.ofNat 64 (output.image.A site.fn), child⟩
    ∃ finish, @Star kernel.withoutSyscalls site.entry memory entry finish ∧
      Agree site.entry.fp 0 output.image.Ks memory finish ∧
      finish.rd64 (slot child (BitVec.ofNat 64 0)) = some (site.pc + BitVec.ofNat 64 (16 * 5)) ∧
      finish.rd64 (slot child (BitVec.ofNat 64 1)) = some site.entry.fp ∧
      finish.rd64 (slot child (BitVec.ofNat 64 2)) = some (BitVec.ofNat 64 output.image.depth) ∧
      EnvAt output.image.Y finish child site.args := by
  intro child entry
  let fp := site.entry.fp
  let depth := output.image.depth
  let call := callTail output.image.A site.fn FB
  let first : List II := [ci 1 2 ((depth + 1 : Nat) : Int) 0]
  let tail := startExitC site.fn site.exit site.keep
  obtain ⟨stub, two, depthFits, room, small⟩ := site.stub loaded
  obtain ⟨_, _, _, _, _, targetFits⟩ := output.relocated_function_code loaded site.fn
  have installed : CodeAt memory site.pc (first ++ (call ++ tail)) := by
    simpa only [first, call, tail, depth, startC, List.append_assoc] using stub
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
  obtain ⟨finish, run, writes, returned, caller, remaining, actualArgs⟩ :=
    enter (indirect := false) (A := output.image.A) (f := site.fn) (F := FB)
      (codeAt_left ((codeAt_right installed).agree changed afterFirst)) callFar (frame.agree changed)
      small (Nat.le_refl _) (Nat.le_refl _) fits targetFits depthStored env (by simp)
  have returnAddress : site.pc + BitVec.ofNat 64 (16 * first.length) + BitVec.ofNat 64 (16 * 4) =
      site.pc + BitVec.ofNat 64 (16 * 5) := by rw [BitVec.add_assoc]; rfl
  rw [returnAddress] at returned
  have completed : @Star kernel.withoutSyscalls site.entry memory entry finish := by
    letI : Kern := kernel.withoutSyscalls
    exact initialized.trans run
  exact ⟨finish, completed, changed.trans (writes.mono (Nat.zero_le _)),
    returned, caller, remaining, actualArgs⟩

/-- The reference for the emitted stub produces an exact initial
    prologue certificate, using the live source world and original
    serialized arguments of that root. -/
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
      ∃ reached : ImageProloguePhase output E site.thread (.next target) memory state,
        reached.root = ⟨site.fn, site.args⟩ ∧
        reached.header ⟨0, by decide⟩ = some (site.pc + BitVec.ofNat 64 (16 * 5)) ∧
        reached.header ⟨1, by decide⟩ = some site.entry.fp := by
  intro target
  have alive := (matched.slots.1 site.thread).2 (List.getElem?_eq_some_iff.mp running).1
  have pastLoader : (Res.next site.entry : Res T) ≠ t4 := by intro same; cases same
  obtain ⟨code, frame, args⟩ := phase.payload declared (.inr pastLoader)
  obtain ⟨memory, run, changed, returnPC, caller, depth, env⟩ :=
    site.call_reference code frame args (unit.start_arguments_valid declared)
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
  obtain ⟨entry, root, header⟩ := partition.at_prologue_entry unit hardware accepted duties
    vacant ⟨site.fn, site.args⟩ declared alive unentered initial unchanged codeAfter child env depth
  refine ⟨memory, run, changed, entry, root, ?_, ?_⟩
  · rw [header]
    exact returnPC
  · rw [header]
    exact caller

end Gabbro.Stage0
