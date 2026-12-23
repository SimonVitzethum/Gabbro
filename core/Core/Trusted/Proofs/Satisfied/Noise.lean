module

public import Core.Trusted.Proofs.Satisfied.Hardware
public import Core.Trusted.Proofs.Platform.PlayRuns
public import Core.Trusted.Proofs.Decl.PrintDeclText

/-!
  The text and the image of the noisy release: context `0` asks the private question `0`, asks the random question `1`,
  sends the low bit of the sum of both answers on channel `0`, as a declared release, and ends. The low bit of the
  random answer is one with probability three quarters, so either bit sent is at most three times as likely under one
  private answer as under another (`privacy 0 3 1`), and the bit sent leaves two random answers possible, so nobody who
  sees it guesses the random answer with probability above one half (`guess 1 1 2 2`).
-/

@[expose] public section

namespace Gabbro.Core.Satisfied

open Gabbro.Core.Goal
open Gabbro.Core.Ref (DeclLine)
open Gabbro.Core.S (LoneAct Lone Play)

/-- The declarations of the text. Party `1` receives channel `0` and is cleared for nothing secret. -/
def noisyDs : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 9, .row 12, .row 13, .row 15, .row 17, .row 18, .row 19, .row 21, .row 22, .row 24,
    .row 25, .row 26, .row 27, .row 31, .row 32, .os 1, .outside 1 0, .channel 0 1 0, .release 0 0, .sends 0 [0],
    .asks 0 [0, 1], .domain 0 1, .level 1 1, .label 0 1, .label 1 1, .privacy 0 3 1, .random 1 [1, 3, 1, 3],
    .guess 1 1 2 2]

/-- The text. -/
@[irreducible] def noisyText : String := Ref.printDeclText noisyDs

theorem noisy_lines : Ref.declLines noisyText = noisyDs := by
  unfold noisyText
  refine Ref.declLines_printDeclText fun d hd => ?_
  simp only [noisyDs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact True.intro | exact List.cons_ne_nil _ _

/-- The code of S: the calls are `0` (ask), `1` (send) and `4` (end). -/
def noisyCode : List (S.SInstr × Option S.SOp) :=
  [(.movRI .rax 0, none), (.movRI .rdi 0, none), (.syscall, none), (.movRR .rbx .rax, none), (.movRI .rax 0, none),
    (.movRI .rdi 1, none), (.syscall, none), (.movRR .rdx .rax, none), (.alu .add .rdx .rbx, none),
    (.movRI .rax 1, none), (.alu .and .rdx .rax, none), (.movRI .rdi 0, none), (.movRI .rsi 0, none),
    (.movRI .r10 0, none), (.movRI .r8 0, none), (.syscall, some .released), (.movRI .rax 4, none), (.syscall, none)]

/-- The core text the image stands for: both questions, the low bit of the sum of both answers, the release. The two
    conjuncts on S read only the text, its declarations and its image. -/
def noisyInstrs : List Ref.Instr :=
  [.const 0 0, .ask 0, .take 1 0, .msgPayload 2 1, .const 3 1, .ask 3, .take 4 3, .msgPayload 5 4, .arith .add 6 5 2,
    .arith .land 6 6 3, .send 0 6 0 0 true none, .stop]

/-- A model that accepts this text and carries its code and its image. -/
def noisyModel : CodeModel where
  elaborate _ := ⟨fun pc => noisyInstrs[pc]?, fun _ => 0⟩
  accepts p := p == noisyText
  siteOf _ _ := none
  srules := ⟨fun p => [p], fun _ => noisyCode⟩

theorem noisy_accepted : noisyModel.accepts noisyText = true := beq_self_eq_true _

theorem noisy_os : Ref.osOfText noisyText = 1 := by
  rw [Ref.osOfText, noisy_lines]
  rfl

theorem noisy_rows : Ref.rowsOfText noisyText =
    [3, 5, 7, 9, 12, 13, 15, 17, 18, 19, 21, 22, 24, 25, 26, 27, 31, 32, 29, 30] := by
  rw [Ref.rowsOfText, noisy_lines]
  rfl

theorem noisy_kept : ∀ i ∈ Ref.rowsOfText noisyText, Kept i := by
  rw [noisy_rows]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> exact ⟨nofun, nofun, nofun⟩

theorem noisy_durable : Ref.durableOfText noisyText = none := by
  rw [Ref.durableOfText, noisy_lines]
  rfl

theorem noisy_contract : noisyModel.scontract noisyText = { S.blindContract with
    persistent := fun _ => false, freshRandom := true, fairSched := true,
    zeroesMaps := true, signals := false, clock := false, loaded := [] } := by
  have hl : noisyModel.loaded noisyText = [] := rfl
  have h1 : (S.osCatalogue 1).getD S.genericContract = S.blindContract := rfl
  have h2 : [3, 5, 7, 9, 12, 13, 15, 17, 18, 19, 21, 22, 24, 25, 26, 27, 31, 32, 29, 30].contains 17 = true := rfl
  have h3 : [3, 5, 7, 9, 12, 13, 15, 17, 18, 19, 21, 22, 24, 25, 26, 27, 31, 32, 29, 30].contains 19 = true := rfl
  have h4 : [3, 5, 7, 9, 12, 13, 15, 17, 18, 19, 21, 22, 24, 25, 26, 27, 31, 32, 29, 30].contains 31 = true := rfl
  have h5 : [3, 5, 7, 9, 12, 13, 15, 17, 18, 19, 21, 22, 24, 25, 26, 27, 31, 32, 29, 30].contains 22 = true := rfl
  have h6 : [3, 5, 7, 9, 12, 13, 15, 17, 18, 19, 21, 22, 24, 25, 26, 27, 31, 32, 29, 30].contains 28 = false := rfl
  simp only [CodeModel.scontract, contractOf, noisy_os, noisy_rows, noisy_durable, hl, h1, h2, h3, h4, h5, h6,
      Bool.not_true]

/-- The image, for the declarations `D`. -/
def noisyImg (D : S.SDecl) : S.SImage :=
  ⟨fun a => (noisyCode[a]?).map Prod.fst, fun a => (noisyCode[a]?).bind Prod.snd, D, S.blindContract.io, [], true,
    false⟩

/-- What the runs use of the declarations. -/
structure NoisyDecl (D : S.SDecl) : Prop where
  label : ∀ q, q < 2 → D.qlabel q = 1
  random : ∀ q, D.random q = if 1 = q then [1, 3, 1, 3] else []

theorem noisy_image : noisyModel.simage noisyText = noisyImg (noisyModel.sdeclOf noisyText) := by
  rw [simage_eq noisyModel noisyText (l := noisyCode) rfl, noisy_contract]
  rfl

theorem noisy_decl : NoisyDecl (noisyModel.sdeclOf noisyText) := by
  obtain ⟨-, h1, h2, -, -⟩ := image_reads noisyModel noisy_lines
  rw [noisy_image] at h1 h2
  refine ⟨fun q hq => (congrFun h1 q).trans ?_, congrFun h2⟩
  match q, hq with
  | 0, _ => rfl
  | 1, _ => rfl

/-- The declared bounds: the private answer changes no probability by more than a factor three, and nobody guesses the
    random one with more than one half. -/
theorem noisy_bounds : (noisyModel.sdeclOf noisyText).privacy 0 = some (3, 1) ∧
    (noisyModel.sdeclOf noisyText).guess 1 = some (1, 2, 2) := by
  obtain ⟨-, -, -, h3, h4⟩ := image_reads noisyModel noisy_lines
  rw [noisy_image] at h3 h4
  exact ⟨congrFun h3 0, congrFun h4 1⟩

/-- The host the witnesses run under. -/
def noisyOs : S.Os := S.blindOs { S.blindContract with
  persistent := fun _ => false, freshRandom := true, fairSched := true, zeroesMaps := true, signals := false,
  clock := false, loaded := [] }

theorem noisy_osOk : S.OsOk (noisyModel.scontract noisyText) noisyOs := by
  rw [noisy_contract]
  exact S.osOk_blindOs _ _ _ _ _ _ _

end Gabbro.Core.Satisfied
