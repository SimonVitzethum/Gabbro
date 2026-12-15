module

public import Core.Trusted.Proofs.K3.M1.Programs2
public import Core.Trusted.Proofs.K3.S.ImageS

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The S templates of the probabilistic programs (`p_ends`, `p_term`, `p_priv`, `p_guess`;
  assignment K3-W9): each whole text is one form, and its template mirrors the body with
  register-only instructions. Input call `0` asks the question in `rdi` and answers in `rax`;
  output call `1` sends the payload in `rdx` on channel `rdi` as an answer to `rsi`, with the
  empty range `[r10, r10 + r8)`; exit call `4` ends the thread. Saved answers live in
  `r12`/`r13`/`r14`, which every call keeps. The main theorems here are stated for an arbitrary
  model `M` under the (S) assumptions on its rules for the program in question.
-/

/-- Relocating by offset `0` changes no instruction. -/
theorem reloc_zero (i : S.SInstr) : i.reloc 0 = i := by
  cases i <;> simp only [S.SInstr.reloc, Nat.add_zero]

/-- Mapping relocation by `0` over a template is the identity. -/
theorem map_reloc_zero (t : List (S.SInstr × Option S.SOp)) :
    t.map (fun x => (x.1.reloc 0, x.2)) = t := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, ih]
      rw [reloc_zero]

/-- The code of a single-form program is its template. -/
theorem rules_code_single {R : S.Rules} {p : String} {t : List (S.SInstr × Option S.SOp)}
    (hf : R.forms p = [p]) (ht : R.template p = t) : R.code p = t := by
  simp only [S.Rules.code, S.layout, hf, ht, map_reloc_zero, List.append_nil]

/-- The image code of a single-form program, read off its template. -/
theorem image_code_of {M : CodeModel} {p : String} {t : List (S.SInstr × Option S.SOp)}
    (hf : M.srules.forms p = [p]) (ht : M.srules.template p = t) :
    ∀ a, (M.simage p).code a = (t[a]?).map Prod.fst := by
  intro a
  show (((M.srules.code p)[a]?).map Prod.fst) = (t[a]?).map Prod.fst
  rw [rules_code_single hf ht]

/-- The context map of a single-form program with no entry lines: address `0` alone. -/
theorem sdeclOf_ctxOf_single {M : CodeModel} {p : String}
    (he : entriesOfText p = []) :
    ∀ a, (M.sdeclOf p).ctxOf a = if a = 0 then some 0 else none := by
  intro a
  simp only [CodeModel.sdeclOf, S.Rules.ctxOf, he, List.find?_nil, Option.map_none]

/-- The host contract of a program selecting the generic contract (os `0`) and declaring no
    durable region. -/
theorem scontract_generic {M : CodeModel} {p : String}
    (hos : osOfText p = 0) (hdur : durableOfText p = none) :
    (M.scontract p).io = S.genericContract.io ∧
    (M.scontract p).spawnCall = 3 ∧ (M.scontract p).exitCall = 4 ∧
    (∀ x, (M.scontract p).persistent x = false) := by
  show (M.scontract p).io = S.genericContract.io ∧ _
  unfold CodeModel.scontract
  rw [hos, hdur]
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- The template of `p_ends`: ask question `0` once, branch to the sending loop at address `9`
    when the answer is `1`, otherwise exit. -/
def endsTemplate : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
   (S.SInstr.movRR .r12 .rax, none), (S.SInstr.movRI .rbx 1, none),
   (S.SInstr.cmp .rax .rbx, none), (S.SInstr.jcc .e 9, none),
   (S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none),
   (S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
   (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r10 0, none),
   (S.SInstr.movRI .r8 0, none), (S.SInstr.movRI .rax 1, none),
   (S.SInstr.syscall, none), (S.SInstr.jmp 9, none)]

/-- The template of `p_term`: ask question `0` once into `r12`, then count with `r13` up to the
    limit `10` in `rbx`, exiting at once on the answer `1` and otherwise at address `13`. -/
def termTemplate : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
   (S.SInstr.movRR .r12 .rax, none), (S.SInstr.movRI .rbx 10, none),
   (S.SInstr.movRI .r13 0, none), (S.SInstr.movRI .r14 1, none),
   (S.SInstr.cmp .r12 .r14, none), (S.SInstr.jcc .e 13, none),
   (S.SInstr.alu .add .r13 .r14, none), (S.SInstr.movRR .r15 .rbx, none),
   (S.SInstr.alu .sub .r15 .r13, none), (S.SInstr.jcc .ne 7, none),
   (S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)]

/-- The template of `p_priv`: ask questions `1`, `2`, `0` into `r12`, `r13`, `r14`, send
    `r12 ∧ (r14 ∨ r13)` once, then exit. -/
def privTemplate : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rdi 1, none), (S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
   (S.SInstr.movRR .r12 .rax, none),
   (S.SInstr.movRI .rdi 2, none), (S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
   (S.SInstr.movRR .r13 .rax, none),
   (S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
   (S.SInstr.movRR .r14 .rax, none),
   (S.SInstr.movRR .r15 .r13, none), (S.SInstr.alu .or .r15 .r14, none),
   (S.SInstr.alu .and .r12 .r15, none),
   (S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
   (S.SInstr.movRR .rdx .r12, none), (S.SInstr.movRI .r10 0, none),
   (S.SInstr.movRI .r8 0, none), (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none),
   (S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)]

/-- The template of `p_guess`: ask questions `0`, `1` into `r12`, `r13`, send their xor once,
    then exit. -/
def guessTemplate : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
   (S.SInstr.movRR .r12 .rax, none),
   (S.SInstr.movRI .rdi 1, none), (S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
   (S.SInstr.movRR .r13 .rax, none),
   (S.SInstr.movRR .r15 .r12, none), (S.SInstr.alu .xor .r15 .r13, none),
   (S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
   (S.SInstr.movRR .rdx .r15, none), (S.SInstr.movRI .r10 0, none),
   (S.SInstr.movRI .r8 0, none), (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none),
   (S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)]

/-- The image code of `p_ends` under the (S) assumptions. -/
theorem ends_image_code {M : CodeModel}
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate) :
    ∀ a, (M.simage p_ends).code a = (endsTemplate[a]?).map Prod.fst :=
  image_code_of hf ht

/-- The image code of `p_term` under the (S) assumptions. -/
theorem term_image_code {M : CodeModel}
    (hf : M.srules.forms p_term = [p_term]) (ht : M.srules.template p_term = termTemplate) :
    ∀ a, (M.simage p_term).code a = (termTemplate[a]?).map Prod.fst :=
  image_code_of hf ht

/-- The image code of `p_priv` under the (S) assumptions. -/
theorem priv_image_code {M : CodeModel}
    (hf : M.srules.forms p_priv = [p_priv]) (ht : M.srules.template p_priv = privTemplate) :
    ∀ a, (M.simage p_priv).code a = (privTemplate[a]?).map Prod.fst :=
  image_code_of hf ht

/-- The image code of `p_guess` under the (S) assumptions. -/
theorem guess_image_code {M : CodeModel}
    (hf : M.srules.forms p_guess = [p_guess]) (ht : M.srules.template p_guess = guessTemplate) :
    ∀ a, (M.simage p_guess).code a = (guessTemplate[a]?).map Prod.fst :=
  image_code_of hf ht

/-- The instruction of the image of `p_ends` at each address, under the (S) assumptions. -/
theorem ends_code_table {M : CodeModel}
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate) :
    ∀ a, (M.simage p_ends).code a =
      if a = 0 then some (.movRI .rdi 0)
      else if a = 1 then some (.movRI .rax 0)
      else if a = 2 then some .syscall
      else if a = 3 then some (.movRR .r12 .rax)
      else if a = 4 then some (.movRI .rbx 1)
      else if a = 5 then some (.cmp .rax .rbx)
      else if a = 6 then some (.jcc .e 9)
      else if a = 7 then some (.movRI .rax 4)
      else if a = 8 then some .syscall
      else if a = 9 then some (.movRI .rdi 0)
      else if a = 10 then some (.movRI .rsi 0)
      else if a = 11 then some (.movRI .rdx 0)
      else if a = 12 then some (.movRI .r10 0)
      else if a = 13 then some (.movRI .r8 0)
      else if a = 14 then some (.movRI .rax 1)
      else if a = 15 then some .syscall
      else if a = 16 then some (.jmp 9)
      else none := by
  intro a
  rw [ends_image_code hf ht]
  by_cases h0 : a = 0
  · subst h0; simp only [endsTemplate, ↓reduceIte, List.getElem?_cons_zero, Option.map_some]
  by_cases h1 : a = 1
  · subst h1; simp only [endsTemplate, h0, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
  by_cases h2 : a = 2
  · subst h2; simp only [endsTemplate, h0, h1, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
  by_cases h3 : a = 3
  · subst h3; simp only [endsTemplate, h0, h1, h2, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
  by_cases h4 : a = 4
  · subst h4; simp only [endsTemplate, h0, h1, h2, h3, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
  by_cases h5 : a = 5
  · subst h5; simp only [endsTemplate, h0, h1, h2, h3, h4, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
  by_cases h6 : a = 6
  · subst h6; simp only [endsTemplate, h0, h1, h2, h3, h4, h5, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  by_cases h7 : a = 7
  · subst h7; simp only [endsTemplate, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  by_cases h8 : a = 8
  · subst h8; simp only [endsTemplate, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  by_cases h9 : a = 9
  · subst h9; simp only [endsTemplate, h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  by_cases h10 : a = 10
  · subst h10; simp only [endsTemplate, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  by_cases h11 : a = 11
  · subst h11; simp only [endsTemplate, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  by_cases h12 : a = 12
  · subst h12; simp only [endsTemplate, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  by_cases h13 : a = 13
  · subst h13; simp only [endsTemplate, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  by_cases h14 : a = 14
  · subst h14; simp only [endsTemplate, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  by_cases h15 : a = 15
  · subst h15; simp only [endsTemplate, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  by_cases h16 : a = 16
  · subst h16; simp only [endsTemplate, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  · have hnone : (endsTemplate)[a]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        simp only [endsTemplate, List.length_cons, List.length_nil]
        omega)
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      ↓reduceIte, hnone, Option.map_none]

/-- The lengths of the four templates. -/
theorem endsTemplate_length : endsTemplate.length = 17 := by
  simp only [endsTemplate, List.length_cons, List.length_nil]
theorem termTemplate_length : termTemplate.length = 15 := by
  simp only [termTemplate, List.length_cons, List.length_nil]
theorem privTemplate_length : privTemplate.length = 24 := by
  simp only [privTemplate, List.length_cons, List.length_nil]
theorem guessTemplate_length : guessTemplate.length = 19 := by
  simp only [guessTemplate, List.length_cons, List.length_nil]

end Gabbro.Core.Goal.M1
