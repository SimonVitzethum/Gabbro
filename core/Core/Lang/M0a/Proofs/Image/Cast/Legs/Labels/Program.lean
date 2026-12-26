module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Labels.Legs
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Program

/-
  The first instructions of a program that starts contexts write every register and the flags, from constants.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog} (hp : p.Ok) (hc : p.code.alone = false)

include hp hc in
/-- Context `0` clears what a start left. -/
theorem main_wiping : Wiping (p.part 0) S.Taint.start 0 := by
  have h : ∀ {j x}, (p.code.lead p.code.yard ++ p.code.image p.code.sizeReg ⟨(ownEnd p.code.words).mark,
      some p.code.yard⟩ p.code.tmp (p.code.lead p.code.yard).length)[j]? = some x → (p.part 0).code j = some x :=
    fun h => hp.code_main hc h
  generalize p.code.image p.code.sizeReg ⟨(ownEnd p.code.words).mark, some p.code.yard⟩ p.code.tmp
    (p.code.lead p.code.yard).length = c at h
  generalize p.code.yard = y at h
  refine ⟨⟨nofun, nofun, fun _ => rfl, fun _ => rfl, rfl⟩, ?_⟩
  refine .const (d := .rax) (h rfl) (.const (d := .rcx) (h rfl) (.const (d := .rdx) (h rfl) (.const (d := .rbx) (h rfl)
    (.const (d := .rbp) (h rfl) (.const (d := .rsp) (h rfl) (.const (d := .rsi) (h rfl) (.const (d := .rdi) (h rfl)
    (.const (d := .r8) (h rfl) (.const (d := .r9) (h rfl) (.const (d := .r10) (h rfl) (.const (d := .r11) (h rfl)
    (.const (d := .r12) (h rfl) (.const (d := .r13) (h rfl) (.const (d := .r14) (h rfl) (.const (d := .r15) (h rfl)
    (.cmp (a := .rax) (b := .rax) (h rfl) rfl rfl (.clean (fun q => ?_) rfl)))))))))))))))))
  cases q <;> rfl

end Gabbro.Core.Lang.M0a.OnS
