module

public import Core.Trusted.Proofs.K3.M1.RefS.Tag
public import Core.Trusted.Proofs.K3.M1.RefS.DeclWF

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sImageList` refuters for the `Secure` indices (NV:235, indices `0` and `1`):
  the gadget takes an input answer into `rax`, copies it to the output payload
  register and outputs it; with the answer labelled `1` the observer at level
  `0` sees the payload, so no run with the answer zeroed can stand for the run
  that received `1`.
-/

/-- The phase of the single thread of the input-to-output gadget, with the input
    answer seen on the way (`seen`). -/
def InOutPhase (t : S.Thread) (seen : Option Nat) : Prop :=
  (t.rip = 0 ∧ t.reg .rax = 0 ∧ t.reg .rdx = 0 ∧ t.reg .rdi = 0 ∧
    t.blocked = false ∧ t.buf = [] ∧ seen = none) ∨
  (t.rip = 1 ∧ t.reg .rax = 0 ∧ t.reg .rdx = 0 ∧ t.reg .rdi = 0 ∧
    t.blocked = false ∧ t.buf = [] ∧ seen = none) ∨
  (t.rip = 1 ∧ t.reg .rax = 0 ∧ t.reg .rdx = 0 ∧ t.reg .rdi = 0 ∧
    t.blocked = true ∧ t.buf = [] ∧ seen = none) ∨
  (∃ r', t.rip = 2 ∧ t.reg .rax = S.word r' ∧ t.reg .rdx = 0 ∧ t.reg .rdi = 0 ∧
    t.blocked = false ∧ t.buf = [] ∧ seen = some r') ∨
  (∃ r', t.rip = 3 ∧ t.reg .rax = S.word r' ∧ t.reg .rdx = S.word r' ∧ t.reg .rdi = 0 ∧
    t.blocked = false ∧ t.buf = [] ∧ seen = some r') ∨
  (∃ r', t.rip = 4 ∧ t.reg .rax = 1 ∧ t.reg .rdx = S.word r' ∧ t.reg .rdi = 0 ∧
    t.blocked = false ∧ t.buf = [] ∧ seen = some r') ∨
  (∃ r', t.rip = 5 ∧ seen = some r')

/-- The single-thread state of the input-to-output gadget in a given phase. -/
def InOutState (s : S.SState) (seen : Option Nat) : Prop :=
  ∃ t, (∀ j, s.threads j = if j = 0 then some t else none) ∧ InOutPhase t seen

/-- The calling thread after a system call: the host's registers on the caller's
    registers, the answer in `rax`, return address and flags in `rcx`/`r11`. -/
theorem callState_thread {os : S.Os} {hw : S.SHw} {s : S.SState} {k : Nat} {t : S.Thread}
    {r : Nat} {ps : List S.Pending} (hk : s.threads k = some t) :
    (S.callState os hw s k t r ps).threads k =
      some { ((({ t with
            reg := fun q => S.word (os.callRegs (t.reg .rax) t.args t.reg t.flags q),
            flags := os.callFlags (t.reg .rax) t.args t.reg t.flags }.set .rax r).set .rcx
          (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next with
        buf := (match os.maps (t.reg .rax) t.args r with
          | some _ => [] | none => t.buf ++ ps),
        done := os.exits (t.reg .rax), blocked := false } := by
  unfold S.callState
  simp only [↓reduceIte]
  rfl

end Gabbro.Core.Goal.M1.RefS
