module

public import Core.Lang.M0a.Proofs.NonVacuous.Tidy.Base
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Base

/-
  The run of the first thread that is computed on one quiet hardware is one on every hardware that answers the
  instructions of the program alike: the steps of a run of plain events look at nothing else.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- What the instructions of a program without keys and hashes see of the hardware is the same. -/
structure SameSteps (hw hw' : S.SHw) : Prop where
  limit : hw'.bufLimit = hw.bufLimit
  split : hw'.splitDetect = hw.splitDetect
  back : hw'.retAddr = hw.retAddr
  flags : hw'.rflags = hw.rflags
  told : hw'.freeTold = hw.freeTold

/-- The instruction computes with no key and no hash. -/
def keylessI : S.SInstr → Bool
  | .hash .. | .mac .. => false
  | _ => true

section carry

variable {hw hw' : S.SHw} {code : Nat → Option S.SInstr} {os : S.Os} {s s' : S.SState} {e : S.SEv}

theorem exec_carry (A : SameSteps hw hw') {n : Nat} {m m' : S.Bytes} {t t' : S.Thread} {i : S.SInstr}
    (hi : keylessI i = true) (h : S.Exec hw n m t i t' m') : S.Exec hw' n m t i t' m' := by
  cases h with
  | setcc d cc v h1 h2 => exact .setcc d cc v h1 fun h => h2 (by rw [← A.told]; exact h)
  | hash | mac => cases hi
  | div s free h1 h2 => exact .div s free h1 h2
  | jccTaken _ _ h => exact .jccTaken _ _ h
  | jccNext _ _ h => exact .jccNext _ _ h
  | locked _ _ _ _ h => exact .locked _ _ _ _ h
  | mfence h => exact .mfence h
  | _ => constructor

theorem call_carry (A : SameSteps hw hw') {k r : Nat} {t : S.Thread} {ps : List S.Pending} :
    S.callState os hw' s k t r ps = S.callState os hw s k t r ps := by
  unfold S.callState
  rw [A.back, A.flags]

theorem step_carry (A : SameSteps hw hw') (hk : ∀ a i, code a = some i → keylessI i = true)
    (h : S.SStep code os hw s e s') (hp : plainEv e = true) : S.SStep code os hw' s e s' := by
  cases h with
  | exec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact .exec h1 h2 h3 h4 h5 (exec_carry A (hk _ _ h4) h6) (by rw [A.limit]; exact h7) h8
      (by rw [A.split]; exact h9) h10
  | drain h1 h2 => exact .drain h1 h2
  | call h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    rw [← call_carry A]
    exact .call h1 h2 h3 h4 h5 (by rw [A.limit]; exact h6) h7 h8 h9 h10 h11 h12
  | _ => cases hp

theorem run_carry {img : S.SImage} (A : SameSteps hw hw') (hk : ∀ a i, img.code a = some i → keylessI i = true)
    {tr : S.STrace} (h : S.SRun img os hw s tr s') (hp : ∀ q ∈ tr, plainEv q.2 = true) :
    S.SRun img os hw' s tr s' := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih =>
    exact .cons (step_carry A hk h (hp _ List.mem_cons_self)) (ih fun q hq => hp q (List.mem_cons_of_mem _ hq))

end carry

theorem calm_steps (p : String) (f : Bool) : SameSteps tidyHw (calmHw p f) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The computed run on calm hardware. -/
theorem Stance.calm {p : String} {tr : S.STrace} {s : S.SState} {m : Cells} {t : S.Thread} (H : Stance p tr s m t)
    (hp : ∀ q ∈ tr, plainEv q.2 = true) (hk : ∀ a i, (stage.simage p).code a = some i → keylessI i = true) (f : Bool) :
    S.Runs (stage.simage p) (textHost p) (calmHw p f) tr := by
  refine ⟨⟨s, run_carry (calm_steps p f) hk H.run hp⟩, fun i s c a v h => ?_, fun i s c a h => ?_⟩ <;>
    cases hp _ (List.mem_of_getElem? h)

end Gabbro.Core.Lang.M0a
