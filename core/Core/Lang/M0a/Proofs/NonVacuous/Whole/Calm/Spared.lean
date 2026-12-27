module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Base

/-
  A run in which no fault of memory comes is one on the same hardware without such faults: no other step asks whether
  the hardware has them.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

section spared

variable {hw : S.SHw} {code : Nat → Option S.SInstr} {os : S.Os}

theorem exec_spared (f : Bool) {n : Nat} {m m' : S.Bytes} {t t' : S.Thread} {i : S.SInstr}
    (h : S.Exec hw n m t i t' m') : S.Exec { hw with faults := f } n m t i t' m' := by
  cases h with
  | setcc d cc v h1 h2 => exact .setcc d cc v h1 h2
  | div s free h1 h2 => exact .div s free h1 h2
  | jccTaken _ _ h => exact .jccTaken _ _ h
  | jccNext _ _ h => exact .jccNext _ _ h
  | locked _ _ _ _ h => exact .locked _ _ _ _ h
  | mfence h => exact .mfence h
  | hash d a b u => exact S.Exec.hash (hw := { hw with faults := f }) d a b u
  | mac d k a u => exact S.Exec.mac (hw := { hw with faults := f }) d k a u
  | _ => constructor

theorem fits_spared (f : Bool) {samp : Option Nat → S.Src → Option Nat} {n : Nat} {m : S.Bytes} {t : S.Thread}
    {ch : S.SpecStep} (h : ch.Fits code hw samp n t m) : ch.Fits code { hw with faults := f } samp n t m := by
  cases ch with
  | exec u =>
    obtain ⟨i, t', m', h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨i, t', m', h1, h2, h3, h4, exec_spared f h5, h6⟩
  | _ => exact h

theorem transient_spared (f : Bool) {samp : Option Nat → S.Src → Option Nat} {n : Nat} {m : S.Bytes} {t : S.Thread}
    {sc : List S.SpecStep} {obs : List (Nat × Nat × Nat)} (h : S.Transient code hw samp n t m sc obs) :
    S.Transient code { hw with faults := f } samp n t m sc obs := by
  induction h with
  | stop => exact .stop _ _
  | exec h1 h2 h3 h4 h5 h6 _ ih =>
    exact .exec h1 h2 h3 h4 (exec_spared (hw := { hw with freeTold := fun _ _ => false }) f h5) h6 ih
  | redirect h1 _ ih => exact .redirect h1 ih
  | sls h1 _ ih => exact .sls h1 ih
  | branch h1 h2 _ ih => exact .branch h1 h2 ih
  | bypass nb h1 h2 h3 _ ih => exact .bypass nb h1 h2 h3 ih
  | skip h1 _ ih => exact .skip h1 ih
  | sample src free v h1 h2 h3 h4 _ ih => exact .sample src free v h1 h2 h3 h4 ih
  | lockedBuf h1 h2 _ ih => exact .lockedBuf h1 h2 ih
  | clflush h1 h2 _ ih => exact .clflush h1 h2 ih
  | divFault qs vs q v h1 h2 h3 h4 h5 h6 _ ih => exact .divFault qs vs q v h1 h2 h3 h4 h5 h6 ih
  | pastCall h1 _ ih => exact .pastCall h1 ih
  | squash h1 => exact .squash fun h => h1 (fits_spared (hw := { hw with faults := f }) hw.faults h)
  | lockedSample src v h1 h2 h3 h4 _ ih => exact .lockedSample src v h1 h2 h3 h4 ih

theorem step_spared (f : Bool) {s s' : S.SState} {e : S.SEv} (h : S.SStep code os hw s e s')
    (he : ∀ a v, e ≠ .fault a v) : S.SStep code os { hw with faults := f } s e s' := by
  cases h with
  | exec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .exec h1 h2 h3 h4 h5 (exec_spared f h6) h7 h8 h9 h10
  | drain h1 h2 => exact .drain h1 h2
  | call h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    exact S.SStep.call (hw := { hw with faults := f }) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | flush h1 h2 h3 h4 h5 h6 => exact .flush h1 h2 h3 h4 h5 h6
  | evict => exact .evict
  | crash h1 => exact .crash h1
  | crashWarm h1 => exact .crashWarm h1
  | fault => exact (he _ _ rfl).elim
  | glitch h1 h2 h3 h4 h5 h6 => exact .glitch h1 h2 h3 h4 h5 h6
  | spec h1 h2 h3 h4 h5 =>
    exact .spec h1 h2 h3 (h4.imp (transient_spared f) fun h => ⟨h.1, transient_spared f h.2⟩) h5
  | outside h1 => exact .outside h1
  | outsideRead => exact .outsideRead
  | sampled h1 h2 h3 h4 => exact .sampled h1 h2 h3 h4
  | trap h1 h2 h3 h4 h5 h6 => exact .trap h1 h2 h3 h4 h5 h6
  | flushDone h1 => exact .flushDone h1
  | evictTorn h1 => exact .evictTorn h1
  | flushTorn h1 h2 => exact .flushTorn h1 h2
  | wait h1 h2 h3 h4 h5 h6 => exact .wait h1 h2 h3 h4 h5 h6
  | splitTrap h1 h2 h3 h4 h5 h6 h7 h8 => exact .splitTrap h1 h2 h3 h4 h5 h6 h7 h8
  | outsideOffer h1 h2 h3 h4 h5 => exact .outsideOffer h1 h2 h3 h4 h5
  | udTrap h1 h2 h3 h4 h5 => exact .udTrap h1 h2 h3 h4 h5
  | stopNow h1 h2 h3 h4 h5 => exact .stopNow h1 h2 h3 h4 h5
  | clockJump h1 => exact .clockJump h1
  | resetDev h1 h2 => exact .resetDev h1 h2
  | undWrite h1 h2 => exact .undWrite h1 h2
  | undRead h1 => exact .undRead h1
  | undSet h1 h2 h3 h4 h5 => exact .undSet h1 h2 h3 h4 h5
  | undRip h1 h2 h3 h4 => exact .undRip h1 h2 h3 h4
  | copyOut h1 h2 => exact .copyOut h1 h2
  | physObs h1 h2 => exact .physObs h1 h2
  | restore h1 => exact .restore h1
  | giveWin => exact .giveWin
  | undRegRead h1 h2 h3 h4 => exact .undRegRead h1 h2 h3 h4
  | undFlagsRead h1 h2 h3 h4 => exact .undFlagsRead h1 h2 h3 h4
  | undFlagsSet h1 h2 h3 => exact .undFlagsSet h1 h2 h3
  | aliasPage h1 h2 h3 h4 h5 => exact .aliasPage h1 h2 h3 h4 h5
  | physObsCF h1 h2 h3 => exact .physObsCF h1 h2 h3
  | memTrap h1 h2 h3 h4 h5 h6 h7 => exact .memTrap h1 h2 h3 h4 h5 h6 h7
  | intr h1 h2 h3 h4 h5 h6 h7 => exact .intr h1 h2 h3 h4 h5 h6 h7
  | miss h1 h2 h3 h4 h5 => exact .miss h1 h2 h3 h4 h5
  | hwFlip h1 => exact .hwFlip h1
  | fork h1 => exact .fork h1
  | glitchPc h1 h2 h3 h4 h5 h6 h7 => exact .glitchPc h1 h2 h3 h4 h5 h6 h7

theorem run_spared (f : Bool) {img : S.SImage} {s s' : S.SState} {tr : S.STrace} (h : S.SRun img os hw s tr s')
    (he : ∀ q ∈ tr, ∀ a v, q.2 ≠ .fault a v) : S.SRun img os { hw with faults := f } s tr s' := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih =>
    exact .cons (step_spared f h (he _ List.mem_cons_self)) (ih fun q hq => he q (List.mem_cons_of_mem _ hq))

end spared

end Gabbro.Core.Lang.M0a
