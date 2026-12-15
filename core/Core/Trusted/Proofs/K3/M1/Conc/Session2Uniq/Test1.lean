module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.ChainSegBS

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem test_exec {M : CodeModel} {hw : S.SHw}
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate) {s' : S.SState}
    (hstep : S.SStep (M.simage p_sessC).code S.genericOs hw cS0 (.exec 0 0) s') :
    s' = cS1 := by
  obtain ⟨hc0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    sessC_simage_code_all17 hfC htC
  obtain ⟨s'', e, hstep, he, hs⟩ : ∃ s'' e, S.SStep (M.simage p_sessC).code
      S.genericOs hw cS0 e s'' ∧ e = S.SEv.exec 0 0 ∧ s'' = s' := ⟨s', _, hstep, rfl, rfl⟩
  cases hstep with
  | exec hth _ _ hcode _ hexec _ _ _ =>
    injection he with hk hrip
    subst hk
    have ht : _ = cT0 := Option.some.inj (hth.symm.trans rfl)
    subst ht
    rw [cT0_facts.1] at hcode
    have hi : _ = S.SInstr.movRI .rdi 0 := Option.some.inj (hcode.symm.trans hc0)
    subst hi
    cases hexec
    rw [← hs]
    rfl
  | _ => cases he

theorem test_call {M : CodeModel} {hw : S.SHw}
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate) {s' : S.SState}
    (hstep : S.SStep (M.simage p_sessC).code S.genericOs hw cS5
      (.call 0 (cT5.reg .rax) cT5.args 0 []) s') :
    s' = cS6 hw := by
  obtain ⟨s'', e, hstep, he, hs⟩ : ∃ s'' e, S.SStep (M.simage p_sessC).code
      S.genericOs hw cS5 e s'' ∧
      e = S.SEv.call 0 (cT5.reg .rax) cT5.args 0 [] ∧ s'' = s' := ⟨s', _, hstep, rfl, rfl⟩
  cases hstep with
  | call hth _ _ _ _ _ _ _ _ _ =>
    injection he with hk hrax hargs hr hps
    subst hk
    subst hr
    subst hps
    have ht : _ = cT5 := Option.some.inj (((cS_threads0 hw).2.2.2.2.1).symm.trans hth).symm
    subst ht
    rw [← hs]
    rfl
  | _ => cases he

theorem test_form {hw : S.SHw} {t0 : S.Thread} :
    (∃ rip, cSegEvAt hw t0 2 = S.SEv.exec 0 rip) ∨
    (∃ n args r ps, cSegEvAt hw t0 2 = S.SEv.call 0 n args r ps) ∨
    cSegEvAt hw t0 2 = S.SEv.wait 0 ∨
    (∃ nn, cSegEvAt hw t0 2 = S.SEv.offer 0 nn) :=
  Or.inr (Or.inr (Or.inl rfl))

end Gabbro.Core.Goal.M1.Session2
