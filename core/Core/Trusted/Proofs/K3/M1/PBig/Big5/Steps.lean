module
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Transfer
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Per-step guarantee facts at `p_big` (assignment K3-BA2): for every leg of
  `AGuarantees` that is an `AllSteps` predicate, the predicate holds at every step in
  extended classified form `PBigFormX` and at every harmless outside step `PBigEnvOk`,
  read off the step form and the extra premises `PBigExtra`.
-/

/-- Memory safety at a classified step of `p_big`. -/
theorem pBig_memorySafeAt_formX {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    memorySafeAt s r := by
  rcases hf.1 with ⟨c', d', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
    ⟨l, heq⟩ | ⟨cap, ev, a, d', cell, heq, ha, hUs, hcell, hkind, hsize, hlabel, hexec,
      hlayout, hloc, hty, hwidth, horder, hevlab, hval, hdur⟩ |
    ⟨base, size, label, kind, purpose, d', layout, exec, heq, hsize, hlabel, hexec,
      hlayout, hfit, hkindord, hdisj, hfree, hdur⟩ |
    ⟨label, kind, purpose, d', layout, exec, heq⟩ | ⟨cap, d', heq, hUs, hwrite⟩ |
    ⟨cap, heq, hUs, hwrite⟩ | ⟨cap, heq, hUs⟩ | ⟨cap, heq, hUs⟩ | ⟨cap, heq, hUs⟩ |
    ⟨cap, heq, hUs, hwrite⟩ | ⟨dst, cap, a, heq, hdst, ha, hUs⟩ | ⟨dst, cap, heq, hdst, hUs⟩ |
    ⟨key, nloc, purpose, alg, d', cell, ncell, ncap, heq, halg, hpurp, hUsK, hcellK, hkindK,
      hpurpK, hsizeK, hcellN, hkindN, hsizeN, hUsN, hlocN, hnonce, hkeysOnce⟩ |
    ⟨key, purpose, d', cell, heq, hpurp, hcellK, hkindK, hpurpK, hsizeK, hkeysOnce,
      hkeysUsed⟩ |
    ⟨key, dest, dcell, dcap, heq, hkeyex, hcellD, hkindD, hsizeD, hdurD, hUsD, hlocD,
      hwriteD⟩ |
    ⟨a, b, d', heq, hA, hB, hwa, hwb⟩ |
    ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
    ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd, cap, a, heq, hd, ha, hUs⟩ |
    ⟨dd, cap, heq, hd, hUs⟩ <;>
    cases heq <;>
    first
      | exact True.intro
      | exact ⟨hUs, by
          have hb := hf.2.1.2.1 cell hcell
          have hs := hsize.1
          omega,
          cell, hcell, le_of_eq hloc.symm, by
          have hs := hsize.1
          omega,
          hf.2.1.1, by
          rw [hty, hwidth]
          exact hlayout, fun _ => hexec, by
          have hs := hsize.1
          rw [hloc, hwidth]
          omega⟩
      | exact ⟨hdisj, hfree, fun he => by
          rw [hexec] at he
          cases he, hsize.1, hfit,
          fun off ty w hoff => hf.2.1 off ty w hoff,
          fun b n hdn => by
          rw [hdur] at hdn
          cases hdn⟩
      | exact ⟨hf.2.1, by
          intro n hn
          cases hn
          exact ⟨ncap, hUsN, hlocN⟩⟩
      | exact ⟨hf.2.1, by
          intro n hn
          cases hn⟩
      | exact ⟨hf.2.1.1, by
          obtain ⟨cell, hcell, hlive, hexec⟩ := hf.2.1.2
          have hcd : cell = dcell := Option.some.inj (hcell.symm.trans hcellD)
          exact ⟨cell, hcell, hlive, by
            rw [hcd]
            exact hsizeD.1, hexec, dcap, hUsD, hlocD, hwriteD⟩⟩
      | exact ⟨hf.2.1.1, hf.2.1.2, by
          obtain ⟨c1, hc1, -, hs1⟩ := hA
          exact ⟨c1, hc1, hs1.1⟩, by
          obtain ⟨c2, hc2, -, hs2⟩ := hB
          exact ⟨c2, hc2, hs2.1⟩⟩
      | exact ⟨hUs, hwrite⟩
      | exact hUs

/-- Memory safety at a harmless outside step at `p_big`. -/
theorem pBig_memorySafeAt_envOk {h : Hw} {s : State} {r : Step} (he : PBigEnvOk h s r) :
    memorySafeAt s r := by
  rcases he with
    ⟨cap, ev, dur, rfl, hctx, hkind, horder, hrf, hlabel, hdur0, hval, hheld, hwrite, hrev,
      cell, hcell, hstate, hkind2, hexec, hbound, hgen, hle, hlt, hlayout, hend⟩ |
    ⟨base, size, label, kind, purpose, dur, layout, exec, rfl, hdur0, hkind, hsizepos,
      hsizele, hexec, hlabel0, hlayout, hbaseal, hsizeal, hfit, hdisj, hfree, hdurreg⟩
  · exact ⟨⟨hheld, cell, hcell, hstate, hgen⟩, hlt.trans_le hbound,
      cell, hcell, hle, hlt, fun _ => hwrite, hlayout, fun _ => hexec, hend⟩
  · exact ⟨hdisj, hfree, fun he2 => by
        rw [hexec] at he2
        cases he2, hsizepos, hfit, by
        intro off ty w hoff
        simp only [hlayout, rawLayout] at hoff
        by_cases ho : off < size
        · rw [if_pos ho] at hoff
          cases hoff
          omega
        · rw [if_neg ho] at hoff
          cases hoff, hdurreg⟩

end Gabbro.Core.Goal.M1
