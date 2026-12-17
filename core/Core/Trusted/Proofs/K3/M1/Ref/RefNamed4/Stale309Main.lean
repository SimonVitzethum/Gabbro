module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Stale309Shadow

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  NV:309 over A: the stale-answer run of `r309stale` breaks `AnswersCurrent` at
  its store, whose value register still depends on the first answer to question
  `7` while the last answer taken for that question is the second one.
-/

/-- NV:309: a refused well-formed text breaking current answers over A. -/
theorem k3m1_nv309 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r309stale = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ¬ AnswersCurrent (M.step p h) (M.code p) (M.init p) := by
  obtain ⟨h0, hplat, -, -, -, hblindH, -, -, -, -, -, -, hdurEq, htouchEq, -, htcellEq,
    hholds⟩ := refHwExists
  have hrows : M.rowsHold r309stale h0 := by
    refine ⟨?_, hplat, ?_⟩
    · intro i hi
      rw [r309stale_rowsOf hE] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact hholds 7 (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hholds 3 List.mem_cons_self
    · rw [r309stale_os (M := M)]
      exact hblindH
  refine ⟨r309stale, h0, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r309stale_wellFormed, hrows, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  intro hcur
  have htr : Trace (M.step r309stale h0) (M.init r309stale) (r309staleTr (M := M)) :=
    r309stale_trace hE hdurEq htouchEq htcellEq
  have hinstr : (M.code r309stale).instr
      ((preState (M.init r309stale) (r309staleTr (M := M)) 7).ctl 0).pc =
      some (.store 0 5 4 .rlx 0 8 none) := by
    show (M.code r309stale).instr
      ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 7).ctl 0).pc =
      some (.store 0 5 4 .rlx 0 8 none)
    rw [r309stale_pre7]
    exact r309staleU7_instr hE
  have hdeps : (((shadowOf (M.code r309stale) (M.init r309stale)
        (r309staleTr (M := M)) 7 0).at
        ((preState (M.init r309stale) (r309staleTr (M := M)) 7).ctl 0).pc).deps
        (.store 0 5 4 .rlx 0 8 none)
        (fun r => ((preState (M.init r309stale) (r309staleTr (M := M)) 7).ctl 0).msg r
          |>.toList)) = [r309staleAnsA] := by
    obtain ⟨h4, h5, hctl, -, hcap⟩ := r309stale_shadow7 hE
    show (((shadowOf (M.code r309stale) (r309staleU0 (M := M))
        (r309staleTr (M := M)) 7 0).at
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 7).ctl 0).pc).deps
        (.store 0 5 4 .rlx 0 8 none)
        (fun r => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 7).ctl 0).msg r
          |>.toList)) = [r309staleAnsA]
    simp only [Shadow.deps, Instr.effect, Shadow.inAns, Instr.flow, Shadow.at,
      Shadow.ctlAns, h4, h5, hctl, hcap, if_true, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, List.filter_nil, List.foldl_nil, List.filterMap_nil, Option.toList_none]
  have htaken := hcur (r309staleTr (M := M)) htr 7 0
    (some (r309staleStoreStep M (r309staleU7 (M := M)) 0)) true 1 0 0 false
    (.store 0 5 4 .rlx 0 8 none) r309stale_tr7_label hinstr r309staleAnsA
    (by rw [hdeps]; exact List.mem_cons_self)
  have htaken7 : ((shadowOf (M.code r309stale) (r309staleU0 (M := M))
      (r309staleTr (M := M)) 7 0).taken 7) = some r309staleAnsA := htaken
  obtain ⟨-, -, -, htakenB, -⟩ := r309stale_shadow7 hE
  rw [htakenB] at htaken7
  have hpay := congrArg Msg.payload (Option.some.inj htaken7)
  simp only [r309staleAnsA, r309staleAnsB] at hpay
  omega

end Gabbro.Core.Goal.M1.RefNamed
