module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsSegInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-- The segment invariant after an acting step. -/
theorem endsSegInv_act {u0 : CSys} {h0 : List Choice} {hw : Hw} (hf : hw.faults = false)
    (hc : hw.cpuFaults = false) (ih : EndsSegInv u0 h0) (hseg0 : beforeHw h0 = h0)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool} {v : CSys}
    (hstep : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw (lastState u0 h0)
      (some (.act 0 r vv d cell w rd)) v) :
    EndsSegInv u0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) := by
  obtain ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts, hpc6actsF, hpc6actsT, hpc2new,
    hendMem, hnoPre, hasksLe, hrecvsLe⟩ := ih
  rw [hseg0] at hinv0 hpc2acts hpc3acts hpc4acts hpc5acts hpc6actsF hpc6actsT hpc2new hendMem hnoPre hasksLe hrecvsLe
  have hinv0' : InvEnds (lastState u0 h0) := hinv0
  have hclass := ends_class hf hc hinv0 hstep
  have hfacts := ends_act_facts hinv0 hstep
  have hrform := ends_act_r_form hinv0 hstep
  have hactsEq : actsCount 0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) =
      actsCount 0 h0 + 1 := by
    rw [actsCount_append]
    rfl
  have hrecvsEq : recvsBy 0 0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) =
      recvsBy 0 0 h0 := by
    rw [recvsBy_append]
    rcases hfacts.1 with rfl | ⟨q, rfl⟩ | ⟨m, ch', rel', au, rfl⟩ | rfl <;>
      simp only [CEv.emit, List.nil_append, List.countP_cons, List.countP_nil, ↓reduceIte, Bool.false_eq_true, add_zero,
        Option.toList_none, Option.toList_some, List.cons_append, List.nil_append,
        List.append_nil]
  have hnone : ∀ ch ∈ h0, ¬ ch.byHardware := by
    intro ch hch hchby
    have hmem : ch ∈ beforeHw h0 := by
      rw [hseg0]
      exact hch
    have hpos := pos_of_mem_takeWhile hmem
    rw [hchby] at hpos
    cases hpos
  have happend : beforeHw (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) =
      h0 ++ [(some (.act 0 r vv d cell w rd), v)] := by
    have hnb : ¬ Choice.byHardware (some (.act 0 r vv d cell w rd), v) := by
      simp only [Choice.byHardware, Bool.false_eq_true, not_false_eq_true]
    rw [beforeHw_append_of_none hnone hnb, hseg0]
  have hlast : lastState u0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) = v := by
    simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.map_some, Option.getD_some]
  have hreg0seg : ((lastState u0 h0).ctl 0).reg 0 = 0 := hinv0.2.2.2.1
  have hphase0 := hinv0'.2.2.2.2.2
  simp only [EndsSegInv, happend, hlast]
  rcases hphase0 with ⟨hpc, -, -, hendPred, -⟩ | ⟨hpc, -, -, hendPred, -⟩ |
    ⟨hpc, -, -, hendPred, -⟩ | ⟨hpc, -, -, hendPred, -⟩ | ⟨hpc, -, -, hendPred, -⟩ |
    ⟨hpc, -, -, hendPred, -⟩ | ⟨hpc, -, -, hendPred, -⟩ | ⟨hpc, -, -, hendPred, -⟩ |
    ⟨hpc, -, -, hendPred, -⟩
  · -- ask `2 → 3`
    have hpcSucc : (v.ctl 0).pc = pEndsD.length + 1 := (hfacts.2.1 hpc).1
    obtain ⟨q, hrq, hqeq⟩ := (hfacts.2.1 hpc).2
    have hq0 : q = 0 := by
      rw [hqeq]
      exact hreg0seg
    have hasksEq : asksBy 0 0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) =
        asksBy 0 0 h0 + 1 := by
      rw [asksBy_append]
      simp only [CEv.emit, hrq, hq0, Bool.false_eq_true, List.cons_append, List.append_nil, Option.toList_some, List.nil_append, List.countP_cons, List.countP_nil, ↓reduceIte]
      rfl
    have hendSucc : v.ref.ended 0 = ((lastState u0 h0).ref.ended 0) :=
      ends_act_ended hinv0' hstep (by rw [hpc]; omega)
    refine ⟨hclass.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      rw [hactsEq]
      have hb := hpc2acts hpc
      omega
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hendNew
      rw [hendSucc, hendPred] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        simp only [Option.some.injEq, CEv.act.injEq] at hcon
        obtain ⟨-, hrEq, -⟩ := hcon
        rw [hrq] at hrEq
        cases hrEq
    · rw [hasksEq]
      have hb := (hpc2new hpc).2
      omega
    · rw [hrecvsEq]
      exact hrecvsLe
  · -- take `3 → 4`
    have hpcSucc : (v.ctl 0).pc = pEndsD.length + 2 := hfacts.2.2.1 hpc
    have hasksEq : asksBy 0 0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) =
        asksBy 0 0 h0 := by
      rw [asksBy_append]
      have hr0 : r = none := hrform.1 hpc
      simp only [CEv.emit, hr0, Bool.false_eq_true, List.cons_append, List.append_nil, Option.toList_some, List.nil_append, List.countP_cons, List.countP_nil, ↓reduceIte, add_zero,
        Option.toList_none]
    have hendSucc : v.ref.ended 0 = ((lastState u0 h0).ref.ended 0) :=
      ends_act_ended hinv0' hstep (by rw [hpc]; omega)
    refine ⟨hclass.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      rw [hactsEq]
      have hb := hpc3acts hpc
      omega
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hendNew
      rw [hendSucc, hendPred] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        simp only [Option.some.injEq, CEv.act.injEq] at hcon
        obtain ⟨-, hrEq, -⟩ := hcon
        have hr0 : r = none := hrform.1 hpc
        rw [hr0] at hrEq
        cases hrEq
    · rw [hasksEq]
      exact hasksLe
    · rw [hrecvsEq]
      exact hrecvsLe
  · -- message payload `4 → 5`
    have hpcSucc : (v.ctl 0).pc = pEndsD.length + 3 := hfacts.2.2.2.1 hpc
    have hasksEq : asksBy 0 0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) =
        asksBy 0 0 h0 := by
      rw [asksBy_append]
      have hr0 : r = none := hrform.2.1 hpc
      simp only [CEv.emit, hr0, Bool.false_eq_true, List.cons_append, List.append_nil, Option.toList_some, List.nil_append, List.countP_cons, List.countP_nil, ↓reduceIte, add_zero,
        Option.toList_none]
    have hendSucc : v.ref.ended 0 = ((lastState u0 h0).ref.ended 0) :=
      ends_act_ended hinv0' hstep (by rw [hpc]; omega)
    refine ⟨hclass.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      rw [hactsEq]
      have hb := hpc4acts hpc
      omega
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hendNew
      rw [hendSucc, hendPred] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        simp only [Option.some.injEq, CEv.act.injEq] at hcon
        obtain ⟨-, hrEq, -⟩ := hcon
        have hr0 : r = none := hrform.2.1 hpc
        rw [hr0] at hrEq
        cases hrEq
    · rw [hasksEq]
      exact hasksLe
    · rw [hrecvsEq]
      exact hrecvsLe
  · -- branch `5 → 6` or `7`
    have hasksEq : asksBy 0 0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) =
        asksBy 0 0 h0 := by
      rw [asksBy_append]
      have hr0 : r = none := hrform.2.2.1 hpc
      simp only [CEv.emit, hr0, Bool.false_eq_true, List.cons_append, List.append_nil, Option.toList_some, List.nil_append, List.countP_cons, List.countP_nil, ↓reduceIte, add_zero,
        Option.toList_none]
    have hendSucc : v.ref.ended 0 = ((lastState u0 h0).ref.ended 0) :=
      ends_act_ended hinv0' hstep (by rw [hpc]; omega)
    by_cases hreg0 : ((lastState u0 h0).ctl 0).reg 2 = 0
    · have hpcSucc : (v.ctl 0).pc = pEndsD.length + 4 := (hfacts.2.2.2.2.1 hpc).1 hreg0
      refine ⟨hclass.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hpcNew
        exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
      · intro hpcNew
        exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
      · intro hpcNew
        exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
      · intro hpcNew
        exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
      · intro hpcNew
        obtain ⟨hpc6, hend6⟩ := hpcNew
        rw [hactsEq]
        have hb := hpc5acts hpc
        omega
      · intro hpcNew
        obtain ⟨hpc6, hend6⟩ := hpcNew
        rw [hendSucc, hendPred] at hend6
        cases hend6
      · intro hpcNew
        exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
      · intro hendNew
        rw [hendSucc, hendPred] at hendNew
        cases hendNew
      · intro ch' hmem x y vv' d' cell' w' rd' hcon
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
        · simp only [List.mem_singleton] at hmem
          subst hmem
          simp only [Option.some.injEq, CEv.act.injEq] at hcon
          obtain ⟨-, hrEq, -⟩ := hcon
          have hr0 : r = none := hrform.2.2.1 hpc
          rw [hr0] at hrEq
          cases hrEq
      · rw [hasksEq]
        exact hasksLe
      · rw [hrecvsEq]
        exact hrecvsLe
    · have hpcSucc : (v.ctl 0).pc = pEndsD.length + 5 := (hfacts.2.2.2.2.1 hpc).2 hreg0
      refine ⟨hclass.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hpcNew
        exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
      · intro hpcNew
        exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
      · intro hpcNew
        exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
      · intro hpcNew
        exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
      · intro hpcNew
        exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
      · intro hpcNew
        exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
      · intro hpcNew
        exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
      · intro hendNew
        rw [hendSucc, hendPred] at hendNew
        cases hendNew
      · intro ch' hmem x y vv' d' cell' w' rd' hcon
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
        · simp only [List.mem_singleton] at hmem
          subst hmem
          simp only [Option.some.injEq, CEv.act.injEq] at hcon
          obtain ⟨-, hrEq, -⟩ := hcon
          have hr0 : r = none := hrform.2.2.1 hpc
          rw [hr0] at hrEq
          cases hrEq
      · rw [hasksEq]
        exact hasksLe
      · rw [hrecvsEq]
        exact hrecvsLe
  · -- stop `6 → 6` ended
    have hpcSucc : (v.ctl 0).pc = pEndsD.length + 4 := (hfacts.2.2.2.2.2.1 hpc).1
    have hr6 : r = some (.endCtx 0) := (hfacts.2.2.2.2.2.1 hpc).2
    have hasksEq : asksBy 0 0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) =
        asksBy 0 0 h0 := by
      rw [asksBy_append]
      simp only [CEv.emit, hr6, Bool.false_eq_true, List.cons_append, List.append_nil, Option.toList_some, List.nil_append, List.countP_cons, List.countP_nil, ↓reduceIte, add_zero,
        Option.toList_some]
    have hendSuccT : v.ref.ended 0 = true := by
      cases hstep with
      | act hfin hout hstarted hended hinstr hexec =>
        rw [hpc, ends_instr_elab] at hinstr
        simp only [show ¬(pEndsD.length + 4 = pEndsD.length) by omega,
          show ¬(pEndsD.length + 4 = pEndsD.length + 1) by omega,
          show ¬(pEndsD.length + 4 = pEndsD.length + 2) by omega,
          show ¬(pEndsD.length + 4 = pEndsD.length + 3) by omega, ↓reduceIte,
          Option.some.injEq] at hinstr
        subst hinstr
        cases hexec
        show upd (lastState u0 h0).ref.ended 0 true 0 = true
        exact updAtSelf _ _ _
    refine ⟨hclass.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      obtain ⟨-, hend6⟩ := hpcNew
      rw [hendSuccT] at hend6
      cases hend6
    · intro hpcNew
      rw [hactsEq]
      have hb := hpc6actsF ⟨hpc, hendPred⟩
      omega
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro _
      refine ⟨(some (.act 0 r vv d cell w rd), v), List.mem_append_right _ (List.mem_singleton_self _),
        vv, d, cell, w, rd, ?_⟩
      show ((some (.act 0 r vv d cell w rd)) : Option CEv) = some (.act 0 (some (.endCtx 0)) vv d cell w rd)
      rw [hr6]
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        simp only [Option.some.injEq, CEv.act.injEq] at hcon
        obtain ⟨-, hrEq, -⟩ := hcon
        rw [hr6] at hrEq
        cases hrEq
    · rw [hasksEq]
      exact hasksLe
    · rw [hrecvsEq]
      exact hrecvsLe
  · -- loop take `7 → 8`
    have hpcSucc : (v.ctl 0).pc = pEndsD.length + 6 := hfacts.2.2.2.2.2.2.1 hpc
    have hasksEq : asksBy 0 0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) =
        asksBy 0 0 h0 := by
      rw [asksBy_append]
      have hr0 : r = none := hrform.2.2.2.1 hpc
      simp only [CEv.emit, hr0, Bool.false_eq_true, List.cons_append, List.append_nil, Option.toList_some, List.nil_append, List.countP_cons, List.countP_nil, ↓reduceIte, add_zero,
        Option.toList_none]
    have hendSucc : v.ref.ended 0 = ((lastState u0 h0).ref.ended 0) :=
      ends_act_ended hinv0' hstep (by rw [hpc]; omega)
    refine ⟨hclass.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hendNew
      rw [hendSucc, hendPred] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        simp only [Option.some.injEq, CEv.act.injEq] at hcon
        obtain ⟨-, hrEq, -⟩ := hcon
        have hr0 : r = none := hrform.2.2.2.1 hpc
        rw [hr0] at hrEq
        cases hrEq
    · rw [hasksEq]
      exact hasksLe
    · rw [hrecvsEq]
      exact hrecvsLe
  · -- send `8 → 9`
    have hpcSucc : (v.ctl 0).pc = pEndsD.length + 7 := hfacts.2.2.2.2.2.2.2.1 hpc
    have hasksEq : asksBy 0 0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) =
        asksBy 0 0 h0 := by
      rw [asksBy_append]
      obtain ⟨m, ch', rel', au, hrS⟩ := hrform.2.2.2.2.1 hpc
      simp only [CEv.emit, hrS, Bool.false_eq_true, List.cons_append, List.append_nil, Option.toList_some, List.nil_append, List.countP_cons, List.countP_nil, ↓reduceIte, add_zero,
        Option.toList_some]
    have hendSucc : v.ref.ended 0 = ((lastState u0 h0).ref.ended 0) :=
      ends_act_ended hinv0' hstep (by rw [hpc]; omega)
    refine ⟨hclass.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hendNew
      rw [hendSucc, hendPred] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        simp only [Option.some.injEq, CEv.act.injEq] at hcon
        obtain ⟨-, hrEq, -⟩ := hcon
        obtain ⟨m, ch', rel', au, hrS⟩ := hrform.2.2.2.2.1 hpc
        rw [hrS] at hrEq
        cases hrEq
    · rw [hasksEq]
      exact hasksLe
    · rw [hrecvsEq]
      exact hrecvsLe
  · -- jump `9 → 7`
    have hpcSucc : (v.ctl 0).pc = pEndsD.length + 5 := hfacts.2.2.2.2.2.2.2.2.1 hpc
    have hasksEq : asksBy 0 0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) =
        asksBy 0 0 h0 := by
      rw [asksBy_append]
      have hr0 : r = none := hrform.2.2.2.2.2 hpc
      simp only [CEv.emit, hr0, Bool.false_eq_true, List.cons_append, List.append_nil, Option.toList_some, List.nil_append, List.countP_cons, List.countP_nil, ↓reduceIte, add_zero,
        Option.toList_none]
    have hendSucc : v.ref.ended 0 = ((lastState u0 h0).ref.ended 0) :=
      ends_act_ended hinv0' hstep (by rw [hpc]; omega)
    refine ⟨hclass.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew.1) (by omega)
    · intro hpcNew
      exact absurd (hpcSucc.symm.trans hpcNew) (by omega)
    · intro hendNew
      rw [hendSucc, hendPred] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        simp only [Option.some.injEq, CEv.act.injEq] at hcon
        obtain ⟨-, hrEq, -⟩ := hcon
        have hr0 : r = none := hrform.2.2.2.2.2 hpc
        rw [hr0] at hrEq
        cases hrEq
    · rw [hasksEq]
      exact hasksLe
    · rw [hrecvsEq]
      exact hrecvsLe
  · have hcontra := (hclass.2.1 r vv d cell w rd rfl).2.1
    rw [hendPred] at hcontra
    cases hcontra


end Gabbro.Core.Goal.M1
