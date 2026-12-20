module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsSegAct

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-- The segment invariant after a receive. -/
theorem endsSegInv_recv {u0 : CSys} {h0 : List Choice} {hw : Hw} (hf : hw.faults = false)
    (hc : hw.cpuFaults = false) (ih : EndsSegInv u0 h0) (hseg0 : beforeHw h0 = h0)
    {m : Msg} (hl : m.label = 0) (hp : m.payload < 2 ^ 64)
    (hstep : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw (lastState u0 h0)
      (some (.env (.recv 0 m))) (recvChoice (lastState u0 h0) 0 m).2)
    (hOnceQ : m.qid = 0 → recvsBy 0 0 h0 < asksBy 0 0 h0) :
    EndsSegInv u0 (h0 ++ [recvChoice (lastState u0 h0) 0 m]) := by
  obtain ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts, hpc6actsF, hpc6actsT, hpc2new,
    hendMem, hnoPre, hasksLe, hrecvsLe⟩ := ih
  rw [hseg0] at hinv0 hpc2acts hpc3acts hpc4acts hpc5acts hpc6actsF hpc6actsT hpc2new hendMem hnoPre hasksLe hrecvsLe
  have hinv0' : InvEnds (lastState u0 h0) := hinv0
  have hclass := ends_class hf hc hinv0 hstep
  have hclause := hclass.2.2.1 m rfl
  have hnone : ∀ ch ∈ h0, ¬ ch.byHardware := by
    intro ch hch hchby
    have hmem : ch ∈ beforeHw h0 := by
      rw [hseg0]
      exact hch
    have hpos := pos_of_mem_takeWhile hmem
    rw [hchby] at hpos
    cases hpos
  have happend : beforeHw (h0 ++ [recvChoice (lastState u0 h0) 0 m]) =
      h0 ++ [recvChoice (lastState u0 h0) 0 m] := by
    have hnb : ¬ Choice.byHardware (recvChoice (lastState u0 h0) 0 m) := by
      simp only [recvChoice, Choice.byHardware, Bool.false_eq_true, not_false_eq_true]
    rw [beforeHw_append_of_none hnone hnb, hseg0]
  have hlast : lastState u0 (h0 ++ [recvChoice (lastState u0 h0) 0 m]) =
      (recvChoice (lastState u0 h0) 0 m).2 := by
    simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.map_some, Option.getD_some]
  have hpcEq : ((recvChoice (lastState u0 h0) 0 m).2.ctl 0).pc =
      ((lastState u0 h0).ctl 0).pc := congrArg Ctl.pc (congrFun hclause.1 0)
  have hactsEq : actsCount 0 (h0 ++ [recvChoice (lastState u0 h0) 0 m]) =
      actsCount 0 h0 := by
    simp only [actsCount_append, recvChoice, add_zero]
  have hasksEq : asksBy 0 0 (h0 ++ [recvChoice (lastState u0 h0) 0 m]) =
      asksBy 0 0 h0 := by
    rw [asksBy_append]
    simp only [recvChoice, CEv.emit, List.countP_cons, List.countP_nil, ↓reduceIte,
      Bool.false_eq_true, add_zero]
  have hrecvsEq0 : m.qid ≠ 0 → recvsBy 0 0 (h0 ++ [recvChoice (lastState u0 h0) 0 m]) =
      recvsBy 0 0 h0 := by
    intro hq
    rw [recvsBy_append]
    have hbeq : (m.qid == 0) = false := by
      cases hb : (m.qid == 0) with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) hq
    simp only [recvChoice, CEv.emit, hbeq, List.countP_cons, List.countP_nil, ↓reduceIte,
      Bool.false_eq_true, Bool.and_false, add_zero]
  have hrecvsEq1 : m.qid = 0 → recvsBy 0 0 (h0 ++ [recvChoice (lastState u0 h0) 0 m]) =
      recvsBy 0 0 h0 + 1 := by
    intro hq
    rw [recvsBy_append]
    simp only [recvChoice, CEv.emit, hq, List.countP_cons, List.countP_nil, ↓reduceIte,
      decide_eq_true_eq]
    rfl
  simp only [EndsSegInv, happend, hlast]
  refine ⟨hclass.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpc
    rw [hpcEq] at hpc
    rw [hactsEq]
    exact hpc2acts hpc
  · intro hpc
    rw [hpcEq] at hpc
    rw [hactsEq]
    exact hpc3acts hpc
  · intro hpc
    rw [hpcEq] at hpc
    rw [hactsEq]
    exact hpc4acts hpc
  · intro hpc
    rw [hpcEq] at hpc
    rw [hactsEq]
    exact hpc5acts hpc
  · intro hpc
    obtain ⟨hpc1, hend1⟩ := hpc
    rw [hpcEq] at hpc1
    rw [hclause.2.1] at hend1
    rw [hactsEq]
    exact hpc6actsF ⟨hpc1, hend1⟩
  · intro hpc
    obtain ⟨hpc1, hend1⟩ := hpc
    rw [hpcEq] at hpc1
    rw [hclause.2.1] at hend1
    rw [hactsEq]
    exact hpc6actsT ⟨hpc1, hend1⟩
  · intro hpc
    rw [hpcEq] at hpc
    by_cases hq : m.qid = 0
    · have hlt := hOnceQ hq
      have hask0 := (hpc2new hpc).2
      omega
    · refine ⟨?_, by rw [hasksEq]; exact (hpc2new hpc).2⟩
      rw [hclause.2.2.2 hq]
      exact (hpc2new hpc).1
  · intro hend
    rw [hclause.2.1] at hend
    obtain ⟨ch', hmem, vv, d, cell, w, rd, hform⟩ := hendMem hend
    exact ⟨ch', List.mem_append_left _ hmem, vv, d, cell, w, rd, hform⟩
  · intro ch' hmem x y vv' d' cell' w' rd' shp hcon
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hnoPre ch' hmem x y vv' d' cell' w' rd' shp hcon
    · simp only [List.mem_singleton] at hmem
      subst hmem
      cases hcon
  · rw [hasksEq]
    exact hasksLe
  · by_cases hq : m.qid = 0
    · rw [hrecvsEq1 hq]
      have hlt := hOnceQ hq
      omega
    · rw [hrecvsEq0 hq]
      exact hrecvsLe



end Gabbro.Core.Goal.M1
