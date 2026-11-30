module

public import Core.Ast.LowLevel.Exec.ThreadSwitch.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.ThreadSwitch

theorem thread_print : ThreadPrintAussage := by
  intro form tree
  cases tree <;> rfl

theorem thread_elaborate : ThreadElaborateAussage := by
  intro form tree scope op helab
  cases tree with
  | switchToThread target elseHandler =>
      cases ht : scope.thread target with
      | none =>
          simp only [elaborateThread, ht] at helab
          cases helab
      | some t =>
          cases hh : scope.handler elseHandler with
          | none =>
              simp only [elaborateThread, ht, hh] at helab
              cases helab
          | some h =>
              simp only [elaborateThread, ht, hh] at helab
              cases helab
              exact ⟨t, h, ht, hh, rfl⟩

theorem switch_admissible : SwitchAdmissibleAussage := by
  intro s source target
  exact switchAdmissible_iff s source target

theorem thread_domain : ThreadDomainAussage := by
  constructor
  · intro s source target domain hs ht
    exact sameDomainAdmits s source target domain hs ht
  · intro s source target fromDomain toDomain hs ht hne htrans
    exact crossDomainRefused s source target fromDomain toDomain hs ht hne htrans

theorem switch_else : SwitchElseAussage := by
  intro s target handler h
  unfold evaluateSwitch
  simp only [h, if_true]

theorem switch_context : SwitchContextAussage := by
  intro s target handler h
  unfold evaluateSwitch
  simp only [h, Bool.true_eq_false, if_false]
  refine ⟨_, rfl, rfl, rfl⟩

theorem switch_authority : SwitchAuthorityAussage := by
  intro op s outcome heval
  cases op with
  | switchTo target handler =>
      unfold ThreadInstruction.evaluate at heval
      unfold evaluateSwitch at heval
      by_cases h : switchAdmissible s s.current target = false
      · simp only [h, if_true] at heval
        cases heval
        rfl
      · simp only [h, if_false] at heval
        cases heval
        rfl

theorem switch_never_halt : SwitchNeverHaltAussage := by
  intro op s outcome heval
  cases outcome with
  | mk st res =>
      cases res <;> rfl

theorem switch_satisfiable : SwitchSatisfiableAussage := by
  let s : ThreadState :=
    { current := 0
      contexts := [(0, { pc := 1, cycles := 2 }), (1, { pc := 3, cycles := 4 })]
      authority := [(0, 7), (1, 9)]
      domains := [(0, 5), (1, 5)] }
  have hadm : switchAdmissible s s.current 1 = true := by
    apply (switchAdmissible_iff s 0 1).2
    refine ⟨?_, ?_, ?_⟩
    · simp only [hasThread, s, List.any_cons, List.any_nil, beq_self_eq_true, Bool.true_or]
    · simp only [hasThread, s, List.any_cons, List.any_nil,
        beq_eq_false_iff_ne.mpr Nat.zero_ne_one, beq_self_eq_true, Bool.false_or,
        Bool.true_or]
    · exact sameDomainAdmits s 0 1 5
        (by simp only [threadDomain, s, List.find?_cons, beq_self_eq_true, Option.map_some])
        (by simp only [threadDomain, s, List.find?_cons, List.find?_nil,
          beq_eq_false_iff_ne.mpr Nat.zero_ne_one, beq_self_eq_true, if_false, if_true,
          Option.map_some])
  obtain ⟨next, heval, hcurrent, hlive⟩ := switch_context s 1 0 hadm
  exact ⟨s, 1, 0, (next, .switched s.current 1), hadm, heval, rfl, hcurrent⟩

end Gabbro.Core.Ast.LowLevel.ThreadSwitch
