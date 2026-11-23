module

public import Stage0.Senke.Images.Correctness

@[expose] public section

namespace Gabbro.Stage0

open Runner Runner.IR Runner.Beweis Runner.Mach

variable [Kern]

/-- A continuing host step identifies its issuer, the effect of a
    thread exit and the unchanged slots. Process exit ends the trace. -/
theorem image_step_host_origin {before after : Cfg imageTSO (Res T)} {event : Ev}
    (observed : ProcessStep imageTSO actI before [event] after) :
    (∃ resume, before.ths[event.1]? = some (some (.ask (.sys event.2.1) resume)) ∧
      ((Op.sys event.2.1).special = false →
        after.ths = before.ths.set event.1 (some (resume event.2.2))) ∧
      ((event.2.2 = none ∧ event.2.1.nr.toNat = NR_EXIT ∧
          after = ⟨before.ms, before.ths.set event.1 none⟩) ∨
        imageTSO.ans before.ms event.1 (.sys event.2.1) event.2.2 after.ms)) ∧
    (∀ thread, thread ≠ event.1 → thread < before.ths.length → after.ths[thread]? = before.ths[thread]?) ∧
    event.2.1.nr.toNat ≠ NR_EXIT_GROUP ∧
    (event.2.1.nr.toNat = NR_EXIT → event.2.2 = none ∧ after = ⟨before.ms, before.ths.set event.1 none⟩) := by
  generalize visible : [event] = events at observed
  cases observed with
  | tau | priv => cases visible
  | @ask thread control next request resume answer memory running action ordinary answered continued =>
    cases control <;> cases action
    cases request with
    | rd | wr | cas | fp => cases visible
    | sys packet =>
      cases visible
      have notExit : packet.nr.toNat ≠ NR_EXIT := by
        intro equal
        simp only [Op.special, equal, beq_self_eq_true, Bool.true_or] at ordinary
        cases ordinary
      have notGroup : packet.nr.toNat ≠ NR_EXIT_GROUP := by
        intro equal
        simp only [Op.special, equal, beq_self_eq_true, Bool.or_true, Bool.true_or] at ordinary
        cases ordinary
      exact ⟨⟨_, running, fun _ => by cases continued; rfl, .inr answered⟩,
        (fun _ other _ => List.getElem?_set_ne (Ne.symm other)), notGroup, fun equal => (notExit equal).elim⟩
  | @exit thread control request resume running action number =>
    cases control <;> cases action
    cases visible
    have special : (Op.sys request).special = true := by simp only [Op.special, number, beq_self_eq_true, Bool.true_or]
    exact ⟨⟨_, running, fun ordinary => Bool.noConfusion (special.symm.trans ordinary),
      .inl ⟨rfl, number, rfl⟩⟩, (fun _ other _ => List.getElem?_set_ne (Ne.symm other)),
      fun equal => (by decide : NR_EXIT ≠ NR_EXIT_GROUP) (number.symm.trans equal), fun _ => ⟨rfl, rfl⟩⟩
  | @cloneNo thread control next resume answer memory running action answered refused continued =>
    cases control <;> cases action
    cases visible
    have special : (Op.sys cloneReq).special = true := by decide
    exact ⟨⟨_, running, fun ordinary => Bool.noConfusion (special.symm.trans ordinary),
      .inr answered⟩, (fun _ other _ => List.getElem?_set_ne (Ne.symm other)),
      (by decide : cloneReq.nr.toNat ≠ NR_EXIT_GROUP),
      fun equal => ((by decide : cloneReq.nr.toNat ≠ NR_EXIT) equal).elim⟩
  | @clone thread control next child resume id extra memory running action answered created continued started =>
    cases control <;> cases action
    cases visible
    have special : (Op.sys cloneReq).special = true := by decide
    refine ⟨⟨_, running, fun ordinary => Bool.noConfusion (special.symm.trans ordinary),
      .inr answered⟩, ?_, (by decide : cloneReq.nr.toNat ≠ NR_EXIT_GROUP),
      fun equal => ((by decide : cloneReq.nr.toNat ≠ NR_EXIT) equal).elim⟩
    intro index other present
    rw [List.getElem?_append_left (by simpa only [List.length_set] using present)]
    exact List.getElem?_set_ne (Ne.symm other)

/-- An ordinary host response takes the exact continuation of its
    issuing slot and supplies the actual host memory effect. -/
theorem image_step_ordinary_host_response {before after : Cfg imageTSO (Res T)} {thread : Nat}
    {request : Req} {answer : Ans} {resume : Ans → Res T}
    (observed : ProcessStep imageTSO actI before [(thread, request, answer)] after)
    (running : before.ths[thread]? = some (some (.ask (.sys request) resume)))
    (ordinary : (Op.sys request).special = false) :
    (after.ths = before.ths.set thread (some (resume answer))) ∧
      imageTSO.ans before.ms thread (.sys request) answer after.ms := by
  obtain ⟨⟨actual, exactSlot, controls, origin⟩, _⟩ := image_step_host_origin observed
  have same : actual = resume :=
    (Res.ask.inj (Option.some.inj (Option.some.inj (exactSlot.symm.trans running)))).2
  refine ⟨same ▸ controls ordinary, ?_⟩
  rcases origin with ⟨_, exit, _⟩ | answered
  · simp only [Op.special, exit, beq_self_eq_true, Bool.true_or] at ordinary
    cases ordinary
  · exact answered

end Gabbro.Stage0
