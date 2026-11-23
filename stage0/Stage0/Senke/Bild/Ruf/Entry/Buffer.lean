module

public import Stage0.Senke.Images.Correctness

@[expose] public section

namespace Gabbro.Stage0

open Runner Runner.IR Runner.Beweis Runner.Mach

/-- A physical store buffer can be nonempty only for an allocated slot. -/
def ImageBuffersAllocated [Kern] (state : Cfg imageTSO (Res T)) : Prop :=
  ∀ thread, state.ths.length ≤ thread → state.ms.1.buf thread = []

private theorem answer_retains_other_buffers [Kern]
    {before after : imageTSO.St} {issuer thread : Nat} {request : Op} {reply : Ans}
    (different : thread ≠ issuer) (answered : imageTSO.ans before issuer request reply after) :
    after.1.buf thread = before.1.buf thread := by
  cases request with
  | rd | fp => rw [answered.1.1]
  | wr =>
    rcases answered.1 with ⟨_, _, same⟩ | ⟨_, _, written⟩
    · rw [same]
    · rw [written]
      simp only [TSt.setBuf, ite_eq_right different]
  | cas =>
    rcases answered.1.2 with ⟨_, _, same⟩ | ⟨_, _, _, _, written⟩
    · rw [same]
    · rw [written]
  | sys call =>
    have host := answered.2
    change (if call = cloneReq then _ else _) at host
    split at host
    · rw [host.1]
    · exact congrFun host.2 thread

theorem _root_.Runner.Mach.ProcessStep.image_buffers_allocated [Kern]
    {before after : Cfg imageTSO (Res T)} {events : List Ev}
    (step : ProcessStep imageTSO actI before events after)
    (allocated : ImageBuffersAllocated before) : ImageBuffersAllocated after := by
  intro thread outside
  cases step with
  | tau saved =>
    obtain ⟨writer, address, value, tail, pending, memory⟩ := saved
    have previous := allocated thread outside
    have different : thread ≠ writer := by
      rintro rfl
      rw [previous] at pending
      cases pending
    change _ = []
    rw [memory]
    simpa only [TSt.setBuf, ite_eq_right different] using previous
  | priv | exit =>
    exact allocated thread (by simpa only [List.length_set] using outside)
  | ask running _ _ answered _ | cloneNo running _ answered _ _ =>
    have previous : before.ths.length ≤ thread := by simpa only [List.length_set] using outside
    have inside := (List.getElem?_eq_some_iff.mp running).1
    have different := Nat.ne_of_gt (inside.trans_le previous)
    exact (answer_retains_other_buffers different answered).trans (allocated thread previous)
  | clone running _ answered _ _ _ =>
    have previous : before.ths.length ≤ thread := by
      have size : before.ths.length + 1 ≤ thread := by
        simpa only [List.length_append, List.length_set, List.length_singleton] using outside
      exact Nat.le_trans (Nat.le_succ _) size
    have inside := (List.getElem?_eq_some_iff.mp running).1
    have different := Nat.ne_of_gt (inside.trans_le previous)
    exact (answer_retains_other_buffers different answered).trans (allocated thread previous)

theorem _root_.Runner.Mach.ProcessPrefix.image_buffers_allocated [Kern]
    {before after : Cfg imageTSO (Res T)} {events : List Ev}
    {steps : Nat} (path : ProcessPrefix imageTSO actI before events steps after)
    (allocated : ImageBuffersAllocated before) : ImageBuffersAllocated after := by
  induction path with
  | nil => exact allocated
  | cons step _ ih => exact ih (step.image_buffers_allocated allocated)

end Gabbro.Stage0
