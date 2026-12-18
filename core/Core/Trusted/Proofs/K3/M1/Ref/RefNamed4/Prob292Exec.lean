module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Thread

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Every prefix execution of the loop is an execution over B of a loop text
  (NV:292): it is well formed and satisfies the runtime, no context but `0`
  has events, and context `0` follows the constant and the jump.
-/

/-- A prefix execution is a B execution of any text whose code is the constant
    and jump loop, with no outside party, no device, starting domains `0` and
    no durable region, under hardware with constant duration and touch. -/
theorem execsB_loop_prefix {M : CodeModel} {h : Hw} {t : String}
    (hcode : ∀ pc, (M.code t).instr pc =
      if pc = 4 then some (.const 0 7)
      else if pc = 5 then some (.jump 4) else none)
    (hout : ∀ c, (M.decl t).outside c = false)
    (hentry : (M.code t).entry 0 = 4)
    (hdom : ∀ c, M.initDom t c = 0)
    (hdurable : durableOfText t = none)
    (hdur : h.dur = fun _ _ _ => 1) (htouch : h.touch = fun _ _ _ => 0)
    (htc : h.timingCell = fun _ => 0) (n : Nat) :
    M.execsB t h (prefixExec n) := by
  have hconst : (M.code t).instr 4 = some (.const 0 7) := by
    rw [hcode 4]
    exact rfl
  have hjump : (M.code t).instr 5 = some (.jump 4) := by
    rw [hcode 5]
    exact rfl
  refine ⟨⟨prefixExec_wellFormed n, ?_, runtimePrefix n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · funext c
    exact (hdom c).symm
  · intro i l v hi
    exact (noLoop_fault hi).elim
  · intro i hi
    exact (noLoop_crash hi).elim
  · intro _
    exact mcaPrefix n
  · intro i cell w hi
    exact (noLoop_noise hi).elim
  · intro i l hi
    exact (noLoop_writeBack hi).elim
  · intro i l hi
    exact (noLoop_drainDev hi).elim
  · intro i hh e hi
    exact (noLoop_devWrite hi).elim
  · intro c
    by_cases hc : c = 0
    · subst hc
      refine ⟨loopPairs n, eventsOfPrefix_zero n, fun _ => ⟨?_, ?_, ?_, ?_⟩,
        fun ho => by rw [hout 0] at ho; cases ho⟩
      · exact threadLoop hconst hjump hdur htouch htc hentry n
      · intro hne
        exact (hne rfl).elim
      · intro j c₀ hs hj
        exact (noLoop_preempt hj).elim
      · intro j c₀ hs hj
        exact (noLoop_preempt hj).elim
    · refine ⟨[], eventsOfPrefix_ne n hc, fun _ => ⟨Thread.done _, ?_, ?_, ?_⟩,
        fun ho => by rw [hout c] at ho; cases ho⟩
      · intro _ p hp _
        exact absurd hp List.not_mem_nil
      · intro j c₀ hs hj
        exact (noLoop_preempt hj).elim
      · intro j c₀ hs hj
        exact (noLoop_preempt hj).elim
  · rw [hdurable]
    exact rfl
  · intro i c m hi
    exact (noLoop_recv hi).elim
  · intro i hh e a d hi _
    exact (noLoop_access hi).elim
  · intro i l v hi
    exact (noLoop_fault hi).elim
  · intro i c base size gen owner label kind purpose dur ly shp hi _
    exact (noLoop_alloc hi).elim

end Gabbro.Core.Goal.M1.RefNamed
