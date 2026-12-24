module

public import Core.Trusted.Axiomatic.Thread.Exec
public import Core.Trusted.Proofs.Memory.Bytes

/-
  The legs of B holding by `ExecutionOfFrom` (indices 35 to 38 of `BList`, in `Goal.bBuiltIn` beside
  0, 3, 10, 17 and 18): `JoinEnded` and `LockFifo` are fields of `Runtime` verbatim, `FaithfulB` is
  `Runtime.fresh`/`Runtime.coherent` for the coherence clauses and the value a load or an outside read
  returns (`ReadValue`), and `PreemptSilent` is `ExecutionOfFrom`'s own silence clauses.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A read access a thread emits returns the bytes it reads of the value `ReadValue` ties to the update it names: only
    a load
    and an exchange that fails emit a read access, with its `ReadValue` premise; every other access writes. -/
theorem thread_access_readValue {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t : TCtl}
    {evs : List (Nat × Ev)} (h : Thread x code hw c t evs) :
    ∀ p ∈ evs, ∀ hh e a d, p.2 = .access hh e a d → e.kind = .read →
      ∃ v, ReadValue x e.loc e.rf v ∧ e.value = e.part.keep v := by
  induction h with
  | done t => intro p hp; cases hp
  | silent dm w hown hins hsil hdm _ _ _ ih => exact ih
  | emit dm w hown hins hem hdm _ _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · subst hp2
      cases hem with
      | load r k off order ty width rf v lb hrv _ _ => exact ⟨v, hrv, rfl⟩
      | rmw => cases hk
      | rmwFail op r k off v order ty width rf old lb g hrv => exact ⟨old, hrv, rfl⟩
      | store => cases hk
    · exact ih p hpm hh e a d hp2 hk
  | tick hown hticked _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · exact ih p hpm hh e a d hp2 hk
  | touch hown hticked _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · exact ih p hpm hh e a d hp2 hk
  | spec dm hown hdm hpc hn htr _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · exact ih p hpm hh e a d hp2 hk
  | stop dm hown hins hdm hend =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · rcases hend.1 p hpm with ⟨m, hm⟩ | hm | hm <;> simp only [hm, reduceCtorEq] at hp2
  | stopCrash dm hown hins hdm hend hres _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · rcases List.mem_append.mp hpm with hpm | hpm
      · rcases hend.1 p hpm with ⟨m, hm⟩ | hm | hm <;> simp only [hm, reduceCtorEq] at hp2
      · rcases List.mem_cons.mp hpm with rfl | hpm
        · cases hp2
        · exact ih p hpm hh e a d hp2 hk
  | answer _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · exact ih p hpm hh e a d hp2 hk
  | crash hres _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · exact ih p hpm hh e a d hp2 hk
  | glitch hglitch hown _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · exact ih p hpm hh e a d hp2 hk
  | undSet hund hown _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · exact ih p hpm hh e a d hp2 hk
  | stopResetDev dm hown hins hdm hend _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · rcases List.mem_append.mp hpm with hpm | hpm
      · rcases hend.1 p hpm with ⟨m, hm⟩ | hm | hm <;> simp only [hm, reduceCtorEq] at hp2
      · rcases List.mem_cons.mp hpm with rfl | hpm
        · cases hp2
        · exact ih p hpm hh e a d hp2 hk
  | resetDev _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · exact ih p hpm hh e a d hp2 hk
  | crashWarm hres _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · exact ih p hpm hh e a d hp2 hk
  | stopCrashWarm dm hown hins hdm hend hres _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · rcases List.mem_append.mp hpm with hpm | hpm
      · rcases hend.1 p hpm with ⟨m, hm⟩ | hm | hm <;> simp only [hm, reduceCtorEq] at hp2
      · rcases List.mem_cons.mp hpm with rfl | hpm
        · cases hp2
        · exact ih p hpm hh e a d hp2 hk
  | glitchPc hglitch hown hnpc _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · cases hp2
    · exact ih p hpm hh e a d hp2 hk

/-- `JoinEnded` of an execution of B: the `joinEnded` field of its runtime. -/
theorem joinEnded_of_executionOfFrom {code : Code} {hw : Hw} {outside device : Ctx → Bool}
    {clearance : Ctx → Nat} {dom0 : Ctx → Nat} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat}
    {x : Execution} (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x) :
    JoinEnded x :=
  h.2.2.2.2.1.joinEnded

/-- `LockFifo` of an execution of B: the four lock fields of its runtime. -/
theorem lockFifo_of_executionOfFrom {code : Code} {hw : Hw} {outside device : Ctx → Bool}
    {clearance : Ctx → Nat} {dom0 : Ctx → Nat} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat}
    {x : Execution} (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x) :
    LockFifo x :=
  ⟨h.2.2.2.2.1.waitsOrdered, h.2.2.2.2.1.lockFifo, h.2.2.2.2.1.waitBeforeAcquire,
    h.2.2.2.2.1.waitOnce⟩

/-- `PreemptSilent` of an execution of B: `ExecutionOfFrom`'s own silence clauses for the victim. -/
theorem preemptSilent_of_executionOfFrom {code : Code} {hw : Hw} {outside device : Ctx → Bool}
    {clearance : Ctx → Nat} {dom0 : Ctx → Nat} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat}
    {x : Execution} (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x) :
    PreemptSilent x outside := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hctxs, _⟩ := h
  intro c hc
  obtain ⟨evs, hevs, hprog, _⟩ := hctxs c
  exact ⟨evs, hevs, (hprog hc).2.2⟩

/-- `FaithfulB` of an execution of B: coherence is the runtime's, and a plain read's value is the start
    word by the `ReadValue` of its load or of its outside access. -/
theorem faithfulB_of_executionOfFrom {code : Code} {hw : Hw} {outside device : Ctx → Bool}
    {clearance : Ctx → Nat} {dom0 : Ctx → Nat} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat}
    {x : Execution} (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x) :
    FaithfulB x := by
  obtain ⟨_, _, _, _, hrun, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hctxs, _⟩ := h
  refine ⟨fun j hh e a d hj hk hr => ?_, hrun.coherent, hrun.partsInLine⟩
  refine ⟨?_, hrun.fresh j hh e a d hj (by rw [hk]; decide) hr⟩
  by_cases hdc : outside e.ctx = true
  · obtain ⟨evs, hevs, _, hout⟩ := hctxs e.ctx
    have hmem : (j, Ev.access hh e a d) ∈ evs := hevs.1 j _ hj (Or.inl ⟨rfl, rfl⟩)
    rcases hout hdc (j, Ev.access hh e a d) hmem with
      ⟨m, hm⟩ | ⟨hh2, e2, hp2, hkind2, ho2, hl2, hpart2, -, hread2, -⟩ | hout3
    · cases hm
    · simp only [Ev.access.injEq] at hp2
      obtain ⟨rfl, rfl, _, _⟩ := hp2
      have hrv := hread2 hk
      rw [hr] at hrv
      rw [hpart2, Bytes.keep_whole]
      exact hrv
    · rcases hout3 with hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
        simp only [reduceCtorEq, and_false, false_and, exists_false, or_false] at hm
  · have hdcf : outside e.ctx = false := by
      cases hb : outside e.ctx with
      | false => rfl
      | true => exact absurd hb hdc
    obtain ⟨evs, hevs, hprog, _⟩ := hctxs e.ctx
    have hmem : (j, Ev.access hh e a d) ∈ evs := hevs.1 j _ hj (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨v, hrv, hv⟩ := thread_access_readValue (hprog hdcf).1 (j, Ev.access hh e a d) hmem hh e a d rfl hk
    rw [hr] at hrv
    exact hv.trans (congrArg _ hrv)


end Gabbro.Core.Axiomatic
