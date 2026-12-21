module

public import Core.Trusted.Axiomatic.Thread.Exec
public import Core.Trusted.Proofs.AB.Sim.Upto
public import Core.Trusted.Proofs.Axiomatic.Extra.Lock

/-
  The legs of B holding by `ExecutionOfFrom` (indices 35 to 38 of `BList`, in `Goal.bBuiltIn` beside
  0, 3, 10, 17 and 18): `JoinEnded` and `LockFifo` are fields of `Runtime` verbatim, `FaithfulB` is
  `Runtime.fresh`/`Runtime.coherent` for the coherence clauses and the value a load or an outside read
  returns (`ReadValue`), and `PreemptSilent` is `ExecutionOfFrom`'s own silence clauses.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
open Gabbro.Core.AB

/-- A read access a thread emits returns the value `ReadValue` ties to the update it names: only a load
    emits a read access, with its `ReadValue` premise; a store or swap emits a write or RMW access. -/
theorem thread_access_readValue {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t : TCtl}
    {evs : List (Nat × Ev)} (h : Thread x code hw c t evs) :
    ∀ p ∈ evs, ∀ hh e a d, p.2 = .access hh e a d → e.kind = .read →
      ReadValue x e.loc e.rf e.value := by
  induction h with
  | done t => intro p hp; cases hp
  | silent dm w hown hins hsil hdm _ ih => exact ih
  | emit dm w hown hins hem hdm _ ih =>
    intro p hp hh e a d hp2 hk
    rcases List.mem_cons.mp hp with rfl | hpm
    · subst hp2
      cases hem with
      | load r k off order ty width rf v lb hrv _ _ => exact hrv
      | swap r k off v order ty width rf old lb _ _ _ => cases hk
      | store k off v order ty width auth ai _ => cases hk
    · exact ih p hpm hh e a d hp2 hk
  | tick hown hticked hu _ ih =>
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
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hctxs, _⟩ := h
  intro c hc
  obtain ⟨evs, hevs, hprog, _⟩ := hctxs c
  exact ⟨evs, hevs, (hprog hc).2.2⟩

/-- `FaithfulB` of an execution of B: coherence is the runtime's, and a plain read's value is the start
    word by the `ReadValue` of its load or of its outside access. -/
theorem faithfulB_of_executionOfFrom {code : Code} {hw : Hw} {outside device : Ctx → Bool}
    {clearance : Ctx → Nat} {dom0 : Ctx → Nat} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat}
    {x : Execution} (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x) :
    FaithfulB x := by
  obtain ⟨_, _, _, _, hrun, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hctxs, _⟩ := h
  refine ⟨fun j hh e a d hj hk hr => ?_,
    fun j hh e a d w hj hw => hrun.coherent j hh e a d w hj hw⟩
  refine ⟨?_, fun u hu hb => hrun.fresh j hh e a d hj (by rw [hk]; decide) hr u hu hb⟩
  by_cases hdc : outside e.ctx = true
  · obtain ⟨evs, hevs, _, hout⟩ := hctxs e.ctx
    have hmem : (j, Ev.access hh e a d) ∈ evs := hevs.1 j _ hj (Or.inl ⟨rfl, rfl⟩)
    rcases hout hdc (j, Ev.access hh e a d) hmem with
      ⟨m, hm⟩ | ⟨hh2, e2, hp2, hkind2, ho2, hl2, hread2, -⟩ | hout3
    · cases hm
    · simp only [Ev.access.injEq] at hp2
      obtain ⟨rfl, rfl, _, _⟩ := hp2
      have hrv := hread2 hk
      rw [hr] at hrv
      exact hrv
    · rcases hout3 with hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
        simp only [reduceCtorEq, and_false, false_and, exists_false, or_false] at hm
  · have hdcf : outside e.ctx = false := by
      cases hb : outside e.ctx with
      | false => rfl
      | true => exact absurd hb hdc
    obtain ⟨evs, hevs, hprog, _⟩ := hctxs e.ctx
    have hmem : (j, Ev.access hh e a d) ∈ evs := hevs.1 j _ hj (Or.inl ⟨rfl, rfl⟩)
    have hrv := thread_access_readValue (hprog hdcf).1 (j, Ev.access hh e a d) hmem hh e a d rfl hk
    rw [hr] at hrv
    exact hrv

/-- The canonical event list of a context: every event of it (and the crashes) from index `0` on. -/
theorem eventsOf_evsFrom {x : Execution} (hwf : x.WellFormed) (c : Ctx) :
    x.EventsOf c (evsFrom x c 0) := by
  have hcrash : ∀ {e : Ev}, isCrashEv e = true → e = .crash ∨ e = .crashWarm := by
    intro e h
    cases e with
    | crash => exact Or.inl rfl
    | crashWarm => exact Or.inr rfl
    | _ => cases h
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hctx
    refine (mem_evsFrom hwf.domain x.size 0 rfl (i, e)).mpr ⟨Nat.zero_le _, hi, ?_⟩
    rcases hctx with ⟨h1, h2⟩ | rfl | rfl
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr rfl
    · exact Or.inr rfl
  · intro p hp
    have hm := (mem_evsFrom hwf.domain x.size 0 rfl p).mp hp
    refine ⟨hm.2.1, ?_⟩
    rcases hm.2.2 with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (hcrash h1)
  · have hsorted := (evsFrom_sorted x c x.size 0 rfl).1
    refine hsorted.imp_of_mem (fun {p q} hp hq hpq => ?_)
    have hpm := (mem_evsFrom hwf.domain x.size 0 rfl p).mp hp
    have hqm := (mem_evsFrom hwf.domain x.size 0 rfl q).mp hq
    rcases hpm.2.2 with ⟨hpctx, hpo⟩ | hpcrash
    · rcases hqm.2.2 with ⟨hqctx, hqo⟩ | hqcrash
      · rcases hwf.poTotal p.1 q.1 _ _ (by omega) hpm.2.1 hqm.2.1 (by rw [hpctx, hqctx]) hpo hqo with
          hpo' | hpo'
        · exact Hb.po hpo'
        · exact absurd (hwf.hbForward _ _ (Hb.po hpo')) (by omega)
      · exact hwf.crashIn q.1 p.1 (by
          rcases hcrash hqcrash with hqe | hqe
          · exact Or.inl (hqe ▸ hqm.2.1)
          · exact Or.inr (hqe ▸ hqm.2.1)) hpq
    · exact hwf.crashOut p.1 q.1 (by
        rcases hcrash hpcrash with hpe | hpe
        · exact Or.inl (hpe ▸ hpm.2.1)
        · exact Or.inr (hpe ▸ hpm.2.1)) ⟨q.2, hqm.2.1⟩ hpq

/-- A well-formed list execution with no forced exit keeps `PreemptSilent` trivially. -/
theorem preemptSilent_of_noPreempt {evs : List Ev} {dom : Ctx → Nat} {outside : Ctx → Bool}
    (hwf : (Execution.ofList evs dom).WellFormed) (h : noPreemptEv evs = true) :
    PreemptSilent (Execution.ofList evs dom) outside := by
  intro c _
  refine ⟨evsFrom (Execution.ofList evs dom) c 0, eventsOf_evsFrom hwf c,
    fun j c₀ hs shp hj p _ _ => ?_, fun j c₀ hs shp hj p _ _ _ => ?_⟩ <;>
    · have hmem := List.all_eq_true.mp h _ (mem_of_event hj)
      simp only [noPreemptEv] at hmem
      cases hmem

end Gabbro.Core.Axiomatic
