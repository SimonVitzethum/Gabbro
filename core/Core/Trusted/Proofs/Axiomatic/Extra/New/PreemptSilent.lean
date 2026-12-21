module

public import Core.Trusted.Axiomatic.Thread.Exec
public import Core.Trusted.Proofs.AB.Sim.Upto
public import Core.Trusted.Proofs.Axiomatic.Extra.Checks

/-
  The silence of a forced-out context for a list execution with no forced exit: the canonical event
  list of a context in a well-formed execution, and the trivial satisfaction of `PreemptSilent`.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
open Gabbro.Core.AB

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
