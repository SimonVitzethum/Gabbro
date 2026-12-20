module

public import Core.Trusted.Proofs.K3.Goal.FreeSpawn.FreePmGuaranteesA
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The per-event predicates for the A guarantees at `p_preempt` (assignment K3-W6), factored
  out of the assembly in `GuaranteesMainA`: leak freedom at an `endCtx`/`preempt` step,
  spawn-once at the spawn step, declared switches at the spawn step, and the held-handle
  clause of race freedom at an `endCtx` step.
-/

theorem pm_hPmem_free {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {u : CSys} (hu : PmInvFree u) {e : Option CEv} {v : CSys},
    CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u e v →
    ∀ k st, (CEv.emit e)[k]? = some st →
      (fun s r => match r with
        | .endCtx c => (∀ cap ∈ s.held c, ∀ cell, s.cells cap.loc = some cell →
            cap.gen = cell.gen → s.started (s.creator cap.loc cap.gen) = true →
            cell.state ≠ .live) ∧ (∀ l r, s.locks l ≠ some (c, r)) ∧
          (∀ l, s.ticket c l = none)
        | .switchDomain c _ => (∀ cap ∈ s.held c, ∀ cell, s.cells cap.loc = some cell →
            cap.gen = cell.gen → s.started (s.creator cap.loc cap.gen) = true →
            cell.state ≠ .live) ∧ (∀ l r, s.locks l ≠ some (c, r)) ∧
          (∀ l, s.ticket c l = none)
        | .preempt _ c' => (∀ l r, s.locks l ≠ some (c', r)) ∧ (∀ l, s.ticket c' l = none)
        | _ => True) (u.ref.after ((CEv.emit e).take k)) st := by
  intro u hu e v hstep k st hk
  obtain ⟨-, hev, -⟩ := cstep_pm_class_free hf hc hu hstep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hlocks, htickets, hheld, -⟩ := hu.1
  rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨d, cell, w, rfl, -, -⟩ |     ⟨d, cell, w, rfl, -, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨q, d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append] at hk
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk
    · have hlock2 : ∀ l r, u.ref.locks l ≠ some (2, r) := by
        intro l r hlock
        rw [hlocks l] at hlock
        cases hlock
      exact ⟨hlock2, fun l => htickets 2 l⟩
    · exact True.intro
    · exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk
    · have hcap0 : ∀ cap ∈ u.ref.held 0, ∀ cell, u.ref.cells cap.loc = some cell →
          cap.gen = cell.gen → u.ref.started (u.ref.creator cap.loc cap.gen) = true →
          cell.state ≠ .live := by
        intro cap hcap
        rw [hheld 0] at hcap
        exact (List.not_mem_nil hcap).elim
      have hlock0 : ∀ l r, u.ref.locks l ≠ some (0, r) := by
        intro l r hlock
        rw [hlocks l] at hlock
        cases hlock
      exact ⟨hcap0, hlock0, fun l => htickets 0 l⟩
    · exact True.intro
    · exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
/-- No device write is pending at any prefix of a classified event at `p_preempt`:
the invariant's pending list is empty and no classified step queues a write. -/
theorem pm_hPdevPending_free {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {u : CSys} (hu : PmInvFree u) {e : Option CEv} {v : CSys},
    CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u e v →
    ∀ k st, (CEv.emit e)[k]? = some st →
      (u.ref.after ((CEv.emit e).take k)).devPending = [] := by
  intro u hu e v hstep k st hk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpend⟩ := hu.1
  obtain ⟨-, hev, -⟩ := cstep_pm_class_free hf hc hu hstep
  rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨q, d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append] at hk
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact hpend

theorem pm_hPspawn_free {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {u : CSys} (hu : PmInvFree u) {e : Option CEv} {v : CSys},
    CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u e v →
    ∀ k st, (CEv.emit e)[k]? = some st →
      (fun s r => match r with
        | .spawn _ c' _ => s.started c' = false
        | _ => True) (u.ref.after ((CEv.emit e).take k)) st := by
  intro u hu e v hstep k st hk
  obtain ⟨-, hev, -⟩ := cstep_pm_class_free hf hc hu hstep
  rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨d, cell, w, rfl, -, hst2⟩ |     ⟨d, cell, w, rfl, -, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨q, d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append] at hk
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk
    · exact hst2
    · exact True.intro
    · exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
theorem pm_hPswitch_free {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {u : CSys} (hu : PmInvFree u) {e : Option CEv} {v : CSys},
    CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u e v →
    ∀ k st, (CEv.emit e)[k]? = some st →
      switchDeclaredAt (Decl.ofText p_preempt) (u.ref.after ((CEv.emit e).take k)) st := by
  intro u hu e v hstep k st hk
  obtain ⟨-, hev, -⟩ := cstep_pm_class_free hf hc hu hstep
  rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨d, cell, w, rfl, -, -⟩ |     ⟨d, cell, w, rfl, -, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨q, d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append] at hk
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk
    · exact (hu.1.2.2.2.2.1 2).symm
    · exact True.intro
    · exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> exact True.intro
theorem pm_hPrace_free {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {u : CSys} (hu : PmInvFree u) {e : Option CEv} {v : CSys},
    CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u e v →
    ∀ k st, (CEv.emit e)[k]? = some st →
      (fun s r => ∀ c' cap, r = .endCtx c' → cap ∈ s.held c' → False)
        (u.ref.after ((CEv.emit e).take k)) st := by
  intro u hu e v hstep k st hk
  obtain ⟨-, hev, -⟩ := cstep_pm_class_free hf hc hu hstep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hheld, -⟩ := hu.1
  rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨d, cell, w, rfl, -, -⟩ |     ⟨d, cell, w, rfl, -, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨q, d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append] at hk
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk
    · intro c' cap hst hcap
      cases hst
      have hcap' : cap ∈ u.ref.held 0 := hcap
      rw [hheld 0] at hcap'
      exact (List.not_mem_nil hcap').elim
    · intro c' cap hst _; cases hst
    · intro c' cap hst _; cases hst
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst

  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
end Gabbro.Core.Goal.M1
