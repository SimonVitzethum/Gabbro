module

public import Core.Trusted.Proofs.K3.Goal.FreeSpawn.FreeSjReachA
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.GuaranteesA
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The transfer of per-event step predicates along a free-start run at `p_spawnjoin`, and
  the confinement and crash-scoped predicates: the canonical proofs of `GuaranteesA` over
  the free-start classification. The allowed-step helpers are reused unchanged, since the
  classified free-start events emit the canonical steps.
-/

/-- Transfer of a per-event step predicate along a free-start run at `p_spawnjoin`. -/
theorem sj_allSteps_transfer_free {P : State → Step → Prop} {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false)
    (hP : ∀ {u : CSys} (hu : SjInvFree u) {e : Option CEv} {v : CSys},
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v →
      ∀ k st, (CEv.emit e)[k]? = some st → P (u.ref.after ((CEv.emit e).take k)) st) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, SjInvFree s →
      ReachesBy (CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h) s es u →
      AllSteps s.ref (emitted CEv.emit es) P := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    intro k st hk
    cases hk
  | cons e hstep _ ih =>
    have hcl := cstep_sj_class_free hf hc hs hstep
    simp only [emitted, List.flatMap_cons]
    rw [sj_allSteps_append]
    exact ⟨fun k st hk => hP hs hstep k st hk,
      by rw [sj_after_emit hstep]; exact ih hcl.1⟩

/-- The confinement predicate at `p_spawnjoin` from a free start: the spawn step only
    starts an unstarted context and the join step only joins the ended context `1`. -/
theorem sj_confinement_hP_free {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {u : CSys} (hu : SjInvFree u) {e : Option CEv} {v : CSys},
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v →
      ∀ k st, (CEv.emit e)[k]? = some st →
        confinementAt (u.ref.after ((CEv.emit e).take k)) st := by
  intro u hu e v hstep k st hk
  obtain ⟨-, hev, -⟩ := cstep_sj_class_free hf hc hu hstep
  rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -, hst1⟩ |
    ⟨d, cell, w, rfl, -, hendJ⟩ | ⟨d, cell, w, shp, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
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
      Option.some.injEq] at hk <;> subst hk
    · exact hst1
    · exact True.intro
    · exact True.intro
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk
    · exact hendJ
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

/-- The crash-scoped predicate at `p_spawnjoin` from a free start: no emitted step uses a
    handle or allocates. -/
theorem sj_crashScoped_hP_free {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {u : CSys} (hu : SjInvFree u) {e : Option CEv} {v : CSys},
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v →
      ∀ k st, (CEv.emit e)[k]? = some st →
        (fun s st =>
          ((Decl.ofText p_spawnjoin).outside st.ctx = false → ∀ cap, st.capUsed = some cap →
            cap.loc ∈ s.sinceStart ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.gen = cap.gen) ∧
          ∀ c base size label kind purpose d ly ex shp b n, st =
            .alloc c base size label kind purpose d ly ex shp →
            durableOfText p_spawnjoin = some (b, n) → base < b + n → b < base + size →
            base = b ∧ size = n) (u.ref.after ((CEv.emit e).take k)) st := by
  intro u hu e v hstep k st hk
  obtain ⟨-, hev, -⟩ := cstep_sj_class_free hf hc hu hstep
  rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -, -⟩ |
    ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, shp, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append] at hk
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;>
      exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;>
      exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;>
      exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;>
      exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;>
      exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;>
      exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;>
      exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;>
      exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;>
      exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
  · have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_cons, List.length_nil] at hlen
    interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hk <;> subst hk <;>
      exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)

end Gabbro.Core.Goal.M1
