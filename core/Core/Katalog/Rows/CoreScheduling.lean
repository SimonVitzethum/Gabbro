module
public import Core.Katalog.Rows.Typen
public import Core.Katalog.Rows.Hammering

@[expose] public section

namespace Gabbro.Core.Katalog.Rows

/-- At every time, the siblings of one physical core run contexts of at most one domain of every
    pair declared isolated in time. Two different domains of such a pair never share a core at the
    same moment; domains not isolated in time stay unrestricted. -/
def CoreScheduled (iso : Domain → Domain → Bool)
    (assign : Nat → Core → Option Domain) : Prop :=
  ∀ t k₁ k₂, Core.sibling k₁ k₂ →
    ∀ a, assign t k₁ = some a →
    ∀ b, assign t k₂ = some b →
    ¬ (a ≠ b ∧ iso a b = true)

/-- A periodic core-scheduling plan: a positive period and a finite table of slot, hardware thread
    and domain. A thread absent from a slot is idle there. The plan is catalogue-side data, not a
    per-program witness. -/
structure CoreSchedulePlan where
  period : Nat
  table : List (Nat × Core × Domain)
  deriving DecidableEq, Repr

/-- The domain a plan runs on a thread at time `t`, looked up in the slot `t % period`. -/
def CoreSchedulePlan.assign (p : CoreSchedulePlan) (t : Nat) (k : Core) : Option Domain :=
  if p.period = 0 then none else
  (p.table.find? (fun e => decide (e.1 = t % p.period ∧ e.2.1 = k))).map (fun e => e.2.2)

/-- A plan is well formed when its period is positive, every slot lies inside the period and no
    thread has two entries in one slot. -/
abbrev CoreSchedulePlanWohlgeformtAussage (p : CoreSchedulePlan) : Prop :=
  0 < p.period ∧
  (∀ e ∈ p.table, e.1 < p.period) ∧
  ∀ e₁ ∈ p.table, ∀ e₂ ∈ p.table,
    e₁.1 = e₂.1 → e₁.2.1 = e₂.2.1 → e₁.2.2 = e₂.2.2

/-- Looking up the slot number does not depend on how often the period has elapsed. -/
theorem CoreSchedulePlan.assign_mod (p : CoreSchedulePlan)
    (hwf : CoreSchedulePlanWohlgeformtAussage p) (t : Nat) (k : Core) :
    p.assign (t % p.period) k = p.assign t k := by
  have hpos : p.period ≠ 0 := Nat.ne_of_gt hwf.1
  unfold CoreSchedulePlan.assign
  rw [if_neg hpos, if_neg hpos]
  rw [Nat.mod_eq_of_lt (Nat.mod_lt t hwf.1)]

/-- A well-formed plan assigns a listed thread exactly the domain its entry names. -/
theorem CoreSchedulePlan.assign_some (p : CoreSchedulePlan)
    (hwf : CoreSchedulePlanWohlgeformtAussage p) :
    ∀ e ∈ p.table, p.assign e.1 e.2.1 = some e.2.2 := by
  intro e he
  have hpos : p.period ≠ 0 := Nat.ne_of_gt hwf.1
  have hmod : e.1 % p.period = e.1 := Nat.mod_eq_of_lt (hwf.2.1 e he)
  unfold CoreSchedulePlan.assign
  rw [if_neg hpos]
  cases hfind : p.table.find?
      (fun x => decide (x.1 = e.1 % p.period ∧ x.2.1 = e.2.1)) with
  | none =>
      have hbad := (List.find?_eq_none).1 hfind e he
      have hself : decide (e.1 = e.1 % p.period ∧ e.2.1 = e.2.1) = true := by
        rw [hmod, decide_eq_true_eq]
        exact ⟨rfl, rfl⟩
      exact (hbad hself).elim
  | some x =>
      have hxpred := List.find?_some hfind
      rw [decide_eq_true_eq] at hxpred
      have hxslot : x.1 = e.1 := by
        rw [hmod] at hxpred
        exact hxpred.1
      have hxcore : x.2.1 = e.2.1 := hxpred.2
      have hxmem := List.mem_of_find?_eq_some hfind
      have hdom : x.2.2 = e.2.2 := hwf.2.2 x hxmem e he hxslot hxcore
      simp only [hfind, Option.map_some, hdom]

/-- A plan assigns a domain at a time and thread exactly when a table entry supplies it. -/
theorem CoreSchedulePlan.assign_eq_some_iff (p : CoreSchedulePlan)
    (hwf : CoreSchedulePlanWohlgeformtAussage p) (t : Nat) (k : Core) (d : Domain) :
    p.assign t k = some d ↔
      ∃ e ∈ p.table, e.1 = t % p.period ∧ e.2.1 = k ∧ e.2.2 = d := by
  constructor
  · intro h
    have hpos : p.period ≠ 0 := Nat.ne_of_gt hwf.1
    unfold CoreSchedulePlan.assign at h
    rw [if_neg hpos] at h
    cases hfind : p.table.find?
        (fun x => decide (x.1 = t % p.period ∧ x.2.1 = k)) with
    | none =>
        simp only [hfind, Option.map_none] at h
        cases h
    | some x =>
        have hxpred := List.find?_some hfind
        rw [decide_eq_true_eq] at hxpred
        have hxmem := List.mem_of_find?_eq_some hfind
        simp only [hfind, Option.map_some, Option.some.injEq] at h
        exact ⟨x, hxmem, hxpred.1, hxpred.2, h⟩
  · rintro ⟨e, he, hslot, hcore, hdom⟩
    rw [← hdom]
    rw [← CoreSchedulePlan.assign_mod p hwf t k]
    have ha := CoreSchedulePlan.assign_some p hwf e he
    simpa only [hslot, hcore] using ha

/-- The decision of the scheduling condition over a finite periodic plan. -/
def coreScheduledPlan (iso : Domain → Domain → Bool) (p : CoreSchedulePlan) : Bool :=
  decide (∀ e₁ ∈ p.table, ∀ e₂ ∈ p.table,
    e₁.1 = e₂.1 → Core.sibling e₁.2.1 e₂.2.1 →
    ¬ (e₁.2.2 ≠ e₂.2.2 ∧ iso e₁.2.2 e₂.2.2 = true))

/-- The finite decision agrees with the scheduling condition on the plan's assignment. -/
theorem coreScheduledPlan_iff (iso : Domain → Domain → Bool) (p : CoreSchedulePlan)
    (hwf : CoreSchedulePlanWohlgeformtAussage p) :
    coreScheduledPlan iso p = true ↔ CoreScheduled iso p.assign := by
  constructor
  · intro h t k₁ k₂ hsib a ha b hb hvid
    rcases hvid with ⟨hne, hiso⟩
    rw [coreScheduledPlan, decide_eq_true_eq] at h
    rcases (CoreSchedulePlan.assign_eq_some_iff p hwf t k₁ a).1 ha with
      ⟨e₁, he₁, hs₁, hk₁, hd₁⟩
    rcases (CoreSchedulePlan.assign_eq_some_iff p hwf t k₂ b).1 hb with
      ⟨e₂, he₂, hs₂, hk₂, hd₂⟩
    have hslot : e₁.1 = e₂.1 := by rw [hs₁, hs₂]
    have hsib' : Core.sibling e₁.2.1 e₂.2.1 := by rw [hk₁, hk₂]; exact hsib
    have hbad := h e₁ he₁ e₂ he₂ hslot hsib'
    apply hbad
    constructor
    · rw [hd₁, hd₂]
      exact hne
    · rw [hd₁, hd₂]
      exact hiso
  · intro h
    rw [coreScheduledPlan, decide_eq_true_eq]
    intro e₁ he₁ e₂ he₂ hslot hsib hvid
    rcases hvid with ⟨hne, hiso⟩
    have ha := CoreSchedulePlan.assign_some p hwf e₁ he₁
    have hb := CoreSchedulePlan.assign_some p hwf e₂ he₂
    have hb' : p.assign e₁.1 e₂.2.1 = some e₂.2.2 := by
      rw [hslot]
      exact hb
    exact (h e₁.1 e₁.2.1 e₂.2.1 hsib e₁.2.2 ha e₂.2.2 hb') ⟨hne, hiso⟩

/-- Domains 0 and 1 are isolated in time; no other pair is. -/
def exampleIso (a b : Domain) : Bool :=
  decide (a = 0 ∧ b = 1) || decide (a = 1 ∧ b = 0)

/-- A plan that alternates the two isolated domains on the siblings: at each slot every sibling
    runs a context of the same domain. -/
def alternatingPlan : CoreSchedulePlan :=
  ⟨2, [(0, ⟨0, 0⟩, 0), (0, ⟨1, 0⟩, 0),
       (1, ⟨0, 0⟩, 1), (1, ⟨1, 0⟩, 1)]⟩

/-- A plan that puts the two isolated domains on the siblings at the same slot. -/
def conflictingPlan : CoreSchedulePlan :=
  ⟨2, [(0, ⟨0, 0⟩, 0), (0, ⟨1, 0⟩, 1)]⟩

theorem alternatingPlan_wf : CoreSchedulePlanWohlgeformtAussage alternatingPlan := by
  refine ⟨by simp only [alternatingPlan, Nat.reduceLT], ?_, ?_⟩
  · intro e he
    simp only [alternatingPlan, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp only [alternatingPlan, Nat.reduceLT]
  · intro e₁ he₁ e₂ he₂ hslot hcore
    simp only [alternatingPlan, List.mem_cons, List.mem_nil_iff, or_false] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl <;>
    rcases he₂ with rfl | rfl | rfl | rfl <;>
      simp only [Core.mk.injEq, Nat.reduceEqDiff, reduceCtorEq, false_and, true_and,
        and_false, and_true, imp_false, true_implies] at hslot hcore ⊢ <;> omega

theorem conflictingPlan_wf : CoreSchedulePlanWohlgeformtAussage conflictingPlan := by
  refine ⟨by simp only [conflictingPlan, Nat.reduceLT], ?_, ?_⟩
  · intro e he
    simp only [conflictingPlan, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp only [conflictingPlan, Nat.reduceLT]
  · intro e₁ he₁ e₂ he₂ hslot hcore
    simp only [conflictingPlan, List.mem_cons, List.mem_nil_iff, or_false] at he₁ he₂
    rcases he₁ with rfl | rfl <;>
    rcases he₂ with rfl | rfl <;>
      simp only [Core.mk.injEq, Nat.reduceEqDiff, reduceCtorEq, false_and, true_and,
        and_false, and_true, imp_false, true_implies] at hslot hcore ⊢ <;> omega

/-- Two isolated domains can run on two siblings when the plan alternates them. -/
theorem coreScheduled_satisfiable :
    ∃ (iso : Domain → Domain → Bool) (p : CoreSchedulePlan),
      CoreSchedulePlanWohlgeformtAussage p ∧
      (∃ k₁ k₂ : Core, Core.sibling k₁ k₂ ∧ k₁ ≠ k₂) ∧
      (∃ a b : Domain, a ≠ b ∧ iso a b = true) ∧
      CoreScheduled iso p.assign := by
  refine ⟨exampleIso, alternatingPlan, alternatingPlan_wf, ?_, ?_, ?_⟩
  · refine ⟨⟨0, 0⟩, ⟨1, 0⟩, rfl, ?_⟩
    intro h
    have ht : (0 : Nat) = 1 := congrArg Core.thread h
    omega
  · exact ⟨0, 1, by (intro h; cases h), rfl⟩
  · exact (coreScheduledPlan_iff exampleIso alternatingPlan alternatingPlan_wf).1 rfl

/-- The condition is not vacuous: a simultaneous assignment of two isolated domains to siblings is
    refused. -/
theorem coreScheduled_nonTrivial :
    ∃ (iso : Domain → Domain → Bool) (p : CoreSchedulePlan),
      CoreSchedulePlanWohlgeformtAussage p ∧
      (∃ k₁ k₂ : Core, Core.sibling k₁ k₂ ∧ k₁ ≠ k₂) ∧
      (∃ a b : Domain, a ≠ b ∧ iso a b = true) ∧
      ¬ CoreScheduled iso p.assign := by
  refine ⟨exampleIso, conflictingPlan, conflictingPlan_wf, ?_, ?_, ?_⟩
  · refine ⟨⟨0, 0⟩, ⟨1, 0⟩, rfl, ?_⟩
    intro h
    have ht : (0 : Nat) = 1 := congrArg Core.thread h
    omega
  · exact ⟨0, 1, by (intro h; cases h), rfl⟩
  · intro h
    have hres := h 0 ⟨0, 0⟩ ⟨1, 0⟩ rfl 0 rfl 1 rfl
    exact hres ⟨by (intro h; cases h), rfl⟩

/-- Without an isolated pair every assignment is admissible, whichever cores are siblings. -/
theorem coreScheduled_trivial_without_isolation (assign : Nat → Core → Option Domain) :
    CoreScheduled (fun _ _ => false) assign := by
  intro t k₁ k₂ hsib a ha b hb hvid
  rcases hvid with ⟨hne, hiso⟩
  cases hiso

/-- The premises of the plan decision hold jointly; this is a proof over explicit rows, not a run
    of a checker on a source text. -/
theorem coreScheduledPlan_erfuellbar :
    ∃ (p : CoreSchedulePlan) (iso : Domain → Domain → Bool),
      CoreSchedulePlanWohlgeformtAussage p ∧
      (∃ k₁ k₂ : Core, Core.sibling k₁ k₂ ∧ k₁ ≠ k₂) ∧
      (∃ a b : Domain, a ≠ b ∧ iso a b = true) ∧
      CoreScheduled iso p.assign := by
  refine ⟨alternatingPlan, exampleIso, alternatingPlan_wf, ?_, ?_, ?_⟩
  · refine ⟨⟨0, 0⟩, ⟨1, 0⟩, rfl, ?_⟩
    intro h
    have ht : (0 : Nat) = 1 := congrArg Core.thread h
    omega
  · exact ⟨0, 1, by (intro h; cases h), rfl⟩
  · exact (coreScheduledPlan_iff exampleIso alternatingPlan alternatingPlan_wf).1 rfl

end Gabbro.Core.Katalog.Rows
