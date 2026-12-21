module
public import Core.Trusted.Proofs.Axiomatic.Extra.Lock
public import Core.Trusted.Proofs.Axiomatic.Extra.New.PreemptSilent
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
import Mathlib.Tactic.IntervalCases
/-
  Mutual exclusion over B with ticket order kept: two contexts wait for one lock, the first acquires
  it, a mark of the first hands happens-before to a requirement of the second, and the second acquires
  it still unreleased. The second acquisition follows its wait, the waits are ordered, and the first
  acquisition happens-before the second through the mark and the requirement, so `LockFifo` holds
  while `LockExclusive` fails.
-/
@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event list for mutual-exclusion independence with ticket order kept: two waits, two
acquisitions, and a mark and requirement handing happens-before from the first acquisition to the
second wait. -/
def evsEx2 : List Ev := [.lockWait 0 7, .lockAcquire 0 7 1, .mark 0 0, .require 1 0, .lockWait 1 7,
  .lockAcquire 1 7 1]

/-- The run for mutual-exclusion independence with ticket order kept. -/
def xEx2 : Execution := Execution.ofList evsEx2 (fun _ => 0)

/-- Every event of the exclusion run is one of its six entries. -/
theorem xEx2_cases : ∀ i (e : Ev), xEx2.event i = some e →
    (i = 0 ∧ e = .lockWait 0 7) ∨ (i = 1 ∧ e = .lockAcquire 0 7 1) ∨ (i = 2 ∧ e = .mark 0 0) ∨
      (i = 3 ∧ e = .require 1 0) ∨ (i = 4 ∧ e = .lockWait 1 7) ∨ (i = 5 ∧ e = .lockAcquire 1 7 1) := by
  intro i e h
  have h' : ([.lockWait 0 7, .lockAcquire 0 7 1, .mark 0 0, .require 1 0, .lockWait 1 7,
      .lockAcquire 1 7 1] : List Ev)[i]? = some e := h
  have hlt : i < 6 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inr (Or.inl ⟨rfl, h'.symm⟩)
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inr (Or.inr (Or.inl ⟨rfl, h'.symm⟩))
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h'.symm⟩)))
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h'.symm⟩))))
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h'.symm⟩))))

/-- Membership in the exclusion list is one of its six entries. -/
theorem xEx2_mem_cases : ∀ {e : Ev}, e ∈ evsEx2 →
    e = .lockWait 0 7 ∨ e = .lockAcquire 0 7 1 ∨ e = .mark 0 0 ∨ e = .require 1 0 ∨
      e = .lockWait 1 7 ∨ e = .lockAcquire 1 7 1 := by
  intro e he
  simp only [evsEx2, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he
/-- An event of the exclusion run lies in its list. -/
theorem xEx2_mem_of {l : Nat} {e : Ev} (h : xEx2.event l = some e) : e ∈ evsEx2 :=
  List.mem_of_getElem? h
/-- Every synchronisation of the exclusion run goes forward in the index. -/
theorem xEx2_sw_fwd : ∀ i j, Sw xEx2 i j → i < j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩
  · have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · obtain ⟨hlt, -⟩ := h
    exact hlt
  · have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx2_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx2_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx2_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx2_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx2_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx2_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx2_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xEx2_cases i _ hp.1
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The exclusion run is well formed. -/
theorem xEx2_wf : xEx2.WellFormed := ofList_wf _ _ xEx2_sw_fwd

/-- The exclusion run gives away no handle. -/
theorem xEx2_noGives : ∀ c h s, ¬ xEx2.Gives c h s := by
  intro c h s hg
  simp only [Execution.Gives] at hg
  rcases hg with ⟨size, owner, label, kind, purpose, dur, _, _, heq, _⟩ |
    ⟨size, owner, label, kind, purpose, dur, _, _, _, heq, _⟩ | ⟨d, a, _, heq⟩ | ⟨d, _, heq⟩ | ⟨h0, _, heq, _, _⟩ | ⟨_, _, _, heq, _⟩ <;>
    rcases xEx2_mem_cases (xEx2_mem_of heq) with h | h | h | h | h | h <;> cases h

/-- No context holds a handle in the exclusion run. -/
theorem xEx2_noHolds : ∀ c h i, ¬ xEx2.Holds c h i := by
  intro c h i hh
  obtain ⟨s, _, hg, _⟩ := hh
  exact xEx2_noGives _ _ _ hg

/-- The exclusion run ends no cell. -/
theorem xEx2_noEnds : ∀ f base gen, ¬ xEx2.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
    rcases xEx2_mem_cases (xEx2_mem_of heq) with h | h | h | h | h | h <;> cases h

/-- The exclusion run is temporally safe. -/
theorem xEx2_temporal : Temporal xEx2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hu : False).elim
  · intro i c key dest hev
    rcases xEx2_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xEx2_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    exact (xEx2_noEnds f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hc := xEx2_cases a _ heq <;> rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2

  · intro i l w h e hi _
    rcases xEx2_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- Program order of the exclusion run links each wait to its acquisition and the mark to the
acquisitions of its context. -/
theorem xEx2_po01 : xEx2.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩
theorem xEx2_po12 : xEx2.po 1 2 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩
theorem xEx2_po34 : xEx2.po 3 4 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩
theorem xEx2_po45 : xEx2.po 4 5 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Happens-before of the exclusion run goes forward. -/
theorem xEx2_hb : ∀ a b, Hb xEx2 a b → a < b :=
  fun a b h => hb_forward_of (ofList_po_forward _ _) xEx2_sw_fwd h

/-- The mark hands happens-before to the requirement. -/
theorem xEx2_hb23 : Hb xEx2 2 3 :=
  Hb.sw (Or.inr (Or.inl ⟨by omega, Or.inr (Or.inl ⟨0, 1, 0, rfl, rfl⟩)⟩))

/-- The first wait of the exclusion run happens-before the second. -/
theorem xEx2_hb04 : Hb xEx2 0 4 :=
  Hb.sw (Or.inr (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨0, 1, 7, rfl, rfl⟩))))))))⟩))

/-- The first acquisition of the exclusion run happens-before the second. -/
theorem xEx2_hb15 : Hb xEx2 1 5 :=
  Hb.trans (Hb.po xEx2_po12) (Hb.trans xEx2_hb23 (Hb.trans (Hb.po xEx2_po34) (Hb.po xEx2_po45)))

/-- No crash lies between any two events of the exclusion run. -/
theorem xEx2_noCrash : ∀ a b, ¬ xEx2.CrashBetween a b := by
  rintro a b ⟨k, hk, _⟩
  rcases hk with hk | hk <;>
    (rcases xEx2_cases k _ hk with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
      simp only [reduceCtorEq] at heq)

/-- The exclusion run keeps lock discipline: no context acquires a lock it already holds. -/
theorem xEx2_lockDiscipline : LockDiscipline xEx2 := by
  refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩
  · rcases xEx2_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      refine ⟨fun ⟨s, _, hpo, hs, _, _⟩ => ?_, fun s l' r' hpo hs _ => ?_⟩
      · rcases xEx2_cases s _ hs with ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
        · cases heq2
        · exact absurd hpo.1 (by omega)
        · cases heq2
        · cases heq2
        · cases heq2
        · simp only [Ev.lockAcquire.injEq] at heq2
          cases heq2.1
      · rcases xEx2_cases s _ hs with ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
        · cases heq2
        · exact absurd hpo.1 (by omega)
        · cases heq2
        · cases heq2
        · cases heq2
        · simp only [Ev.lockAcquire.injEq] at heq2
          cases heq2.1
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      refine ⟨fun ⟨s, _, hpo, hs, _, _⟩ => ?_, fun s l' r' hpo hs _ => ?_⟩
      · rcases xEx2_cases s _ hs with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩
        · cases heq2
        · simp only [Ev.lockAcquire.injEq] at heq2
          cases heq2.1
        · cases heq2
        · cases heq2
        · cases heq2
        · exact absurd hpo.1 (by omega)
      · rcases xEx2_cases s _ hs with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩
        · cases heq2
        · simp only [Ev.lockAcquire.injEq] at heq2
          cases heq2.1
        · cases heq2
        · cases heq2
        · cases heq2
        · exact absurd hpo.1 (by omega)
  · rcases xEx2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The exclusion run keeps ticket order. -/
theorem xEx2_lockFifo : LockFifo xEx2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j c c' l hi hj hij
    rcases xEx2_cases i _ hi with ⟨rfl, hi2⟩ | ⟨_, hi2⟩ | ⟨_, hi2⟩ | ⟨_, hi2⟩ | ⟨rfl, hi2⟩ | ⟨_, hi2⟩ <;>
      rcases xEx2_cases j _ hj with ⟨rfl, hj2⟩ | ⟨_, hj2⟩ | ⟨_, hj2⟩ | ⟨_, hj2⟩ | ⟨rfl, hj2⟩ | ⟨_, hj2⟩ <;>
      cases hi2 <;> cases hj2 <;>
      first
        | exact (hij rfl).elim
        | exact Or.inl xEx2_hb04
        | exact Or.inr xEx2_hb04
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ h1 h2 hc hb12 ha2 _ _
    rcases xEx2_cases w₁ _ h1 with ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩
    · cases heq
      rcases xEx2_cases w₂ _ h2 with ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩
      · cases heq2
        exact (hc rfl).elim
      · cases heq2
      · cases heq2
      · cases heq2
      · cases heq2
        rcases xEx2_cases a₂ _ ha2 with ⟨_, heq3⟩ | ⟨_, heq3⟩ | ⟨_, heq3⟩ | ⟨_, heq3⟩ | ⟨_, heq3⟩ | ⟨rfl, heq3⟩
        · cases heq3
        · simp only [Ev.lockAcquire.injEq] at heq3
          cases heq3.1
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
          exact ⟨1, 1, rfl, Hb.po xEx2_po01, xEx2_hb15⟩
      · cases heq2
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      rcases xEx2_cases w₂ _ h2 with ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩
      · cases heq2
        exact absurd (xEx2_hb 4 0 hb12) (by omega)
      · cases heq2
      · cases heq2
      · cases heq2
      · cases heq2
        exact (hc rfl).elim
      · cases heq2
    · cases heq
  · intro a c l r ha
    rcases xEx2_cases a _ ha with ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      refine ⟨0, rfl, Hb.po xEx2_po01, xEx2_noCrash 0 1, fun k r' hk hb => ?_⟩
      rcases xEx2_cases k _ hk with ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩
      · cases heq2
      · intro hb2
        exact absurd (xEx2_hb 1 1 hb2) (by omega)
      · cases heq2
      · cases heq2
      · cases heq2
      · intro hb2
        exact absurd (xEx2_hb 5 1 hb2) (by omega)
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      refine ⟨4, rfl, Hb.po xEx2_po45, xEx2_noCrash 4 5, fun k r' hk hb => ?_⟩
      rcases xEx2_cases k _ hk with ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩
      · cases heq2
      · exact absurd (xEx2_hb 4 1 hb) (by omega)
      · cases heq2
      · cases heq2
      · cases heq2
      · intro hb2
        exact absurd (xEx2_hb 5 5 hb2) (by omega)
  · intro w₁ w₂ c l h1 h2 hb
    rcases xEx2_cases w₁ _ h1 with ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩
    · cases heq
      rcases xEx2_cases w₂ _ h2 with ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩
      · cases heq2
        exact absurd (xEx2_hb 0 0 hb) (by omega)
      · cases heq2
      · cases heq2
      · cases heq2
      · cases heq2
      · cases heq2
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      rcases xEx2_cases w₂ _ h2 with ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩
      · cases heq2
      · cases heq2
      · cases heq2
      · cases heq2
      · cases heq2
        exact absurd (xEx2_hb 4 4 hb) (by omega)
      · cases heq2
    · cases heq

/-- The exclusion run satisfies every guarantee that needs a memory event. -/
theorem xEx2_memory : Spatial xEx2 ∧ Disjoint xEx2 ∧ RaceFree xEx2 ∧
    Current xEx2 ∧ NoLeak xEx2 ∧ Confined xEx2 := by
  have hsize : ∀ a b s g o l k p, xEx2.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hc := xEx2_cases a _ heq <;> rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
    intro i h e a d hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i h e hi
      have hc := xEx2_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hc := xEx2_cases a _ heq <;> rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
  · refine ⟨?_, ?_, ?_⟩
    intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      have hc := xEx2_cases j _ hdrain
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      have hc := xEx2_cases i _ hdrain
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xEx2_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c m ch r a hi
      have hc := xEx2_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      have hc := xEx2_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi hh
      have hc := xEx2_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xEx2_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xEx2_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi hh
      have hc := xEx2_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xEx2_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xEx2_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hsx l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xEx2_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xEx2_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
/-- The exclusion run keeps cryptographic hygiene. -/
theorem xEx2_crypto : CryptoHygiene xEx2 := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    rcases hc with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hcases := xEx2_cases n _ heq <;> rcases hcases with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
  · intro i c key nonce purpose algo d nf hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur fa fb hct
    constructor <;> intro n size owner label purpose hc
    · have hc := xEx2_cases i _ hct
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · have hc := xEx2_cases i _ hct
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

  · intro i hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

  · intro i hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The exclusion run satisfies every control, flow and secret guarantee but time. -/
theorem xEx2_rest :
    LockDiscipline xEx2 ∧ AskProvenance xEx2 ∧ NoDownFlow xEx2 ∧ Erasure xEx2 (fun _ => false) ∧ BudgetsMet xEx2 (fun _ => some 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact xEx2_lockDiscipline
  · intro _ _ i c m _ _ hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xEx2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hi => ?_,
      fun i h hi => ?_⟩
    · rcases xEx2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xEx2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        (rcases xEx2_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        (rcases xEx2_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · exact ofList_budgetsMet _ 1 8
      (by intro e he
          rcases xEx2_mem_cases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.zero_le _)
      (by show (6:ℕ) ≤ 8; omega)

/-- The exclusion run keeps constant time: it has no comparison. -/
theorem xEx2_const : ConstTime xEx2 (some 0) := by
  intro i c a b dur fa fb n hi hn
  cases hn
  have hc := xEx2_cases i _ hi
  rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

theorem xEx2_required : Required xEx2 := by
  intro i c p hi
  rcases xEx2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
  · cases heq
  · cases heq
  · cases heq
  · cases heq
    exact ⟨2, 0, rfl, xEx2_hb23, xEx2_noCrash 2 3⟩
  · cases heq
  · cases heq

/-- The exclusion run violates mutual exclusion: neither acquisition is released. -/
theorem xEx2_viol : ¬ LockExclusive xEx2 := by
  intro h
  rcases h 1 5 0 1 7 1 1 rfl rfl (by decide) with ⟨t, ht, _⟩ | ⟨t, ht, _⟩ | hcb | hcb
  · rcases xEx2_cases t _ ht with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xEx2_cases t _ ht with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact noCrashBetween_ofList rfl hcb
  · exact noCrashBetween_ofList rfl hcb

/-- Mutual exclusion is independent: the exclusion run satisfies every other guarantee. -/
theorem xEx2_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 17 → (GuaranteeList xEx2 (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList xEx2 (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false) true)[17]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xEx2.WellFormed; exact xEx2_wf
    · show Spatial xEx2; exact xEx2_memory.1
    · show Temporal xEx2; exact xEx2_temporal
    · show Disjoint xEx2; exact xEx2_memory.2.1
    · show RaceFree xEx2; exact xEx2_memory.2.2.1
    · show Current xEx2; exact xEx2_memory.2.2.2.1
    · show NoLeak xEx2; exact xEx2_memory.2.2.2.2.1
    · show Confined xEx2; exact xEx2_memory.2.2.2.2.2
    · show LockDiscipline xEx2; exact xEx2_rest.1
    · show AskProvenance xEx2; exact xEx2_rest.2.1
    · show ConstTime xEx2 (some 0); exact xEx2_const
    · show NoDownFlow xEx2; exact xEx2_rest.2.2.1
    · show CryptoHygiene xEx2; exact xEx2_crypto
    · show Erasure xEx2 (fun _ => false); exact xEx2_rest.2.2.2.1
    · show BudgetsMet xEx2 (fun _ => some 8); exact xEx2_rest.2.2.2.2
    · show Required xEx2; exact xEx2_required
    · show CrashConsistent xEx2 (fun _ => true) true; exact crash_ofList _ _ rfl
    · exact (hne rfl).elim
    · show ReadsFromReal xEx2; exact readsFromReal_ofList _ _ rfl
  · show ¬ LockExclusive xEx2; exact xEx2_viol

/-- The exclusion run keeps every further leg under the neutral parameters. -/
theorem extra_xEx2 : ∀ j, j < 20 →
    (bExtraList xEx2 (BParams.neutral (some 0) (fun _ => some 8) (fun _ => true))).getD j True := by
  exact extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl)
    (typed_of rfl) (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl)
    (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _) (faithfulB_of rfl) (joinEnded_of rfl) xEx2_lockFifo
    (preemptSilent_of_noPreempt xEx2_wf rfl)

end Gabbro.Core.Axiomatic
