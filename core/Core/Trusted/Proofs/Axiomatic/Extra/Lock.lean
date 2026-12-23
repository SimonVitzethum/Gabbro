module

public import Core.Trusted.Proofs.Axiomatic.Extra.New.LockHold
import Mathlib.Tactic.IntervalCases

/-
  The second lock execution: one lock taken twice at two ranks breaks the one rank per lock while keeping every
  other leg of B.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {evs : List Ev} {dom : Ctx → Nat}

/-- One lock waited for, taken at rank one, released, and taken again at rank two. -/
def evsRank : List Ev := [.lockWait 0 7, .lockAcquire 0 7 1, .lockRelease 0 7, .lockWait 0 7,
  .lockAcquire 0 7 2]

def xRank : Execution := Execution.ofList evsRank (fun _ => 0)

theorem xRank_cases : ∀ i (e : Ev), xRank.event i = some e →
    (i = 0 ∧ e = .lockWait 0 7) ∨ (i = 1 ∧ e = .lockAcquire 0 7 1) ∨ (i = 2 ∧ e = .lockRelease 0 7) ∨
      (i = 3 ∧ e = .lockWait 0 7) ∨ (i = 4 ∧ e = .lockAcquire 0 7 2) := by
  intro i e h
  have h' : evsRank[i]? = some e := h
  have hlt : i < 5 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact Or.inl ⟨rfl, (Option.some.inj h').symm⟩
  · exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (Option.some.inj h').symm⟩)))

/-- Every event of the rank run is one of its five entries, read off the list. -/
theorem xRank_cases' {i : Nat} {e : Ev} (h : (fun k => evsRank[k]?) i = some e) :
    (i = 0 ∧ e = .lockWait 0 7) ∨ (i = 1 ∧ e = .lockAcquire 0 7 1) ∨ (i = 2 ∧ e = .lockRelease 0 7) ∨
      (i = 3 ∧ e = .lockWait 0 7) ∨ (i = 4 ∧ e = .lockAcquire 0 7 2) :=
  xRank_cases i e h

theorem xRank_noCrash : ∀ a b, ¬ xRank.CrashBetween a b := by
  rintro a b ⟨k, hk, _⟩
  rcases hk with hk | hk <;>
    rcases xRank_cases k _ hk with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

theorem xRank_po01 : xRank.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xRank_po12 : xRank.po 1 2 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xRank_po23 : xRank.po 2 3 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xRank_po34 : xRank.po 3 4 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xRank_po03 : xRank.po 0 3 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xRank_po24 : xRank.po 2 4 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xRank_po13 : xRank.po 1 3 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xRank_po14 : xRank.po 1 4 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Every synchronisation of the rank run goes forward in the index. -/
theorem xRank_sw : ∀ i j, Sw xRank i j → i < j := by
  intro i j hs
  rcases hs with ⟨_, _, _, _, _, _, _, _, hi, _⟩ | ⟨hlt, hh⟩ | ⟨_, _, _, _, _, hi, _, _, _⟩ | ⟨_, _, _, hi, _⟩ |
    ⟨_, ⟨_, _, _, _, _, hj, _, _⟩ | ⟨_, _, _, _, _, _, hj⟩⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
      ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _, _⟩
  · rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases hh with ⟨_, _, _, _, hi, hj, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hj⟩ |
      ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ |
      ⟨hi, _⟩ | ⟨_, _, _, hi, hj⟩
    · rcases xRank_cases' hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;>
        rcases xRank_cases' hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;>
        cases heq <;> cases heq2 <;> omega
    · rcases xRank_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hj with hj | hj <;> (rcases xRank_cases' hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · rcases xRank_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xRank_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xRank_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hi with hi | hi <;> (rcases xRank_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · rcases xRank_cases' hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;>
        rcases xRank_cases' hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;>
        cases heq <;> cases heq2 <;> omega
  · rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xRank_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xRank_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xRank_cases _ _ hp.1 with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

theorem xRank_wf : xRank.WellFormed := ofList_wf _ _ xRank_sw

theorem xRank_hb : ∀ a b, Hb xRank a b → a < b :=
  fun a b h => hb_forward_of (ofList_po_forward _ _) xRank_sw h

theorem xRank_lockDiscipline : LockDiscipline xRank := by
  refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩
  · rcases xRank_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      refine ⟨fun ⟨s, _, hpo, hs, _, _⟩ => ?_, fun s l' r' hpo hs _ => ?_⟩
      · rcases xRank_cases s _ hs with ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩
        · cases heq2
        · exact absurd hpo.1 (by omega)
        · cases heq2
        · cases heq2
        · exact absurd hpo.1 (by omega)
      · rcases xRank_cases s _ hs with ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩
        · cases heq2
        · exact absurd hpo.1 (by omega)
        · cases heq2
        · cases heq2
        · exact absurd hpo.1 (by omega)
    · cases heq
    · cases heq
    · cases heq
      refine ⟨fun ⟨s, _, hpo, hs, _, hno⟩ => ?_, fun s l' r' hpo hs hhold => ?_⟩
      · rcases xRank_cases s _ hs with ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩
        · cases heq2
        · exact hno 2 xRank_po12 xRank_po24 rfl
        · cases heq2
        · cases heq2
        · exact absurd hpo.1 (by omega)
      · obtain ⟨s0, _, hpo0, hs0, _, hno0⟩ := hhold
        rcases xRank_cases s0 _ hs0 with ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩
        · cases heq2
        · cases heq2
          exact (hno0 2 xRank_po12 xRank_po24 rfl).elim
        · cases heq2
        · cases heq2
        · exact absurd hpo0.1 (by omega)
  · rcases xRank_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · cases heq
    · cases heq
    · cases heq
      exact ⟨1, 1, xRank_po12, rfl, xRank_noCrash 1 2,
        fun t h1 h2 ht => by
          have hlt1 : 1 < t := h1.1
          have hlt2 : t < 2 := h2.1
          omega⟩
    · cases heq
    · cases heq

theorem xRank_lockExclusive : LockExclusive xRank := by
  intro i j c c' l r r' hi hj hne
  rcases xRank_cases i _ hi with ⟨rfl, hei⟩ | ⟨rfl, hei⟩ | ⟨rfl, hei⟩ | ⟨rfl, hei⟩ | ⟨rfl, hei⟩ <;>
    rcases xRank_cases j _ hj with ⟨rfl, hej⟩ | ⟨rfl, hej⟩ | ⟨rfl, hej⟩ | ⟨rfl, hej⟩ | ⟨rfl, hej⟩ <;>
    cases hei <;> cases hej <;>
    first
      | exact (hne rfl).elim
      | exact Or.inl ⟨2, rfl, Hb.po xRank_po12, Hb.trans (Hb.po xRank_po23) (Hb.po xRank_po34)⟩
      | exact Or.inr (Or.inl ⟨2, rfl, Hb.po xRank_po12, Hb.trans (Hb.po xRank_po23) (Hb.po xRank_po34)⟩)

/-- The rank run keeps ticket order: every acquisition follows a wait of its context. -/
theorem xRank_lockFifo : LockFifo xRank := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j c c' l hi hj hij
    rcases xRank_cases i _ hi with ⟨rfl, hi2⟩ | ⟨rfl, hi2⟩ | ⟨rfl, hi2⟩ | ⟨rfl, hi2⟩ | ⟨rfl, hi2⟩ <;>
      rcases xRank_cases j _ hj with ⟨rfl, hj2⟩ | ⟨rfl, hj2⟩ | ⟨rfl, hj2⟩ | ⟨rfl, hj2⟩ | ⟨rfl, hj2⟩ <;>
      cases hi2 <;> cases hj2 <;>
      first
        | exact (hij rfl).elim
        | exact Or.inl (Hb.po xRank_po03)
        | exact Or.inr (Hb.po xRank_po03)
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ h1 h2 hc _ _ _ _
    rcases xRank_cases w₁ _ h1 with ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩
    · cases heq
      rcases xRank_cases w₂ _ h2 with ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩
      · cases heq2
        exact (hc rfl).elim
      · cases heq2
      · cases heq2
      · cases heq2
        exact (hc rfl).elim
      · cases heq2
    · cases heq
    · cases heq
    · cases heq
      rcases xRank_cases w₂ _ h2 with ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩
      · cases heq2
        exact (hc rfl).elim
      · cases heq2
      · cases heq2
      · cases heq2
        exact (hc rfl).elim
      · cases heq2
    · cases heq
  · intro a c l r ha
    rcases xRank_cases a _ ha with ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      refine ⟨0, rfl, Hb.po xRank_po01, xRank_noCrash 0 1, fun k r' hk hb => ?_⟩
      rcases xRank_cases k _ hk with ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩
      · cases heq2
      · intro hb2
        exact absurd (xRank_hb 1 1 hb2) (by omega)
      · cases heq2
      · cases heq2
      · intro hb2
        exact absurd (xRank_hb 4 1 hb2) (by omega)
    · cases heq
    · cases heq
    · cases heq
      refine ⟨3, rfl, Hb.po xRank_po34, xRank_noCrash 3 4, fun k r' hk hb => ?_⟩
      rcases xRank_cases k _ hk with ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩
      · cases heq2
      · exact absurd (xRank_hb 3 1 hb) (by omega)
      · cases heq2
      · cases heq2
      · intro hb2
        exact absurd (xRank_hb 4 4 hb2) (by omega)
  · intro w₁ w₂ c l h1 h2 hb
    rcases xRank_cases w₁ _ h1 with ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩
    · cases heq
      rcases xRank_cases w₂ _ h2 with ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩
      · cases heq2
        exact absurd (xRank_hb 0 0 hb) (by omega)
      · cases heq2
      · cases heq2
      · cases heq2
        exact Or.inr ⟨1, 1, rfl, Hb.po xRank_po01, Hb.po xRank_po13⟩
      · cases heq2
    · cases heq
    · cases heq
    · cases heq
      rcases xRank_cases w₂ _ h2 with ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩
      · cases heq2
        exact absurd (xRank_hb 3 0 hb) (by omega)
      · cases heq2
      · cases heq2
      · cases heq2
        exact absurd (xRank_hb 3 3 hb) (by omega)
      · cases heq2
    · cases heq

/-- The rank run keeps every one of the nineteen guarantees of B. -/
theorem xRank_guarantees : ∀ j, j < guaranteeCount →
    (GuaranteeList xRank (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[j]! := by
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · exact xRank_wf
  · refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
    · intro i h e a d hi
      rcases xRank_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i h e hi
      rcases xRank_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i ev c h hi hu
      rcases xRank_cases i _ hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact (hu : False).elim
    · intro i c key dest hi
      rcases xRank_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key nl v purpose algo dur nf hi
      rcases xRank_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro f g base gen hf _
      rcases hf with ⟨c, h, d, shp, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
        (rcases xRank_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
    · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca _
      rcases hca with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (rcases xRank_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
    · intro i l w h e hi _
      rcases xRank_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i l hi
      rcases xRank_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i h e v hi
      rcases xRank_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i h e v w hi _
      rcases xRank_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_⟩
    · intro a b s g o l k p ha
      rcases ha with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (rcases xRank_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha _
      rcases ha with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (rcases xRank_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi
      rcases xRank_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      rcases xRank_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      rcases xRank_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d h' e' v w _ hdrain _ _
      rcases xRank_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h' e' v w h e a d hdrain _ _ _
      rcases xRank_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i h e a d hi => ?_, fun i c m ch r a hi => ?_, fun i c d h a shp hi => ?_⟩ <;>
      (rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi _
      rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi _
      rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hs l r shp hi
      rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact xRank_lockDiscipline
  · intro i e a c m he hcite _
    rcases xRank_cases _ _ he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hcite
  · intro i c a b dur fa fb told n hi _
    rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      rcases hc with ⟨c, dur, _, _, hn⟩ | ⟨c, dur, _, _, _, hn⟩ <;>
        (rcases xRank_cases n _ hn with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · intro i c key nonce purpose algo d nf hi
      rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c a b dur fa fb told hct
      rcases xRank_cases _ _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hi => ?_,
      fun i h hi => ?_⟩
    · rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xRank_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        (rcases xRank_cases _ _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        (rcases xRank_cases _ _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · intro d b hb
    cases hb
  · exact required_ofList _ _ rfl
  · exact crash_ofList _ _ rfl
  · exact xRank_lockExclusive
  · exact readsFromReal_ofList _ _ rfl

def PRank : BParams := BParams.neutral (some 0) (fun _ => none) (fun _ => true)

theorem extraRank : ∀ j, j < 20 → j + 19 ≠ 31 → (bExtraList xRank PRank).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact xRank_lockFifo | exact preemptSilent_of_noPreempt xRank_wf rfl | exact (hne rfl).elim

theorem indepRank : (∀ j, j < bLegCount → j ≠ 31 → (bFullList xRank PRank).getD j True) ∧
    ¬ (bFullList xRank PRank).getD 31 True := by
  refine ⟨bFull_of (fun j hj _ => xRank_guarantees j hj) extraRank, fun h => ?_⟩
  have h' : LockRanked xRank := h
  have := h' 1 4 0 0 7 1 2 rfl rfl
  omega

end Gabbro.Core.Axiomatic
