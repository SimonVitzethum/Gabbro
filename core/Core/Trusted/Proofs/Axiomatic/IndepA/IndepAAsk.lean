module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

/-
  Answer provenance is independent: an answer nobody asked for, cited as the authority of a send, breaks
  answer provenance, while every other single-run guarantee holds. The run consists of the answer and the
  send.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
/-- The run that breaks answer provenance alone: an answer without a question, cited by a send. -/
def runAskProvenance : Execution :=
  Execution.ofList [Ev.recv 0 ⟨0, 0, 0⟩, Ev.send 0 ⟨0, 0, 0⟩ 0 true (some 0)] (fun _ => 0)

/-- Every event of the run is the answer or the send. -/
theorem runAskProvenance_event : ∀ i v, runAskProvenance.event i = some v →
    (i = 0 ∧ v = Ev.recv 0 ⟨0, 0, 0⟩) ∨ (i = 1 ∧ v = Ev.send 0 ⟨0, 0, 0⟩ 0 true (some 0)) := by
  intro i v h
  have he : (([Ev.recv 0 ⟨0, 0, 0⟩, Ev.send 0 ⟨0, 0, 0⟩ 0 true (some 0)] : List Ev)[i]? = some v) := h
  have hlen : i < 2 := (List.getElem_of_getElem? he).1
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have e0 : runAskProvenance.event 0 = some (Ev.recv 0 ⟨0, 0, 0⟩) := rfl
    rw [e0] at h
    cases h
    exact Or.inl (And.intro rfl rfl)
  · have e1 : runAskProvenance.event 1 = some (Ev.send 0 ⟨0, 0, 0⟩ 0 true (some 0)) := rfl
    rw [e1] at h
    cases h
    exact Or.inr (And.intro rfl rfl)

/-- Synchronisation of the run goes forward (there is none). -/
theorem runAskProvenance_sw : ∀ i j, Sw runAskProvenance i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    rcases runAskProvenance_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, _, hi, hj, _⟩ := h
    rcases runAskProvenance_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨c, c', _shp, hi, hj⟩ := h
    rcases runAskProvenance_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · exact h.1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, hpdr, _⟩ := h
    exact hpdr.2.2.2.1
  · obtain ⟨_, _, _, _, _, hpdr⟩ := h
    exact hpdr.2.2.2.1
  · obtain ⟨_, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
theorem runAskProvenance_wf : runAskProvenance.WellFormed := by
  have w := ofList_wf [Ev.recv 0 ⟨0, 0, 0⟩, Ev.send 0 ⟨0, 0, 0⟩ 0 true (some 0)] (fun _ => 0) runAskProvenance_sw
  exact w

theorem runAskProvenance_spatial : Spatial runAskProvenance := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hacc
  rcases runAskProvenance_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e hev
    rcases runAskProvenance_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runAskProvenance_temporal : Temporal runAskProvenance := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hev huses
    rcases runAskProvenance_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> cases huses
  · intro i c key dest hev
    rcases runAskProvenance_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases runAskProvenance_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    rcases hf with ⟨c, h, d, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩
    · rcases runAskProvenance_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · rcases runAskProvenance_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · rcases runAskProvenance_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
      rcases runAskProvenance_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i l w h e hi _
    rcases runAskProvenance_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i l hi
    rcases runAskProvenance_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases runAskProvenance_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases runAskProvenance_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runAskProvenance_disjoint : Disjoint runAskProvenance := by
  have hsize : ∀ a b s g o l k p, runAskProvenance.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
      rcases runAskProvenance_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
    rcases runAskProvenance_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runAskProvenance_racefree : RaceFree runAskProvenance := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
    rcases runAskProvenance_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j h e a d l w hh ee _ hdrain _ _ _
    rcases runAskProvenance_event j _ hdrain with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j l w hh ee h e a d hdrain _ _ _
    rcases runAskProvenance_event i _ hdrain with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j h e a d h' e' v w hi _ _ _ _
    rcases runAskProvenance_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j h' e' v w h e a d hi _ _ _ _
    rcases runAskProvenance_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runAskProvenance_current : Current runAskProvenance := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc
    rcases runAskProvenance_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c m ch r a hs
    rcases runAskProvenance_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      refine ⟨0, ⟨0, 0, 0⟩, rfl, Hb.po ⟨Nat.zero_lt_one, _, _, rfl, rfl, rfl, rfl, rfl⟩, fun ⟨k, hk, _, _⟩ => ?_,
        fun b m' hb _ hne _ => ?_⟩
      · rcases hk with hk | hk <;> rcases runAskProvenance_event k _ hk with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
      · rcases runAskProvenance_event b _ hb with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
        · exact absurd rfl hne
        · cases heq
  · intro i c d h a shp hg
    rcases runAskProvenance_event i _ hg with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runAskProvenance_noleak : NoLeak runAskProvenance := by
  refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp hev hholds
    rcases runAskProvenance_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · rcases runAskProvenance_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runAskProvenance_event a _ ha with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
    · rcases runAskProvenance_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runAskProvenance_event w _ hw with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
  · intro i c d h shp hev hholds
    rcases runAskProvenance_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c d l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · rcases runAskProvenance_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runAskProvenance_event a _ ha with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
    · rcases runAskProvenance_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runAskProvenance_event w _ hw with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
  · intro i c₀ c hsx l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · rcases runAskProvenance_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runAskProvenance_event a _ ha with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
    · rcases runAskProvenance_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runAskProvenance_event w _ hw with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2

theorem runAskProvenance_confined : Confined runAskProvenance := by
  intro i c d h a shp hgr
  rcases runAskProvenance_event i _ hgr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runAskProvenance_lockdiscipline : LockDiscipline runAskProvenance := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    rcases runAskProvenance_event i _ hacq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l hrel
    rcases runAskProvenance_event i _ hrel with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runAskProvenance_not_askprovenance : ¬ AskProvenance runAskProvenance := by
  intro h
  obtain ⟨_, _, q, hq, _⟩ := h 1 (Ev.send 0 ⟨0, 0, 0⟩ 0 true (some 0)) 0 0 ⟨0, 0, 0⟩ rfl rfl rfl
  rcases runAskProvenance_event q _ hq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runAskProvenance_consttime : ConstTime runAskProvenance (some 0) := by
  intro i c a b dur fa fb told n hct hn
  cases hn
  rcases runAskProvenance_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runAskProvenance_nodownflow : NoDownFlow runAskProvenance (fun ch => ch) := by
  intro i c m ch r a hs
  rcases runAskProvenance_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
    exact Nat.zero_and _

theorem runAskProvenance_cryptohygiene : CryptoHygiene runAskProvenance := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    rcases runAskProvenance_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nonce purpose algo d nf hcr
    rcases runAskProvenance_event i _ hcr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hwr
    rcases runAskProvenance_event i _ hwr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · rcases runAskProvenance_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · rcases runAskProvenance_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases runAskProvenance_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

  · intro i hi
    rcases runAskProvenance_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

  · intro i hi
    rcases runAskProvenance_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runAskProvenance_erasure : Erasure runAskProvenance (fun _ => false) := by
  refine ⟨fun i c d' shp hsw => ?_, fun i c d' shp hsw => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
  · rcases runAskProvenance_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runAskProvenance_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
    rcases runAskProvenance_event i _ he with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
    rcases runAskProvenance_event i _ he with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runAskProvenance_budgetsmet : BudgetsMet runAskProvenance (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Answer provenance is independent: some run breaks it and satisfies all other guarantees. -/
theorem askprovenance_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 9 → (GuaranteeList runAskProvenance (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList runAskProvenance (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[9]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 19 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runAskProvenance.WellFormed
      exact runAskProvenance_wf
    · show Spatial runAskProvenance
      exact runAskProvenance_spatial
    · show Temporal runAskProvenance
      exact runAskProvenance_temporal
    · show Disjoint runAskProvenance
      exact runAskProvenance_disjoint
    · show RaceFree runAskProvenance
      exact runAskProvenance_racefree
    · show Current runAskProvenance
      exact runAskProvenance_current
    · show NoLeak runAskProvenance
      exact runAskProvenance_noleak
    · show Confined runAskProvenance
      exact runAskProvenance_confined
    · show LockDiscipline runAskProvenance
      exact runAskProvenance_lockdiscipline
    · show ConstTime runAskProvenance (some 0)
      exact runAskProvenance_consttime
    · show NoDownFlow runAskProvenance (fun ch => ch)
      exact runAskProvenance_nodownflow
    · show CryptoHygiene runAskProvenance
      exact runAskProvenance_cryptohygiene
    · show Erasure runAskProvenance (fun _ => false)
      exact runAskProvenance_erasure
    · show BudgetsMet runAskProvenance (fun _ => none)
      exact runAskProvenance_budgetsmet
    · show Required runAskProvenance
      exact required_ofList _ _ rfl
    · show CrashConsistent runAskProvenance (fun _ => true) true
      exact crash_ofList _ _ rfl
    · show LockExclusive runAskProvenance
      exact exclusive_ofList _ _ rfl
    · show ReadsFromReal runAskProvenance; exact readsFromReal_ofList _ _ rfl
  · show ¬ AskProvenance runAskProvenance
    exact runAskProvenance_not_askprovenance

theorem askprovenance_independent :
    ∃ (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
      (outside : Gabbro.Core.Ref.Ctx → Bool),
      (∀ j, j < guaranteeCount → j ≠ 9 → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]!) ∧
      ¬ (GuaranteeList x (fun ch => ch) d budget recover outside true)[9]! :=
  ⟨runAskProvenance, some 0, fun _ => none, fun _ => true, fun _ => false, askprovenance_independent_core⟩

end Gabbro.Core.Axiomatic
