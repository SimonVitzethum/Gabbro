module

public import Core.Trusted.Proofs.K3.M1.Session.StepsExistA
public import Core.Trusted.Proofs.K3.M1.Session.Pair

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The waiting group over machine A for the session pair (assignment K3-W5, NV:171): both
  programs ask question `0`, then stand at the loop head `take` waiting on each other over
  the one link, in a system run that only waits from there (`SysStep.wait`), so no step is
  broken and both contexts of the group wait on a linked message from the other member.
-/

/-- The system state of the waiting group: both start, the caller asks, the callee asks,
    then both stand. -/
def sessWaitState (M : CodeModel) (vA vB : CSys) (t k : Nat) : CSys :=
  if t = 0 then M.init (sessPair.getD k "")
  else if k = 0 then vA
  else if k = 1 then (if t = 1 then M.init p_sessB else vB)
  else M.init (sessPair.getD k "")

/-- The system label of the waiting group: the two asks, then nothing. -/
def sessWaitLabel (dA cA wA dB cB wB : Nat) (t k : Nat) : Option CEv :=
  if t = 0 ∧ k = 0 then some (.act 0 (some (.ask 0 0)) true dA cA wA false)
  else if t = 1 ∧ k = 1 then some (.act 0 (some (.ask 0 0)) true dB cB wB false)
  else none

/-- The waiting state at time `0` is the pair of starts. -/
theorem sessWaitState_zero {M : CodeModel} {vA vB : CSys} :
    sessWaitState M vA vB 0 = fun k => M.init (sessPair.getD k "") := by
  funext k
  simp only [sessWaitState, ↓reduceIte, if_true, if_false]

/-- The waiting state at time `1` is the caller asking. -/
theorem sessWaitState_one {M : CodeModel} {vA vB : CSys} :
    sessWaitState M vA vB 1 = upd (sessWaitState M vA vB 0) 0 vA := by
  funext k
  by_cases hk0 : k = 0
  · subst hk0
    simp only [sessWaitState, upd, ↓reduceIte, if_true, if_false]
    have h10 : ¬ ((1 : Nat) = 0) := by omega
    simp only [h10, ↓reduceIte, if_true, if_false, true_and]
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [sessWaitState, upd, hk0, ↓reduceIte, if_true, if_false]
      rfl
    · simp only [sessWaitState, upd, hk0, hk1, ↓reduceIte, if_true, if_false]
      have h1 : ¬ ((1 : Nat) = 0) := by omega
      simp only [h1, ↓reduceIte, if_true, if_false, true_and]

/-- The waiting state at time `2` is both having asked. -/
theorem sessWaitState_two {M : CodeModel} {vA vB : CSys} :
    sessWaitState M vA vB 2 = upd (sessWaitState M vA vB 1) 1 vB := by
  funext k
  by_cases hk1 : k = 1
  · subst hk1
    simp only [sessWaitState, upd, ↓reduceIte, if_true, if_false]
    have h2 : ¬ ((2 : Nat) = 1) := by omega
    have h20 : ¬ ((2 : Nat) = 0) := by omega
    have h10 : ¬ ((1 : Nat) = 0) := by omega
    simp only [h2, h20, h10, ↓reduceIte, if_true, if_false, true_and]
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [sessWaitState, upd, hk1, ↓reduceIte, if_true, if_false]
      have h0 : ¬ ((0 : Nat) = 1) := by omega
      have h1 : ¬ ((1 : Nat) = 0) := by omega
      have h20 : ¬ ((2 : Nat) = 0) := by omega
      simp only [h0, h1, h20, ↓reduceIte, if_true, if_false, true_and]
    · simp only [sessWaitState, upd, hk0, hk1, ↓reduceIte, if_true, if_false]
      have h2 : ¬ ((2 : Nat) = 0) := by omega
      have h21 : ¬ ((2 : Nat) = 1) := by omega
      have h1 : ¬ ((1 : Nat) = 0) := by omega
      simp only [h2, h21, h1, ↓reduceIte, if_true, if_false, true_and]

/-- From time `2` on the waiting state stands. -/
theorem sessWaitState_succ {M : CodeModel} {vA vB : CSys} {t : Nat} (ht : 2 ≤ t) :
    sessWaitState M vA vB (t + 1) = sessWaitState M vA vB t := by
  funext k
  by_cases hk0 : k = 0
  · subst hk0
    simp only [sessWaitState, ↓reduceIte, if_true, if_false]
    have h1 : ¬ (t + 1 = 0) := by omega
    have h2 : ¬ (t = 0) := by omega
    simp only [h1, h2, ↓reduceIte, if_true, if_false, true_and]
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [sessWaitState, ↓reduceIte, if_true, if_false]
      have h1 : ¬ (t + 1 = 0) := by omega
      have h2 : ¬ (t = 0) := by omega
      have h3 : ¬ (t + 1 = 1) := by omega
      have h4 : ¬ (t = 1) := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, if_true, if_false, true_and]
    · simp only [sessWaitState, ↓reduceIte, if_true, if_false]
      have h1 : ¬ (t + 1 = 0) := by omega
      have h2 : ¬ (t = 0) := by omega
      simp only [h1, h2, hk0, hk1, ↓reduceIte, if_true, if_false, true_and]

/-- At time `0` only the caller asks. -/
theorem sessWaitLabel_zero {dA cA wA dB cB wB : Nat} :
    sessWaitLabel dA cA wA dB cB wB 0 =
      only 0 (some (.act 0 (some (.ask 0 0)) true dA cA wA false)) := by
  funext k
  by_cases hk0 : k = 0
  · subst hk0
    simp only [sessWaitLabel, only, ↓reduceIte, if_true, if_false]
    rw [if_pos ⟨True.intro, True.intro⟩]
  · have h1 : ¬ ((0 : Nat) = 0 ∧ k = 0) := by omega
    have h2 : ¬ ((0 : Nat) = 1 ∧ k = 1) := by omega
    simp only [sessWaitLabel, only, h1, h2, hk0, ↓reduceIte, if_true, if_false, true_and]

/-- At time `1` only the callee asks. -/
theorem sessWaitLabel_one {dA cA wA dB cB wB : Nat} :
    sessWaitLabel dA cA wA dB cB wB 1 =
      only 1 (some (.act 0 (some (.ask 0 0)) true dB cB wB false)) := by
  funext k
  by_cases hk1 : k = 1
  · subst hk1
    simp only [sessWaitLabel, only, ↓reduceIte, if_true, if_false]
    rw [if_neg (show ¬ ((1 : Nat) = 0 ∧ (1 : Nat) = 0) by omega),
      if_pos ⟨True.intro, True.intro⟩]
  · have h1 : ¬ ((1 : Nat) = 0 ∧ k = 0) := by omega
    have h2 : ¬ ((1 : Nat) = 1 ∧ k = 1) := by omega
    simp only [sessWaitLabel, only, h1, h2, hk1, ↓reduceIte, if_true, if_false, true_and]

/-- From time `2` on the waiting label is nothing. -/
theorem sessWaitLabel_ge {dA cA wA dB cB wB : Nat} {t : Nat} (ht : 2 ≤ t) :
    sessWaitLabel dA cA wA dB cB wB t = fun _ => none := by
  funext k
  have h1 : ¬ (t = 0 ∧ k = 0) := by omega
  have h2 : ¬ (t = 1 ∧ k = 1) := by omega
  simp only [sessWaitLabel, h1, h2, ↓reduceIte, if_true, if_false, true_and]

/-- No linked send is delivered at the ask steps of the waiting group, and no step is a
    crash: no step before time `2` is broken. -/
theorem sessWaitLabel_notBroken {dA cA wA dB cB wB : Nat} {s k : Nat}
    (hs : s < 2) (hk : k < 2) :
    sessWaitLabel dA cA wA dB cB wB s k ≠ some (.env .crash) ∧
      deliver (sessWiring.out k) (sessWaitLabel dA cA wA dB cB wB s k) = none := by
  have hne : sessWaitLabel dA cA wA dB cB wB s k ≠ some (.env .crash) := by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      simp only [sessWaitLabel, ↓reduceIte, if_true, if_false, true_and] <;>
      (intro hh; cases hh)
  have hdel : deliver (sessWiring.out k) (sessWaitLabel dA cA wA dB cB wB s k) = none := by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      simp only [sessWaitLabel, ↓reduceIte, if_true, if_false, true_and, deliver] <;> rfl
  exact ⟨hne, hdel⟩

/-- The caller after its ask waits on the callee: at `take`, nothing received, register
    `0` holding the asked question `0`, fed by the wire out of program `1`. -/
theorem sessWaitsOnA {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    {vA : CSys} (hinvA : SessInv vA) (hpcA : (vA.ctl 0).pc = 2)
    (hrecA : vA.ref.received = (M.init p_sessA).ref.received)
    (hregA : (vA.ctl 0).reg 0 = 0) :
    WaitsOn sessWiring (M.code p_sessA) 0 1 vA 0 := by
  have F := sessFacts_p_sessA hE
  refine ⟨1, 0, ?_, ?_, ?_, Or.inl ?_, ?_⟩
  · rw [hinvA.1.1 0]
    rfl
  · exact hinvA.1.2.1 0
  · rw [hpcA]
    exact F.instrTake
  · rw [hregA]
    have hrecv0 : (M.init p_sessA).ref.received = [] := rfl
    simp only [newestReceived, hrecA, hrecv0, List.filter_nil, List.getLast?_nil,
      Option.map_none]
  · rw [hregA]
    exact ⟨⟨0, 0, 0, 0⟩, by
      show (⟨0, 0, 0, 0⟩ : Wire) ∈ Wiring.out sessWiring 1
      have ho : Wiring.out sessWiring 1 = [⟨0, 0, 0, 0⟩] := rfl
      rw [ho]
      exact List.mem_singleton_self _, rfl, rfl, rfl⟩

/-- The callee after its ask waits on the caller, dually. -/
theorem sessWaitsOnB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    {vB : CSys} (hinvB : SessInv vB) (hpcB : (vB.ctl 0).pc = 2)
    (hrecB : vB.ref.received = (M.init p_sessB).ref.received)
    (hregB : (vB.ctl 0).reg 0 = 0) :
    WaitsOn sessWiring (M.code p_sessB) 1 0 vB 0 := by
  have F := sessFacts_p_sessB hE
  refine ⟨1, 0, ?_, ?_, ?_, Or.inl ?_, ?_⟩
  · rw [hinvB.1.1 0]
    rfl
  · exact hinvB.1.2.1 0
  · rw [hpcB]
    exact F.instrTake
  · rw [hregB]
    have hrecv0 : (M.init p_sessB).ref.received = [] := rfl
    simp only [newestReceived, hrecB, hrecv0, List.filter_nil, List.getLast?_nil,
      Option.map_none]
  · rw [hregB]
    exact ⟨⟨0, 1, 0, 0⟩, by
      show (⟨0, 1, 0, 0⟩ : Wire) ∈ Wiring.out sessWiring 0
      have ho : Wiring.out sessWiring 0 = [⟨0, 1, 0, 0⟩] := rfl
      rw [ho]
      exact List.mem_singleton_self _, rfl, rfl, rfl⟩

/-- Satisfiable over A (NV:171, first conjunct): a waiting group on the session pair — both
    ask, then both wait at `take` on each other, no step broken. -/
theorem sessWaitsGroupWitnessA {M : CodeModel} (hE : M.elaborate = elaborateText)
    (ha : M.accepts p_sessA = true) (hb : M.accepts p_sessB = true) :
    M.WaitsGroupWitnessA := by
  obtain ⟨h, hrA, hrB, -, -, -, -, -, -, -, -, -, -, -⟩ := sess_rowsHold_exists hE
  have FA := sessFacts_p_sessA hE
  have FB := sessFacts_p_sessB hE
  obtain ⟨dA, hdA⟩ := ask_step_pSessA hE (sessInv_init FA) (FA.entryEq 0)
  obtain ⟨cA, hcA⟩ := hdA
  obtain ⟨wA, hwA⟩ := hcA
  obtain ⟨vA, hvA⟩ := hwA
  have hstepA := hvA.1
  have hrestA1 : SessInv vA ∧ (vA.ctl 0).pc = 2 ∧
      vA.ref.received = (M.init p_sessA).ref.received ∧ (vA.ctl 0).reg 0 = 0 ∧
      (vA.ctl 0).msg 1 = ((M.init p_sessA).ctl 0).msg 1 := And.right hvA
  have hinvA : SessInv vA := And.left hrestA1
  have hrestA2 : (vA.ctl 0).pc = 2 ∧
      vA.ref.received = (M.init p_sessA).ref.received ∧ (vA.ctl 0).reg 0 = 0 ∧
      (vA.ctl 0).msg 1 = ((M.init p_sessA).ctl 0).msg 1 := And.right hrestA1
  have hpcA : (vA.ctl 0).pc = 2 := And.left hrestA2
  have hrestA3 : vA.ref.received = (M.init p_sessA).ref.received ∧
      (vA.ctl 0).reg 0 = 0 ∧ (vA.ctl 0).msg 1 = ((M.init p_sessA).ctl 0).msg 1 :=
    And.right hrestA2
  have hrecA : vA.ref.received = (M.init p_sessA).ref.received := And.left hrestA3
  have hregA : (vA.ctl 0).reg 0 = 0 := And.left (And.right hrestA3)
  obtain ⟨dB, hdB⟩ := ask_step_pSessB hE (sessInv_init FB) (FB.entryEq 0)
  obtain ⟨cB, hcB⟩ := hdB
  obtain ⟨wB, hwB⟩ := hcB
  obtain ⟨vB, hvB⟩ := hwB
  have hstepB := hvB.1
  have hrestB1 : SessInv vB ∧ (vB.ctl 0).pc = 2 ∧
      vB.ref.received = (M.init p_sessB).ref.received ∧ (vB.ctl 0).reg 0 = 0 ∧
      (vB.ctl 0).msg 1 = ((M.init p_sessB).ctl 0).msg 1 := And.right hvB
  have hinvB : SessInv vB := And.left hrestB1
  have hrestB2 : (vB.ctl 0).pc = 2 ∧
      vB.ref.received = (M.init p_sessB).ref.received ∧ (vB.ctl 0).reg 0 = 0 ∧
      (vB.ctl 0).msg 1 = ((M.init p_sessB).ctl 0).msg 1 := And.right hrestB1
  have hpcB : (vB.ctl 0).pc = 2 := And.left hrestB2
  have hrestB3 : vB.ref.received = (M.init p_sessB).ref.received ∧
      (vB.ctl 0).reg 0 = 0 ∧ (vB.ctl 0).msg 1 = ((M.init p_sessB).ctl 0).msg 1 :=
    And.right hrestB2
  have hrecB : vB.ref.received = (M.init p_sessB).ref.received := And.left hrestB3
  have hregB : (vB.ctl 0).reg 0 = 0 := And.left (And.right hrestB3)
  have hrecA' : vA.ref.received = (M.init p_sessA).ref.received := hrecA
  have hrecB' : vB.ref.received = (M.init p_sessB).ref.received := hrecB
  have hnotBroken : ∀ s, s < 2 → ∀ k, k < 2 →
      (sessWaitLabel dA cA wA dB cB wB s k) ≠ some (.env .crash) ∧
        deliver (sessWiring.out k) (sessWaitLabel dA cA wA dB cB wB s k) = none :=
    fun s hs k hk => sessWaitLabel_notBroken hs hk
  refine ⟨sessPair, fun _ => h, sessWiring, sessWaitState M vA vB,
    sessWaitLabel dA cA wA dB cB wB, 2, 0, [(0, 0), (1, 0)], sessWiring_ne,
    sessWiring_ranked, ?_, ?_, sessPair_dual, sessWaitState_zero, ?_, ?_, ?_, Or.inl rfl,
    ?_, ?_⟩
  · intro p hp
    simp only [sessPair, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact hb
  · intro k hk
    have hk2 : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact hrA
    · exact hrB
  · intro t
    by_cases ht0 : t = 0
    · subst ht0
      rw [sessWaitState_one, sessWaitLabel_zero]
      refine SysStep.solo (show (0 : Nat) < 2 by omega) hstepA ?_ ?_
      · intro c m heq _ _ _ _
        cases heq
      · rfl
    · by_cases ht1 : t = 1
      · subst ht1
        rw [sessWaitState_two, sessWaitLabel_one]
        refine SysStep.solo (show (1 : Nat) < 2 by omega) hstepB ?_ ?_
        · intro c m heq _ _ _ _
          cases heq
        · rfl
      · have ht2 : 2 ≤ t := by omega
        rw [sessWaitState_succ ht2, sessWaitLabel_ge ht2]
        exact SysStep.wait
  · intro s _ hs hb
    obtain ⟨k, hk, hor⟩ := hb
    rcases hor with hcrash | ⟨j, c, m, hdel, -⟩
    · exact absurd hcrash (hnotBroken s hs k hk).1
    · rw [(hnotBroken s hs k hk).2] at hdel
      cases hdel
  · intro s hs hb
    obtain ⟨k, hk, hor⟩ := hb
    have hk2 : k < 2 := hk
    rcases hor with hcrash | ⟨j, c, m, hdel, -⟩
    · exact absurd hcrash (hnotBroken s hs k hk2).1
    · rw [(hnotBroken s hs k hk2).2] at hdel
      cases hdel
  · intro hh
    cases hh
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨show (0 : Nat) < 2 by omega, (1, 0),
        List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      show WaitsOn sessWiring ((fun k => M.code (sessPair.getD k "")) 0) 0 1
        (sessWaitState M vA vB 2 0) 0
      have hw : sessWaitState M vA vB 2 0 = vA := by
        simp only [sessWaitState, ↓reduceIte, if_true, if_false]
        have h1 : ¬ ((2 : Nat) = 0) := by omega
        simp only [h1, ↓reduceIte, if_true, if_false, true_and]
      rw [hw]
      exact sessWaitsOnA hE hinvA hpcA hrecA' hregA
    · refine ⟨show (1 : Nat) < 2 by omega, (0, 0), List.mem_cons_self, ?_⟩
      show WaitsOn sessWiring ((fun k => M.code (sessPair.getD k "")) 1) 1 0
        (sessWaitState M vA vB 2 1) 0
      have hw : sessWaitState M vA vB 2 1 = vB := by
        simp only [sessWaitState, ↓reduceIte, if_true, if_false]
        have h1 : ¬ ((2 : Nat) = 0) := by omega
        have h2 : ¬ ((2 : Nat) = 1) := by omega
        have h10 : ¬ ((1 : Nat) = 0) := by omega
        simp only [h1, h2, h10, ↓reduceIte, if_true, if_false, true_and]
      rw [hw]
      exact sessWaitsOnB hE hinvB hpcB hrecB' hregB

end Gabbro.Core.Goal.M1.Session
