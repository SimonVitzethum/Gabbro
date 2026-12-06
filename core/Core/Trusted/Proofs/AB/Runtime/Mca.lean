module

public import Core.Trusted.Proofs.AB.Runtime.Holds

/-
  The reading of a run of A is multi-copy atomic: A is sequential, so the order of the reading orders every
  write, and a read returns the last surviving write before it.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

theorem reading_mca {dom : Ctx → Domain} {run : Run} (outside : Ctx → Bool)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) i j → i < j) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).MultiCopyAtomic outside := by
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j _ _ hne => Nat.lt_or_gt_of_ne hne, fun i j _ _ hb => hfwd i j hb, ?_, ?_⟩
  rotate_left
  · intro j h e a d v hj _ hk hrf hvP hvW hvj
    obtain ⟨hjl, hrf'⟩ := access_rf (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
    rw [if_neg hk, hrf] at hrf'
    have hnone := hrf'.symm
    rw [visibleUpdate_eq] at hnone
    have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hjl)
    have hvl : v < (readRun (State.empty dom dR) [] (run.take j)).length := by rw [hlen]; exact hvj
    have hP := lastWhere_none hnone v hvl
    have hpre := prefix_get (dR := dR) (dom' := dom) hjl
    obtain ⟨h', e', a', d', hv', hw', hl'⟩ := hvW
    have hvpre : (readRun (State.empty dom dR) [] (run.take j))[v]? = some (.access h' e' a' d') := by
      rw [← hpre v hvl]
      exact hv'
    have hU : updatesIn (readRun (State.empty dom dR) [] (run.take j)) e.loc
        (readRun (State.empty dom dR) [] (run.take j))[v]? = true := by
      rw [hvpre]
      show (e'.kind.writes && decide (e'.loc = e.loc)) = true
      rw [hw', decide_eq_true hl']
      rfl
    refine Classical.byContradiction fun hnc => ?_
    have hS : survivesIn (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
      apply survivesIn_iff.mpr
      right
      intro k hk' hvk hck
      exfalso
      apply hnc
      have hkj : k < j := by rw [hlen] at hk'; exact hk'
      have hkc : (readRun (State.empty dom dR) [] run)[k]? = some .crash := by
        rw [hpre k hk']
        cases hx : (readRun (State.empty dom dR) [] (run.take j))[k]? with
        | none => rw [hx] at hck; cases hck
        | some x =>
          rw [hx] at hck
          cases x <;> first | rfl | cases hck
      have hv'' : (readRun (State.empty dom dR) [] run)[v]? = some (.access h' e' a' d') := hv'
      have hj' : (readRun (State.empty dom dR) [] run)[j]? = some (.access h e a d) := hj
      exact ⟨k, hkc, hb_to_crash hvk (by rw [hv'']; rfl) hkc, hb_from_crash hkj hkc (by rw [hj']; rfl)⟩
    have hE : effIn ((State.empty dom dR).after (run.take j)).durRegion
        (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
      unfold effIn
      rw [hU, keepsIn_none_of (by rw [hvpre]; rfl)]
      rfl
    rw [hE, hS] at hP
    cases hP
  intro j h e a d w v hj _ hk hrf hwP hv
  obtain ⟨_, hwr, hvj, hnc, hmaxv⟩ := hv
  obtain ⟨hjl, hrf'⟩ := access_rf (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  rw [if_neg hk, hrf] at hrf'
  by_cases hwv : w = v
  · exact hwv
  · exfalso
    have hvis0 := hrf'.symm
    rw [visibleUpdate_eq] at hvis0
    obtain ⟨hwlt, hwupd, _⟩ := lastWhere_some hvis0
    have hlen0 := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hjl)
    have hwj : w < j := by rw [hlen0] at hwlt; exact hwlt
    rcases Nat.lt_or_gt_of_ne hwv with hlt | hvw
    · have hvis := hrf'.symm
      rw [visibleUpdate_eq] at hvis
      obtain ⟨_, _, hmax⟩ := lastWhere_some hvis
      have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hjl)
      have hvj' : v < j := hvj
      have hvl : v < (readRun (State.empty dom dR) [] (run.take j)).length := by rw [hlen]; exact hvj'
      have hP := hmax v hlt hvl
      have hpre := prefix_get (dR := dR) (dom' := dom) hjl
      obtain ⟨h', e', a', d', hv', hw', hl'⟩ := hwr
      have hvpre : (readRun (State.empty dom dR) [] (run.take j))[v]? = some (.access h' e' a' d') := by
        rw [← hpre v hvl]
        exact hv'
      have hU : updatesIn (readRun (State.empty dom dR) [] (run.take j)) e.loc
          (readRun (State.empty dom dR) [] (run.take j))[v]? = true := by
        rw [hvpre]
        show (e'.kind.writes && decide (e'.loc = e.loc)) = true
        rw [hw', decide_eq_true hl']
        rfl
      have hS : survivesIn (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        apply survivesIn_iff.mpr
        right
        intro k hk' hvk hck
        exfalso
        apply hnc
        have hkj : k < j := by rw [hlen] at hk'; exact hk'
        have hkc : (readRun (State.empty dom dR) [] run)[k]? = some .crash := by
          rw [hpre k hk']
          cases hx : (readRun (State.empty dom dR) [] (run.take j))[k]? with
          | none => rw [hx] at hck; cases hck
          | some x =>
            rw [hx] at hck
            cases x <;> first | rfl | cases hck
        have hv'' : (readRun (State.empty dom dR) [] run)[v]? = some (.access h' e' a' d') := hv'
        have hj' : (readRun (State.empty dom dR) [] run)[j]? = some (.access h e a d) := hj
        exact ⟨k, hkc, hb_to_crash hvk (by rw [hv'']; rfl) hkc, hb_from_crash hkj hkc (by rw [hj']; rfl)⟩
      have hE : effIn ((State.empty dom dR).after (run.take j)).durRegion
          (readRun (State.empty dom dR) [] (run.take j)) e.loc v = true := by
        unfold effIn
        rw [hU, keepsIn_none_of (by rw [hvpre]; rfl)]
        rfl
      rw [hE, hS] at hP
      cases hP
    · have hwW : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).WritesAt w e.loc := by
        have hpre0 := prefix_get (dR := dR) (dom' := dom) hjl
        rcases hwP with ⟨h1, e1, a1, d1, he1, _⟩ | ⟨h1, e1, a1, d1, he1, hk1, _⟩
        · refine ⟨h1, e1, a1, d1, he1, ?_⟩
          have hw' : (readRun (State.empty dom dR) [] (run.take j))[w]? = some (.access h1 e1 a1 d1) := by
            rw [← hpre0 w hwlt]
            exact he1
          unfold effIn at hwupd
          rw [hw'] at hwupd
          simp only [updatesIn, Bool.and_eq_true, decide_eq_true_eq] at hwupd
          exact ⟨hwupd.1.1.1, hwupd.1.1.2⟩
        · refine ⟨h1, e1, a1, d1, he1, ?_⟩
          have hw' : (readRun (State.empty dom dR) [] (run.take j))[w]? = some (.access h1 e1 a1 d1) := by
            rw [← hpre0 w hwlt]
            exact he1
          unfold effIn at hwupd
          rw [hw'] at hwupd
          simp only [updatesIn, Bool.and_eq_true, decide_eq_true_eq] at hwupd
          exact ⟨hwupd.1.1.1, hwupd.1.1.2⟩
      obtain ⟨k, hkc, hwk, hkj⟩ := hmaxv w hwP hwW hvw hwj
      apply hnc
      have hvk : v < k := Nat.lt_trans hvw (hfwd w k hwk)
      have hvs : ((readRun (State.empty dom dR) [] run)[v]?).isSome = true := by
        obtain ⟨h', e', a', d', hv', _⟩ := hwr
        have hv'' : (readRun (State.empty dom dR) [] run)[v]? = some (.access h' e' a' d') := hv'
        rw [hv'']
        rfl
      exact ⟨k, hkc, hb_to_crash hvk hvs hkc, hkj⟩

end Gabbro.Core.AB
