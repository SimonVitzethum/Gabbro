module

public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Advance
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.CondAll
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.ReachShift

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Reachability at `p_big` over the whole text (assignment K3-NV): from the start
  state, iterated acting steps along the success path reach an invariant state
  at every body offset except the failure blocks and the instructions the
  checked-allocation branches skip. At the branch addresses the status register
  holds `1` (every allocation on the path succeeds), at the lock address the
  ticket is drawn but not yet served, and at the stop address the context is
  not ended. All addresses are relative to `pBigBase`.
-/

/-- Runs of a transition system compose: append one run to another. -/
theorem pBig_reaches_trans {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {a b c : Sys} (h1 : Reaches step a b) (h2 : Reaches step b c) :
    Reaches step a c := by
  induction h1 generalizing c with
  | refl s => exact h2
  | cons e hstep _ ih => exact Reaches.cons e hstep (ih h2)

/-- The start state of `p_big` stands at the base address. -/
theorem pBig_init_pc {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ((M.init p_big).ctl 0).pc = pBigBase := by
  simp only [CodeModel.init, CodeModel.initDom, codeInit, Ctl.init, pBig_entry hM]

/-- One acting step at `p_big` from an invariant state away from the lock
    address, with the instruction classification at its counter: the step
    exists with its execution, one run step is taken, the invariant is kept,
    the counter lands where the instruction sends it, a successful checked
    allocation sets its status register to `1`, and the reference state is
    the step's application followed by its tick. -/
theorem pBig_step_from {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PBigInv u) (hpc146 : (u.ctl 0).pc ≤ pBigBase + 146)
    (hpc135 : (u.ctl 0).pc ≠ pBigBase + 135) :
    ∃ i t r d l', (M.code p_big).instr (u.ctl 0).pc = some i ∧
      (∀ r tg, i = .branch r tg →
        (((u.ctl 0).pc = pBigBase + 1 ∧ r = 5 ∧ tg = (u.ctl 0).pc + 2) ∨
        (((u.ctl 0).pc = pBigBase + 6 ∨ (u.ctl 0).pc = pBigBase + 9 ∨
          (u.ctl 0).pc = pBigBase + 12 ∨ (u.ctl 0).pc = pBigBase + 24 ∨
          (u.ctl 0).pc = pBigBase + 31 ∨ (u.ctl 0).pc = pBigBase + 40 ∨
          (u.ctl 0).pc = pBigBase + 49 ∨ (u.ctl 0).pc = pBigBase + 54 ∨
          (u.ctl 0).pc = pBigBase + 62 ∨ (u.ctl 0).pc = pBigBase + 71 ∨
          (u.ctl 0).pc = pBigBase + 80 ∨ (u.ctl 0).pc = pBigBase + 88 ∨
          (u.ctl 0).pc = pBigBase + 109 ∨ (u.ctl 0).pc = pBigBase + 112 ∨
          (u.ctl 0).pc = pBigBase + 129) ∧ r = 8 ∧ tg = (u.ctl 0).pc + 2) ∨
        (((u.ctl 0).pc = pBigBase + 96 ∨ (u.ctl 0).pc = pBigBase + 102) ∧
          r = 9 ∧ tg = (u.ctl 0).pc + 2))) ∧
      (∀ tg, i = .jump tg →
        (((u.ctl 0).pc = pBigBase + 19 ∧ tg = pBigBase + 22) ∨
        ((u.ctl 0).pc = pBigBase + 121 ∧ tg = pBigBase + 123) ∨
        ((u.ctl 0).pc = pBigBase + 7 ∨ (u.ctl 0).pc = pBigBase + 10 ∨
          (u.ctl 0).pc = pBigBase + 13 ∨ (u.ctl 0).pc = pBigBase + 25 ∨
          (u.ctl 0).pc = pBigBase + 32 ∨ (u.ctl 0).pc = pBigBase + 41 ∨
          (u.ctl 0).pc = pBigBase + 50 ∨ (u.ctl 0).pc = pBigBase + 55 ∨
          (u.ctl 0).pc = pBigBase + 63 ∨ (u.ctl 0).pc = pBigBase + 72 ∨
          (u.ctl 0).pc = pBigBase + 81 ∨ (u.ctl 0).pc = pBigBase + 89 ∨
          (u.ctl 0).pc = pBigBase + 97 ∨ (u.ctl 0).pc = pBigBase + 103 ∨
          (u.ctl 0).pc = pBigBase + 110 ∨ (u.ctl 0).pc = pBigBase + 113 ∨
          (u.ctl 0).pc = pBigBase + 130))) ∧
      (((u.ctl 0).pc = pBigBase + 5 ∨ (u.ctl 0).pc = pBigBase + 8 ∨
        (u.ctl 0).pc = pBigBase + 11 ∨ (u.ctl 0).pc = pBigBase + 23 ∨
        (u.ctl 0).pc = pBigBase + 28 ∨ (u.ctl 0).pc = pBigBase + 30 ∨
        (u.ctl 0).pc = pBigBase + 39 ∨ (u.ctl 0).pc = pBigBase + 48 ∨
        (u.ctl 0).pc = pBigBase + 53 ∨ (u.ctl 0).pc = pBigBase + 61 ∨
        (u.ctl 0).pc = pBigBase + 70 ∨ (u.ctl 0).pc = pBigBase + 79 ∨
        (u.ctl 0).pc = pBigBase + 87 ∨ (u.ctl 0).pc = pBigBase + 108 ∨
        (u.ctl 0).pc = pBigBase + 111 ∨ (u.ctl 0).pc = pBigBase + 128) →
        ∃ k st sz lb kd pu ly ex, i = .allocS k st sz lb kd pu ly ex ∧
          st = 8 ∧ sz = 0) ∧
      (((u.ctl 0).pc = pBigBase + 95 ∨ (u.ctl 0).pc = pBigBase + 101) →
        ∃ k st pg lb pu, i = .allocP k st pg lb pu ∧ st = 9 ∧ pg = 3) ∧
      (((u.ctl 0).pc = pBigBase + 1 ∨ (u.ctl 0).pc = pBigBase + 6 ∨
        (u.ctl 0).pc = pBigBase + 9 ∨ (u.ctl 0).pc = pBigBase + 12 ∨
        (u.ctl 0).pc = pBigBase + 24 ∨ (u.ctl 0).pc = pBigBase + 31 ∨
        (u.ctl 0).pc = pBigBase + 40 ∨ (u.ctl 0).pc = pBigBase + 49 ∨
        (u.ctl 0).pc = pBigBase + 54 ∨ (u.ctl 0).pc = pBigBase + 62 ∨
        (u.ctl 0).pc = pBigBase + 71 ∨ (u.ctl 0).pc = pBigBase + 80 ∨
        (u.ctl 0).pc = pBigBase + 88 ∨ (u.ctl 0).pc = pBigBase + 96 ∨
        (u.ctl 0).pc = pBigBase + 102 ∨ (u.ctl 0).pc = pBigBase + 109 ∨
        (u.ctl 0).pc = pBigBase + 112 ∨ (u.ctl 0).pc = pBigBase + 129) →
        ∃ r tg, i = .branch r tg ∧ tg = (u.ctl 0).pc + 2 ∧
          (r = 5 ∨ r = 8 ∨ r = 9)) ∧
      Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) d u.wallTimeline i r l' ∧
      Reaches (M.step p_big h) u t ∧ PBigInv t ∧
      ((∀ r tg, i = .branch r tg →
        (((u.ctl 0).atJoin (M.code p_big)).reg r ≠ 0 → (t.ctl 0).pc = tg) ∧
        (((u.ctl 0).atJoin (M.code p_big)).reg r = 0 →
          (t.ctl 0).pc = (u.ctl 0).pc + 1)) ∧
      (∀ tg, i = .jump tg → (t.ctl 0).pc = tg) ∧
      ((∀ r tg, i ≠ .branch r tg) → (∀ tg, i ≠ .jump tg) →
        (t.ctl 0).pc = (u.ctl 0).pc + 1) ∧
      (∀ k st sz lb kd pu ly ex, i = .allocS k st sz lb kd pu ly ex →
        ((u.ctl 0).atJoin (M.code p_big)).reg sz ≠ 0 → (t.ctl 0).reg st = 1) ∧
      (∀ k st pg lb pu, i = .allocP k st pg lb pu →
        ((u.ctl 0).atJoin (M.code p_big)).reg pg ≠ 0 → (t.ctl 0).reg st = 1)) ∧
      t.ref = Step.apply (applyOpt u.ref r) (.tick 0 d i.readsArrival) := by
  obtain ⟨i, hi⟩ := pBig_instr_some hM hu (by omega)
  have hclass := pBig_instr_class hM hi ⟨hu.pcRange.1, by omega⟩
  obtain ⟨-, -, -, -, -, -, -, hc8, hc9, hc10, hc11, hc12⟩ := hclass
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := pBig_cond_all hM hu hpc146 hpc135 hi
  obtain ⟨t, r, l', d, cell, w, hstep, hinv, hpcv, hexec, hb, hj, hp, hs8, hs9, href⟩ :=
    pBig_act_next hM hpw hf hc hu hpc146 hi c1 c2 c3 c4 c5 c6 c7
  have hstepM : M.step p_big h u _ t := hstep
  exact ⟨i, t, r, d, l', hi, hc8, hc9, hc10, hc11, hc12, hexec,
    Reaches.cons _ hstepM (Reaches.refl _), hinv, ⟨hb, hj, hp, hs8, hs9⟩, href⟩

/-- One successor step in the reachability induction at an offset reached
    by a plain successor step (not a branch or jump landing): the step from
    `n - 1`. Separate lemma so this case has its own heartbeat budget. -/
theorem pBig_reaches_pc_step {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hpw : h.pageWords = 512) (hf : h.faults = false)
    (hc : h.cpuFaults = false) {n : Nat} (hn147 : n ≤ 147)
    (hnE :
      n ≠ 2 ∧ n ≠ 7 ∧ n ≠ 10 ∧ n ≠ 13 ∧ n ≠ 20 ∧ n ≠ 21 ∧ n ≠ 25 ∧ n ≠ 32 ∧
      n ≠ 41 ∧ n ≠ 50 ∧ n ≠ 55 ∧ n ≠ 63 ∧ n ≠ 72 ∧ n ≠ 81 ∧ n ≠ 89 ∧ n ≠ 97 ∧
      n ≠ 103 ∧ n ≠ 110 ∧ n ≠ 113 ∧ n ≠ 122 ∧ n ≠ 130)
    (hn0 : n ≠ 0) (hn136 : n ≠ 136) (hn135 : n ≠ 135)
    (hnT : ¬(n = 3 ∨ n = 8 ∨ n = 11 ∨ n = 14 ∨ n = 22 ∨ n = 26 ∨ n = 33 ∨
      n = 42 ∨ n = 51 ∨ n = 56 ∨ n = 64 ∨ n = 73 ∨ n = 82 ∨ n = 90 ∨ n = 98 ∨
      n = 104 ∨ n = 111 ∨ n = 114 ∨ n = 123 ∨ n = 131))
    (ih : ∀ m, m < n → m ≤ 147 →
      (m ≠ 2 ∧ m ≠ 7 ∧ m ≠ 10 ∧ m ≠ 13 ∧ m ≠ 20 ∧ m ≠ 21 ∧ m ≠ 25 ∧ m ≠ 32 ∧
      m ≠ 41 ∧ m ≠ 50 ∧ m ≠ 55 ∧ m ≠ 63 ∧ m ≠ 72 ∧ m ≠ 81 ∧ m ≠ 89 ∧ m ≠ 97 ∧
      m ≠ 103 ∧ m ≠ 110 ∧ m ≠ 113 ∧ m ≠ 122 ∧ m ≠ 130) →
      ∃ u, PBigInv u ∧ Reaches (M.step p_big h) (M.init p_big) u ∧
        (u.ctl 0).pc = pBigBase + m ∧
        ((m = 6 ∨ m = 9 ∨ m = 12 ∨ m = 24 ∨ m = 31 ∨ m = 40 ∨ m = 49 ∨
          m = 54 ∨ m = 62 ∨ m = 71 ∨ m = 80 ∨ m = 88 ∨ m = 109 ∨ m = 112 ∨
          m = 129) → (u.ctl 0).reg 8 = 1) ∧
        ((m = 96 ∨ m = 102) → (u.ctl 0).reg 9 = 1) ∧
        (m = 135 → u.ref.ticket 0 0 = none ∧ u.ref.locks 0 = none ∧
          u.ref.nextTicket 0 = u.ref.serving 0) ∧
        (m = 147 → u.ref.ended 0 = false)) :
    ∃ u, PBigInv u ∧ Reaches (M.step p_big h) (M.init p_big) u ∧
        (u.ctl 0).pc = pBigBase + n ∧
        ((n = 6 ∨ n = 9 ∨ n = 12 ∨ n = 24 ∨ n = 31 ∨ n = 40 ∨ n = 49 ∨
          n = 54 ∨ n = 62 ∨ n = 71 ∨ n = 80 ∨ n = 88 ∨ n = 109 ∨ n = 112 ∨
          n = 129) → (u.ctl 0).reg 8 = 1) ∧
        ((n = 96 ∨ n = 102) → (u.ctl 0).reg 9 = 1) ∧
        (n = 135 → u.ref.ticket 0 0 = none ∧ u.ref.locks 0 = none ∧
          u.ref.nextTicket 0 = u.ref.serving 0) ∧
        (n = 147 → u.ref.ended 0 = false) := by
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    ih (n - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)
      ((Nat.sub_le n 1).trans hn147) (pBig_ne_and_sub_one hn0 hnE hnT)
  have hpcle : (u.ctl 0).pc ≤ pBigBase + 146 := by
    clear hu hreach ih hnT hnE hn136 hn135 hn0 hpw hf hc hM
    omega
  have hpcne135 : (u.ctl 0).pc ≠ pBigBase + 135 := by
    clear hu hreach ih hnT hnE hn135 hn147 hpw hf hc hM
    omega
  obtain ⟨i, t, r, d, l', hi, hc8, hc9, hc10, hc11, -, hexec, hreach1, hinv,
    ⟨-, -, hp, hs8, hs9⟩, href⟩ :=
    pBig_step_from hM hpw hf hc hu hpcle hpcne135
  have hpc' : (t.ctl 0).pc = pBigBase + n := by
    obtain ⟨e2, e7, e10, e13, e20, e21, e25, e32, e41, e50, e55, e63, e72, e81,
      e89, e97, e103, e110, e113, e122, e130⟩ := hnE
    have h1le : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel h1le).symm
    have key : ∀ k : Nat, (u.ctl 0).pc = pBigBase + k → n - 1 = k :=
      fun k hk => Nat.add_left_cancel (hpcu.symm.trans hk)
    have hne1 : ∀ r tg, i ≠ .branch r tg := by
      intro r tg he
      have hdis := hc8 r tg he
      rcases hdis with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
      · exact e2 (hn_eq.trans (congrArg (· + 1) (key _ h1)))
      · rcases h1 with h | h | h | h | h | h | h | h | h | h | h | h | h | h |
          h <;> first
        | exact e7 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e10 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e13 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e25 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e32 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e41 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e50 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e55 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e63 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e72 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e81 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e89 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e110 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e113 (hn_eq.trans (congrArg (· + 1) (key _ h)))
        | exact e130 (hn_eq.trans (congrArg (· + 1) (key _ h)))
      · rcases h1 with h | h <;> first
          | exact e97 (hn_eq.trans (congrArg (· + 1) (key _ h)))
          | exact e103 (hn_eq.trans (congrArg (· + 1) (key _ h)))
    have hne2 : ∀ tg, i ≠ .jump tg := by
      intro tg he
      have hdis := hc9 tg he
      rcases hdis with ⟨h1, -⟩ | ⟨h1, -⟩ | h1
      · exact e20 (hn_eq.trans (congrArg (· + 1) (key _ h1)))
      · exact e122 (hn_eq.trans (congrArg (· + 1) (key _ h1)))
      · rcases h1 with h | h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h <;> apply hnT <;>
          repeat (first | exact Or.inl (hn_eq.trans (congrArg (· + 1) (key _ h))) |
            exact (hn_eq.trans (congrArg (· + 1) (key _ h))) | apply Or.inr)
    have hpp := hp hne1 hne2
    rw [hpp, hpcu]
    exact (Nat.add_assoc pBigBase (n - 1) 1).trans
      (congrArg (pBigBase + ·) (Nat.sub_add_cancel h1le))
  refine ⟨t, hinv, pBig_reaches_trans hreach hreach1, hpc', ?_, ?_, ?_, ?_⟩
  · intro hB8
    have h10disj : (u.ctl 0).pc = pBigBase + 5 ∨ (u.ctl 0).pc = pBigBase + 8 ∨
        (u.ctl 0).pc = pBigBase + 11 ∨ (u.ctl 0).pc = pBigBase + 23 ∨
        (u.ctl 0).pc = pBigBase + 28 ∨ (u.ctl 0).pc = pBigBase + 30 ∨
        (u.ctl 0).pc = pBigBase + 39 ∨ (u.ctl 0).pc = pBigBase + 48 ∨
        (u.ctl 0).pc = pBigBase + 53 ∨ (u.ctl 0).pc = pBigBase + 61 ∨
        (u.ctl 0).pc = pBigBase + 70 ∨ (u.ctl 0).pc = pBigBase + 79 ∨
        (u.ctl 0).pc = pBigBase + 87 ∨ (u.ctl 0).pc = pBigBase + 108 ∨
        (u.ctl 0).pc = pBigBase + 111 ∨ (u.ctl 0).pc = pBigBase + 128 := by
      clear hpc' href hs8 hs9 hp hinv hreach1 hexec hc11 hc10 hc9 hc8 hi hreach
      clear hu ih hn135 hn136 hn147 hnT hnE hn0 hpw hf hc hM d l' i r t
      rcases hB8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hpcu] <;>
        repeat (first | exact Or.inl rfl | exact rfl | apply Or.inr)
    obtain ⟨k, st, sz, lb, kd, pu, ly, ex, hi_eq, rfl, rfl⟩ := hc10 h10disj
    have h0prem : (pBigBase + 5 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 27) ∨
        (pBigBase + 30 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 141) := by
      clear k lb kd pu ly ex hi_eq hpc' h10disj href hs8 hs9 hp hinv hreach1
      clear hexec hc11 hc10 hc9 hc8 hi hreach hu ih hn135 hn136 hn147 hnT hnE
      clear hn0 hpw hf hc hM d l' i r t
      rcases hB8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hpcu] <;>
        first
          | exact Or.inl ⟨by omega, by omega⟩
          | exact Or.inr ⟨by omega, by omega⟩
    have h0 := hu.reg0.2.1 h0prem
    exact hs8 k 8 0 lb kd pu ly ex hi_eq (by
      show (u.ctl 0).reg 0 ≠ 0
      rw [h0]
      exact Nat.succ_ne_zero 511)
  · intro hB9
    have h11disj : (u.ctl 0).pc = pBigBase + 95 ∨ (u.ctl 0).pc = pBigBase + 101 := by
      clear hpc' href hs8 hs9 hp hinv hreach1 hexec hc11 hc10 hc9 hc8 hi hreach
      clear hu ih hn135 hn136 hn147 hnT hnE hn0 hpw hf hc hM d l' i r t
      rcases hB9 with rfl | rfl <;> rw [hpcu] <;>
        repeat (first | exact Or.inl rfl | exact rfl | apply Or.inr)
    obtain ⟨k, st, pg, lb, pu, hi_eq, rfl, rfl⟩ := hc11 h11disj
    have h3prem : (u.ctl 0).pc = pBigBase + 95 ∨ (u.ctl 0).pc = pBigBase + 96 ∨
        (u.ctl 0).pc = pBigBase + 97 ∨ (u.ctl 0).pc = pBigBase + 98 ∨
        (u.ctl 0).pc = pBigBase + 99 ∨ (u.ctl 0).pc = pBigBase + 101 ∨
        (u.ctl 0).pc = pBigBase + 102 ∨ (u.ctl 0).pc = pBigBase + 103 ∨
        (u.ctl 0).pc = pBigBase + 104 ∨ (u.ctl 0).pc = pBigBase + 105 := by
      clear k lb pu hi_eq hpc' h11disj href hs8 hs9 hp hinv hreach1 hexec
      clear hc11 hc10 hc9 hc8 hi hreach hu ih hn135 hn136 hn147 hnT hnE hn0
      clear hpw hf hc hM d l' i r t
      rcases hB9 with rfl | rfl <;> rw [hpcu] <;>
        repeat (first | exact Or.inl rfl | exact rfl | apply Or.inr)
    have h3 := hu.regVals.2.2.1 h3prem
    exact hs9 k 9 3 lb pu hi_eq (by
      show (u.ctl 0).reg 3 ≠ 0
      rw [h3]
      exact Nat.succ_ne_zero 0)
  · intro hbad
    exact (hn135 hbad).elim
  · intro hn147
    subst hn147
    have hs146 : pBigS[146]? = some (.send (.num 0) (.num 2) 0 0 false none) := by
      rw [pBigS_auth (show (3 : Nat) < 4 by omega)]
      simp only [pBigAuthSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi146 : (M.code p_big).instr (pBigBase + 146) =
        some (.send 0 2 0 0 false none) := by
      have hh := pBig_instr_at hM hs146
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    have hi_eq : i = .send 0 2 0 0 false none := by
      rw [hpcu, hi146] at hi
      simp only [Option.some.injEq] at hi
      exact hi.symm
    rw [hi_eq] at hexec
    cases hexec
    rw [href]
    have hne147 : (u.ctl 0).pc ≠ pBigBase + 147 := by
      rw [hpcu]
      intro h
      exact (by decide : (146 : Nat) ≠ 147) (Nat.add_left_cancel h)
    exact hu.ended.2.1 hne147


/-- Along the success path, every body offset but the failure blocks and the
    skipped jump instructions is reached by an invariant state; at the
    checked-allocation branch addresses the status register holds `1`, at the
    page-allocation branches register `9` holds `1`, at the lock address the
    ticket is drawn but unserved, and at the stop address the context is not
    ended. -/
theorem pBig_reaches_pc {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ n, n ≤ 147 →
      (n ≠ 2 ∧ n ≠ 7 ∧ n ≠ 10 ∧ n ≠ 13 ∧ n ≠ 20 ∧ n ≠ 21 ∧ n ≠ 25 ∧ n ≠ 32 ∧
        n ≠ 41 ∧ n ≠ 50 ∧ n ≠ 55 ∧ n ≠ 63 ∧ n ≠ 72 ∧ n ≠ 81 ∧ n ≠ 89 ∧ n ≠ 97 ∧
        n ≠ 103 ∧ n ≠ 110 ∧ n ≠ 113 ∧ n ≠ 122 ∧ n ≠ 130) →
      ∃ u, PBigInv u ∧ Reaches (M.step p_big h) (M.init p_big) u ∧
        (u.ctl 0).pc = pBigBase + n ∧
        ((n = 6 ∨ n = 9 ∨ n = 12 ∨ n = 24 ∨ n = 31 ∨ n = 40 ∨ n = 49 ∨
          n = 54 ∨ n = 62 ∨ n = 71 ∨ n = 80 ∨ n = 88 ∨ n = 109 ∨ n = 112 ∨
          n = 129) → (u.ctl 0).reg 8 = 1) ∧
        ((n = 96 ∨ n = 102) → (u.ctl 0).reg 9 = 1) ∧
        (n = 135 → u.ref.ticket 0 0 = none ∧ u.ref.locks 0 = none ∧
          u.ref.nextTicket 0 = u.ref.serving 0) ∧
        (n = 147 → u.ref.ended 0 = false) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn147 hnE
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨M.init p_big, pBigInv_init hM, Reaches.refl _, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [pBig_init_pc hM, Nat.add_zero]
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
    by_cases hn136 : n = 136
    · subst hn136
      obtain ⟨u, hu, hreach, hpcu, -, -, ht135, -⟩ := ih 135 (by omega) (by omega) (by decide)
      obtain ⟨hticket, hlocks, hnext⟩ := ht135 rfl
      have hs : pBigS[135]? = some (.lock 0 0) := by
        rw [pBigS_lock (show (0 : Nat) < 2 by omega)]
        simp only [pBigLockSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi135 : (M.code p_big).instr (pBigBase + 135) = some (.lock 0 0) := by
        have hh := pBig_instr_at hM hs
        simp only [elaborateStmt, elaborateOperand] at hh
        exact hh
      have hexecW := @Exec.lockWait h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
        (h.dur (.lock 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.lock 0 0))) u.wallTimeline 0 0 hticket
      obtain ⟨v1, hstep1, hinv1, hpcv1, hctlv1, hrefv1⟩ :=
        pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega))
          (by rw [hpcu]; exact hi135) hexecW
      have hpcv1' : (v1.ctl 0).pc = pBigBase + 135 := hpcv1.trans hpcu
      have ht1 : v1.ref.ticket 0 0 = some (v1.ref.serving 0) ∧
          v1.ref.locks 0 = none := by
        rw [hrefv1]
        exact ⟨congrArg some hnext, hlocks⟩
      have hexecL := @Exec.lock h v1.ref 0 ((v1.ctl 0).atJoin (M.code p_big))
        (h.dur (.lock 0 0) (v1.uarch (h.timingCell (v1.ref.dom 0)))
          (ctlView (v1.ctl 0) (.lock 0 0))) v1.wallTimeline 0 0 ht1.2 ht1.1
      obtain ⟨v2, hstep2, hinv2, hpcv2, hctlv2, hrefv2⟩ :=
        pBig_act_of_exec hM hpw hf hc hinv1 (hinv1.ended.2.1 (by omega))
          (by rw [hpcv1']; exact hi135) hexecL
      have hs1 : M.step p_big h u _ v1 := hstep1
      have hs2 : M.step p_big h v1 _ v2 := hstep2
      refine ⟨v2, hinv2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact pBig_reaches_trans hreach
          (Reaches.cons _ hs1 (Reaches.cons _ hs2 (Reaches.refl _)))
      · have hpc2 : (v2.ctl 0).pc = (v1.ctl 0).pc + 1 := hpcv2
        omega
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
    by_cases hn135 : n = 135
    · subst hn135
      obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ := ih 134 (by omega) (by omega) (by decide)
      obtain ⟨i, t, r, d, l', hi, hc8, hc9, -, -, -, hexec, hreach1, hinv,
        ⟨hb, hj, hp, -, -⟩, href⟩ :=
        pBig_step_from hM hpw hf hc hu (by omega) (by omega)
      have hpc' : (t.ctl 0).pc = pBigBase + 135 := by
        have hne1 : ∀ r tg, i ≠ .branch r tg := by
          intro r tg he
          have hdis := hc8 r tg he
          rcases hdis with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;> omega
        have hne2 : ∀ tg, i ≠ .jump tg := by
          intro tg he
          have hdis := hc9 tg he
          rcases hdis with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 <;> omega
        have hpp := hp hne1 hne2
        omega
      have hs134 : pBigS[134]? = some (.fence .sc) := by
        rw [pBigS_fence (show (0 : Nat) < 1 by omega)]
        simp only [pBigFenceSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi134 : (M.code p_big).instr (pBigBase + 134) = some (.fence .sc) := by
        have hh := pBig_instr_at hM hs134
        simp only [elaborateStmt, elaborateOperand] at hh
        exact hh
      have hi_eq : i = .fence .sc := by
        rw [hpcu, hi134] at hi
        simp only [Option.some.injEq] at hi
        exact hi.symm
      rw [hi_eq] at hexec
      cases hexec
      refine ⟨t, hinv, pBig_reaches_trans hreach hreach1, hpc', ?_, ?_, ?_, ?_⟩
      · intro hbad
        exact absurd hbad (by omega)
      · intro hbad
        exact absurd hbad (by omega)
      · intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [href]
          exact hu.ticketLocks.1 (by omega)
        · rw [href]
          exact hu.ticketLocks.2.2.2.2.2 (by omega)
        · rw [href]
          exact hu.ticketLocks.2.1 (by omega)
      · intro hbad
        exact absurd hbad (by omega)
    by_cases hnT : n = 3 ∨ n = 8 ∨ n = 11 ∨ n = 14 ∨ n = 22 ∨ n = 26 ∨ n = 33 ∨
        n = 42 ∨ n = 51 ∨ n = 56 ∨ n = 64 ∨ n = 73 ∨ n = 82 ∨ n = 90 ∨ n = 98 ∨
        n = 104 ∨ n = 111 ∨ n = 114 ∨ n = 123 ∨ n = 131
    · by_cases hn22 : n = 22
      · subst hn22
        obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ := ih 19 (by omega) (by omega) (by decide)
        obtain ⟨i, t, r, d, l', hi, -, -, -, -, -, -, hreach1, hinv, ⟨-, hj, -, -, -⟩,
          -⟩ :=
          pBig_step_from hM hpw hf hc hu (by omega) (by omega)
        have hs19 : pBigS[19]? = some (.jump (pBigBase + 22)) := by
          rw [pBigS_cryptoWrap (show (15 : Nat) < 18 by omega)]
          simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have hi19 : (M.code p_big).instr (pBigBase + 19) =
            some (.jump (pBigBase + 22)) := by
          have hh := pBig_instr_at hM hs19
          simp only [elaborateStmt, elaborateOperand] at hh
          exact hh
        have hi_eq : i = .jump (pBigBase + 22) := by
          rw [hpcu, hi19] at hi
          simp only [Option.some.injEq] at hi
          exact hi.symm
        refine ⟨t, hinv, pBig_reaches_trans hreach hreach1, hj _ hi_eq, ?_, ?_, ?_, ?_⟩
        · intro hbad
          exact absurd hbad (by omega)
        · intro hbad
          exact absurd hbad (by omega)
        · intro hbad
          exact absurd hbad (by omega)
        · intro hbad
          exact absurd hbad (by omega)
      by_cases hn123 : n = 123
      · subst hn123
        obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ := ih 121 (by omega) (by omega) (by decide)
        obtain ⟨i, t, r, d, l', hi, -, -, -, -, -, -, hreach1, hinv, ⟨-, hj, -, -, -⟩,
          -⟩ :=
          pBig_step_from hM hpw hf hc hu (by omega) (by omega)
        have hs121 : pBigS[121]? = some (.jump (pBigBase + 123)) := by
          rw [pBigS_ctEq (show (14 : Nat) < 16 by omega)]
          simp only [pBigCtEqSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have hi121 : (M.code p_big).instr (pBigBase + 121) =
            some (.jump (pBigBase + 123)) := by
          have hh := pBig_instr_at hM hs121
          simp only [elaborateStmt, elaborateOperand] at hh
          exact hh
        have hi_eq : i = .jump (pBigBase + 123) := by
          rw [hpcu, hi121] at hi
          simp only [Option.some.injEq] at hi
          exact hi.symm
        refine ⟨t, hinv, pBig_reaches_trans hreach hreach1, hj _ hi_eq, ?_, ?_, ?_, ?_⟩
        · intro hbad
          exact absurd hbad (by omega)
        · intro hbad
          exact absurd hbad (by omega)
        · intro hbad
          exact absurd hbad (by omega)
        · intro hbad
          exact absurd hbad (by omega)
      · obtain ⟨u, hu, hreach, hpcu, hreg8u, hreg9u, -, -⟩ :=
          ih (n - 2) (by omega) (by omega) (pBig_ne_and_sub_two hnT hn22 hn123)
        obtain ⟨i, t, r, d, l', hi, hc8, -, -, -, hc12, -, hreach1, hinv,
          ⟨hb, -, -, -, -⟩, -⟩ :=
          pBig_step_from hM hpw hf hc hu (by omega) (by omega)
        have hdisj : (u.ctl 0).pc = pBigBase + 1 ∨ (u.ctl 0).pc = pBigBase + 6 ∨
            (u.ctl 0).pc = pBigBase + 9 ∨ (u.ctl 0).pc = pBigBase + 12 ∨
            (u.ctl 0).pc = pBigBase + 24 ∨ (u.ctl 0).pc = pBigBase + 31 ∨
            (u.ctl 0).pc = pBigBase + 40 ∨ (u.ctl 0).pc = pBigBase + 49 ∨
            (u.ctl 0).pc = pBigBase + 54 ∨ (u.ctl 0).pc = pBigBase + 62 ∨
            (u.ctl 0).pc = pBigBase + 71 ∨ (u.ctl 0).pc = pBigBase + 80 ∨
            (u.ctl 0).pc = pBigBase + 88 ∨ (u.ctl 0).pc = pBigBase + 96 ∨
            (u.ctl 0).pc = pBigBase + 102 ∨ (u.ctl 0).pc = pBigBase + 109 ∨
            (u.ctl 0).pc = pBigBase + 112 ∨ (u.ctl 0).pc = pBigBase + 129 := by
          rcases hnT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rw [hpcu] <;> first
              | exact (hn22 rfl).elim
              | exact (hn123 rfl).elim
              | repeat (first | exact Or.inl rfl | exact rfl | apply Or.inr)
        obtain ⟨rb, tg, hi_eq, htg, -⟩ := hc12 hdisj
        have hdis := hc8 rb tg hi_eq
        have hregne : ((u.ctl 0).atJoin (M.code p_big)).reg rb ≠ 0 := by
          rcases hdis with ⟨h1, rfl, -⟩ | ⟨h1, rfl, -⟩ | ⟨h1, rfl, -⟩
          · show (u.ctl 0).reg 5 ≠ 0
            have h5 := hu.regVals.2.2.2 (by omega)
            omega
          · show (u.ctl 0).reg 8 ≠ 0
            have h8 := hreg8u (by omega)
            omega
          · show (u.ctl 0).reg 9 ≠ 0
            have h9 := hreg9u (by omega)
            omega
        have hpc' : (t.ctl 0).pc = pBigBase + n := by
          have h1 := (hb rb tg hi_eq).1 hregne
          rcases hnT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rw [h1, htg, hpcu]
        refine ⟨t, hinv, pBig_reaches_trans hreach hreach1, hpc', ?_, ?_, ?_, ?_⟩
        · intro hbad
          rcases hnT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hbad with h | h | h | h | h | h | h | h | h | h | h | h | h |
            h | h <;> cases h
        · intro hbad
          rcases hnT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hbad with h | h <;> cases h
        · intro hbad
          rcases hnT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            cases hbad
        · intro hbad
          rcases hnT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            cases hbad
    · exact pBig_reaches_pc_step hM hpw hf hc hn147 hnE hn0 hn136 hn135 hnT ih
end Gabbro.Core.Goal.M1
