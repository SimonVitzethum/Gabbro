module

public import Core.Trusted.Proofs.K3.S.ImageS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  A concrete host for the image of `p0` (assignment K3-SRE): it answers every call with `0`
  and no stores, except that input and start calls may return any word (as the contract
  allows) and the fixed-mapping call `5` answers exactly as the generic host does, so that
  a fixed mapping is answered with the requested address only where it maps. It starts no
  thread but by call `3`, exits exactly by call `4`, stops exactly by call `8`, blocks
  exactly the input call `0`, maps exactly where the generic contract maps, and backs no
  persistent memory, so it keeps the host contract `p0` selects.
-/

/-- The answer of the concrete host to the fixed-mapping call `5`: the requested address
    where it maps, the error `-12` at the error address `-22`, and `-22` otherwise. -/
def fixedAnswer (args : List Nat) : Nat :=
  if args.getD 0 0 % 4096 = 0 ∧ 2 ^ 32 ≤ args.getD 0 0 ∧
      args.getD 0 0 + args.getD 1 0 ≤ 2 ^ 47 then args.getD 0 0 % 2 ^ 64
  else if args.getD 0 0 = 2 ^ 64 - 22 then 2 ^ 64 - 12 else 2 ^ 64 - 22

/-- The concrete host keeping the contract of `p0`. -/
def os0 : S.Os where
  answer := fun _ n args _ _ r ps => ps = [] ∧
    (if n = 5 then r = fixedAnswer args
     else if n = 0 then r < 2 ^ 64
     else if n = 3 then r < 2 ^ 64 else r = 0)
  spawn := fun n args => if n = 3 then some (args.getD 0 0, args.getD 1 0) else none
  exits := fun n => decide (n = 4)
  persistent := fun _ => false
  startRegs := fun _ => 0
  startFlags := ⟨false, false, false, false, false, false, false⟩
  spawnRegs := fun _ _ _ _ _ => 0
  spawnFlags := fun _ _ _ _ => ⟨false, false, false, false, false, false, false⟩
  stops := fun n args => if n = 8 then some (args.getD 0 0) else none
  blocks := fun n _ => n == 0
  maps := fun n args r => if (n = 2 ∨ n = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧
      r % 4096 = 0 ∧ r + args.getD (if n = 2 then 0 else 1) 0 ≤ 2 ^ 47
    then some (r, args.getD (if n = 2 then 0 else 1) 0) else none
  fixed := fun n => decide (n = 5)
  fairSched := true
  fairBound := 1

/-- The condition under which the concrete host maps. -/
theorem os0_maps_some {n : Nat} {args : List Nat} {r a len : Nat}
    (h : os0.maps n args r = some (a, len)) :
    (n = 2 ∨ n = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
      r + args.getD (if n = 2 then 0 else 1) 0 ≤ 2 ^ 47 ∧ a = r ∧
      len = args.getD (if n = 2 then 0 else 1) 0 := by
  by_cases hc : (n = 2 ∨ n = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
      r + args.getD (if n = 2 then 0 else 1) 0 ≤ 2 ^ 47
  · simp only [os0, hc, ↓reduceIte, true_and, and_true, Option.some.injEq,
      Prod.mk.injEq] at h
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h.1.symm, h.2.symm⟩
  · simp only [os0, hc, ↓reduceIte] at h
    cases h

/-- Where the mapping condition holds, the concrete host maps. -/
theorem os0_maps_of_cond {n : Nat} {args : List Nat} {r : Nat}
    (hc : (n = 2 ∨ n = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
      r + args.getD (if n = 2 then 0 else 1) 0 ≤ 2 ^ 47) :
    os0.maps n args r = some (r, args.getD (if n = 2 then 0 else 1) 0) := by
  simp only [os0, hc, ↓reduceIte, true_and, and_true]

/-- `2` to the fifth is below `2` to the sixty-fourth, as an atom inequality for `omega`. -/
theorem two_pow64_ge : 22 ≤ 2 ^ 64 := by
  have h5 : (2 : Nat) ^ 5 = 32 := rfl
  have hle : (2 : Nat) ^ 5 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- The answer of the fixed-mapping call is a word. -/
theorem fixedAnswer_lt (args : List Nat) : fixedAnswer args < 2 ^ 64 := by
  have h22 : 22 ≤ 2 ^ 64 := two_pow64_ge
  by_cases hc : args.getD 0 0 % 4096 = 0 ∧ 2 ^ 32 ≤ args.getD 0 0 ∧
      args.getD 0 0 + args.getD 1 0 ≤ 2 ^ 47
  · simp only [fixedAnswer, hc, ↓reduceIte]
    exact Nat.mod_lt _ (by omega)
  · simp only [fixedAnswer, hc, ↓reduceIte]
    by_cases ha : args.getD 0 0 = 2 ^ 64 - 22 <;>
      simp only [ha, ↓reduceIte] <;> omega

/-- The answer of the fixed-mapping call equals the requested address only where the
    contract maps at that address. -/
theorem fixedAnswer_eq_iff {args : List Nat} :
    fixedAnswer args = args.getD 0 0 →
    (args.getD 0 0 % 4096 = 0 ∧ 2 ^ 32 ≤ args.getD 0 0 ∧
      args.getD 0 0 + args.getD 1 0 ≤ 2 ^ 47) := by
  intro h
  have h22 : 22 ≤ 2 ^ 64 := two_pow64_ge
  by_cases hc : args.getD 0 0 % 4096 = 0 ∧ 2 ^ 32 ≤ args.getD 0 0 ∧
      args.getD 0 0 + args.getD 1 0 ≤ 2 ^ 47
  · exact hc
  · exfalso
    simp only [fixedAnswer, hc, ↓reduceIte] at h
    by_cases ha : args.getD 0 0 = 2 ^ 64 - 22
    · simp only [ha, ↓reduceIte] at h
      omega
    · simp only [ha, ↓reduceIte] at h
      exact ha h.symm

/-- A text not selecting row 17 has a contract that does not select it either. -/
theorem scontract_freshRandom_false_of_not_mem {p : String} (h : ¬ (17 ∈ rowsOfText p)) :
    (M0.scontract p).freshRandom = false := by
  show decide (17 ∈ rowsOfText p) = false
  exact decide_eq_false h

/-- A text not selecting row 19 has a contract that does not select it either. -/
theorem scontract_fairSched_false_of_not_mem {p : String} (h : ¬ (19 ∈ rowsOfText p)) :
    (M0.scontract p).fairSched = false := by
  show decide (19 ∈ rowsOfText p) = false
  exact decide_eq_false h

/-- The contract of `p0` does not select row 17: its rows are `7`, `3` and `18`. -/
theorem p0_freshRandom_false : (M0.scontract p0).freshRandom = false :=
  scontract_freshRandom_false_of_not_mem (by
    rw [p0_selections.1]
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    intro h
    rcases h with h | h | h <;> exact absurd h (by decide))

/-- The contract of `p0` does not select row 19: its rows are `7`, `3` and `18`. -/
theorem p0_fairSched_false : (M0.scontract p0).fairSched = false :=
  scontract_fairSched_false_of_not_mem (by
    rw [p0_selections.1]
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    intro h
    rcases h with h | h | h <;> exact absurd h (by decide))

/-- The concrete host keeps the host contract `p0` selects. -/
theorem os0_ok : S.OsOk (M0.scontract p0) os0 := by
  have hio : ∀ n, (M0.scontract p0).io.fixed n = decide (n = 5) := by
    intro n
    rw [p0_scontract.1]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hist n args view mapped
    by_cases hn5 : n = 5
    · subst hn5
      exact ⟨fixedAnswer args, [], by
        simp only [os0, ↓reduceIte, eq_self_iff_true, true_and]⟩
    · by_cases hn0 : n = 0
      · subst hn0
        exact ⟨0, [], by
          simp only [os0, hn5, ↓reduceIte, eq_self_iff_true, true_and]
          exact pow_pos (by omega) 64⟩
      · by_cases hn3 : n = 3
        · subst hn3
          exact ⟨0, [], by
            simp only [os0, hn5, hn0, ↓reduceIte, eq_self_iff_true, true_and]
            exact pow_pos (by omega) 64⟩
        · exact ⟨0, [], by
            simp only [os0, hn5, hn0, hn3, ↓reduceIte, eq_self_iff_true, true_and]⟩
  · intro hist n args view mapped r ps hans
    obtain ⟨-, hr⟩ := hans
    by_cases hn5 : n = 5
    · subst hn5
      simp only [↓reduceIte] at hr
      rw [hr]
      exact fixedAnswer_lt args
    · by_cases hn0 : n = 0
      · subst hn0
        simp only [hn5, ↓reduceIte] at hr
        exact hr
      · by_cases hn3 : n = 3
        · subst hn3
          simp only [hn5, hn0, ↓reduceIte] at hr
          exact hr
        · simp only [hn5, hn0, hn3, ↓reduceIte] at hr
          rw [hr]
          exact pow_pos (by omega) 64
  · intro hist n args view view' mapped r r' ps ps' hin hans hr' _ hps'
    have hn0 : n = 0 := by
      rw [p0_scontract.1] at hin
      change (if n = 0 then some (args.getD 0 0) else none).isSome at hin
      by_cases h0 : n = 0
      · exact h0
      · simp only [h0, ↓reduceIte, Option.isSome_none, not_false_eq_true,
          Option.isSome_some] at hin
        cases hin
    subst hn0
    obtain ⟨hps, -⟩ := hans
    have hps'eq : ps' = [] := by
      rcases hps' with h | h
      · rw [hps] at h
        simp only [List.map_nil, List.map_eq_nil_iff] at h
        exact h
      · exact h
    subst hps'eq
    refine ⟨rfl, ?_⟩
    simp only [os0, show ¬ ((0 : Nat) = 5) by omega, ↓reduceIte]
    exact hr'
  · intro hist n args v v' mapped r ps _ _ hans
    exact hans
  · intro hist n args view mapped r ps hans p hp
    obtain ⟨hps, -⟩ := hans
    rw [hps] at hp
    exact (List.not_mem_nil hp).elim
  · intro n args e sp hsp
    by_cases hn3 : n = 3
    · subst hn3
      simp only [os0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp
      exact ⟨by rw [p0_scontract.2.1], hsp.1.symm, hsp.2.symm⟩
    · simp only [os0, hn3, ↓reduceIte] at hsp
      cases hsp
  · intro n
    show (decide (n = 4) = true) ↔ n = (M0.scontract p0).exitCall
    rw [p0_scontract.2.2.1]
    simp only [decide_eq_true_eq]
  · intro n args k
    by_cases hn8 : n = 8
    · subst hn8
      constructor
      · intro h
        simp only [os0, ↓reduceIte, Option.some.injEq] at h
        refine ⟨?_, h.symm⟩
        rw [p0_scontract.1]
        rfl
      · intro h
        simp only [os0, ↓reduceIte, Option.some.injEq]
        exact h.2.symm
    · constructor
      · intro h
        simp only [os0, hn8, ↓reduceIte] at h
        cases h
      · intro h
        obtain ⟨h1, -⟩ := h
        rw [p0_scontract.1] at h1
        change decide (n = 8) = true at h1
        simp only [decide_eq_true_eq] at h1
        exact absurd h1 hn8
  · intro hist n args view mapped r hsp hrlt
    by_cases hn3 : n = 3
    · subst hn3
      refine ⟨[], ?_⟩
      simp only [os0, show ¬ ((3 : Nat) = 5) by omega, ↓reduceIte]
      exact ⟨True.intro, hrlt⟩
    · simp only [os0, hn3, ↓reduceIte, Option.isSome_none] at hsp
      cases hsp
  · intro hist n args view mapped r ps hspawns hspawn hans
    have hn3 : n = 3 := by
      rw [p0_scontract.1] at hspawns
      change decide (n = 3) = true at hspawns
      exact decide_eq_true_eq.mp hspawns
    subst hn3
    simp only [os0, ↓reduceIte] at hspawn
    cases hspawn
  · intro hist n args view mapped r ps hstop hans
    have hn8 : n = 8 := by
      rw [p0_scontract.1] at hstop
      change decide (n = 8) = true at hstop
      exact decide_eq_true_eq.mp hstop
    obtain ⟨-, hr⟩ := hans
    subst hn8
    by_cases hn5 : (8 : Nat) = 5
    · omega
    · by_cases hn0 : (8 : Nat) = 0
      · omega
      · by_cases hn3 : (8 : Nat) = 3
        · omega
        · simp only [hn5, hn0, hn3, ↓reduceIte] at hr
          exact hr
  · intro hist n args view mapped r ps hfixed hans hrargs
    have hn5 : n = 5 := by
      have hf := hio n
      rw [hf] at hfixed
      exact decide_eq_true_eq.mp hfixed
    subst hn5
    obtain ⟨-, hr⟩ := hans
    simp only [↓reduceIte] at hr
    have hc := fixedAnswer_eq_iff (hr.symm.trans hrargs)
    have hcond : (5 = 2 ∨ 5 = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
        r + args.getD (if (5 : Nat) = 2 then 0 else 1) 0 ≤ 2 ^ 47 := by
      rw [hrargs]
      simp only [show ¬ ((5 : Nat) = 2) by omega, ↓reduceIte]
      exact ⟨Or.inr ⟨True.intro, True.intro⟩, hc.2.1, hc.1, hc.2.2⟩
    rw [p0_scontract.1]
    show os0.maps 5 args r ≠ none
    rw [os0_maps_of_cond hcond]
    intro hcontra
    cases hcontra
  · intro x
    show os0.persistent x = (M0.scontract p0).persistent x
    rw [p0_scontract.2.2.2 x]
    rfl
  · intro hist n args args' view mapped r ps hblind _ _ _ hans
    rw [p0_scontract.1] at hblind
    change (false = true) at hblind
    cases hblind
  · intro hist n args view mapped r ps hrevoke hans
    have hn7 : n = 7 := by
      rw [p0_scontract.1] at hrevoke
      change (if n = 7 then some (args.getD 0 0, args.getD 1 0) else none).isSome = true at hrevoke
      by_cases h7 : n = 7
      · exact h7
      · simp only [h7, ↓reduceIte, Option.isSome_none] at hrevoke
        cases hrevoke
    obtain ⟨-, hr⟩ := hans
    subst hn7
    by_cases hn5 : (7 : Nat) = 5
    · omega
    · by_cases hn0 : (7 : Nat) = 0
      · omega
      · by_cases hn3 : (7 : Nat) = 3
        · omega
        · simp only [hn5, hn0, hn3, ↓reduceIte] at hr
          exact hr
  · intro n args regs f r _
    rfl
  · intro n args regs f _
    rfl
  · intro n args r
    rw [p0_scontract.1]
    rfl
  · intro n
    rw [hio n]
    rfl
  · intro n args
    rw [p0_scontract.1]
    rfl
  · intro hist n args view mapped r ps a len a' len' hans hmaps _
    obtain ⟨hfirst, h32, -, -, -, -⟩ := os0_maps_some hmaps
    by_cases hn5 : n = 5
    · subst hn5
      refine Or.inl ?_
      show os0.fixed 5 = true
      rfl
    · obtain ⟨-, hr⟩ := hans
      rcases hfirst with hn2 | ⟨hn5', -⟩
      · subst hn2
        by_cases hn0 : (2 : Nat) = 0
        · omega
        · by_cases hn3 : (2 : Nat) = 3
          · omega
          · simp only [hn5, hn0, hn3, ↓reduceIte] at hr
            rw [hr] at h32
            have hpos : 0 < 2 ^ 32 := pow_pos (by omega) 32
            exact absurd h32 (Nat.not_le_of_gt hpos)
      · exact (hn5 hn5').elim
  · intro hf
    have hf17 : (rowsOfText p0).contains 17 = false := by
      rw [p0_selections.1]; rfl
    have hfr : (M0.scontract p0).freshRandom = false := hf17
    rw [hfr] at hf
    cases hf
  · intro hf
    exact ⟨rfl, Nat.zero_lt_one⟩

end Gabbro.Core.Goal
