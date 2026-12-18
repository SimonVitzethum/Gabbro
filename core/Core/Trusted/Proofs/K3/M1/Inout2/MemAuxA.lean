module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemRunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Preservation lemmas for the `p_mem` reference and control invariants (assignment
  K3-W2b): an allocation of the 512-word cell, the sequential store and load at its
  base, and the control shapes the body instructions leave behind. The durable region
  is absent, so an allocation keeps nothing and zeroes its words.
-/

/-- The allocation step of `p_mem` (with every prior cell freed) keeps the reference
    invariant. -/
theorem memRefInv_allocStep {s : State} (hs : MemRefInv s) {b d shp : Nat}
    (hb : b + 512 ≤ 2 ^ 64)
    (hfreed : ∀ l cell, s.cells l = some cell → cell.state = .freed) :
    MemRefInv (Step.apply s (.alloc 0 b 512 0 .data 0 d (fun _ => some (0, 1)) false shp)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := hs
  have hkeep : s.keeps 0 b 512 0 .data false = false := by
    cases hcb : s.cells b with
    | none => simp only [State.keeps, h5, hcb]
    | some cell => simp only [State.keeps, h5, hcb]
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h13, h14, h15, h16, h17, ?_,
    ?_, ?_, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, ?_, h33⟩
  · intro l cell hl
    change upd s.cells b (some _) l = some cell at hl
    by_cases hlb : l = b
    · subst hlb
      rw [updAtSelf] at hl
      cases hl
      exact ⟨rfl, h3 0, rfl, rfl, rfl, rfl, rfl, hb, Or.inl rfl⟩
    · rw [updAtOther _ _ hlb] at hl
      exact h6 l cell hl
  · intro l₁ l₂ c₁ c₂ h1c hc1 h2c hc2
    change upd s.cells b (some _) l₁ = some c₁ at h1c
    change upd s.cells b (some _) l₂ = some c₂ at h2c
    by_cases h1b : l₁ = b
    · subst h1b
      rw [updAtSelf] at h1c
      by_cases h2b : l₂ = l₁
      · exact h2b.symm
      · rw [updAtOther _ _ h2b] at h2c
        rw [hfreed l₂ c₂ h2c] at hc2
        cases hc2
    · rw [updAtOther _ _ h1b] at h1c
      rw [hfreed l₁ c₁ h1c] at hc1
      cases hc1
  · intro l
    show (if s.keeps 0 b 512 0 .data false = false ∧ b ≤ l ∧ l < b + 512 then 0
      else s.word l) = 0 ∨ (if s.keeps 0 b 512 0 .data false = false ∧ b ≤ l ∧
        l < b + 512 then 0 else s.word l) = 7
    by_cases hrange : b ≤ l ∧ l < b + 512
    · rw [if_pos ⟨by rw [hkeep], hrange.1, hrange.2⟩]
      exact Or.inl rfl
    · rw [if_neg (fun h => hrange ⟨h.2.1, h.2.2⟩)]
      exact h8 l
  · intro l
    show (if s.keeps 0 b 512 0 .data false = false ∧ b ≤ l ∧ l < b + 512 then 0
      else s.durable l) = 0 ∨ (if s.keeps 0 b 512 0 .data false = false ∧ b ≤ l ∧
        l < b + 512 then 0 else s.durable l) = 7
    by_cases hrange : b ≤ l ∧ l < b + 512
    · rw [if_pos ⟨by rw [hkeep], hrange.1, hrange.2⟩]
      exact Or.inl rfl
    · rw [if_neg (fun h => hrange ⟨h.2.1, h.2.2⟩)]
      exact h9 l
  · intro p hp
    exact h10 p (List.mem_filter.mp hp).1
  · intro p hp
    exact h11 p (List.mem_filter.mp hp).1
  · show s.secretWrites.filter (fun p => s.keeps 0 b 512 0 .data false ||
      !decide (b ≤ p.2.1 ∧ p.2.1 < b + 512)) = []
    simp only [h12, List.filter_nil]
  · intro c hc
    show upd s.held 0 (⟨b, (s.cells b).elim 0 (fun cell => cell.gen + 1), true⟩ ::
      s.held 0) c = []
    rw [updAtOther _ _ hc]
    exact h18 c hc
  · intro l hl
    change l ∈ b :: s.sinceStart at hl
    simp only [List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact hb
    · exact h19 l hl
  · intro p hp
    change p ∈ (if s.keeps 0 b 512 0 .data false then s.bypass
      else (List.range 512).map (fun k => (0, b + k, s.word (b + k), false)) ++
        s.bypass) at hp
    rw [hkeep] at hp
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨k, -, rfl⟩ | hp
    · exact ⟨rfl, by show s.word (b + k) ≤ 7; rcases h8 (b + k) with h | h <;> omega⟩
    · exact h20 p hp
  · intro l g
    show (if l = b ∧ g = (s.cells b).elim 0 (fun cell => cell.gen + 1) then 0
      else s.creator l g) = 0
    by_cases hcg : l = b ∧ g = (s.cells b).elim 0 (fun cell => cell.gen + 1)
    · rw [if_pos hcg]
    · rw [if_neg hcg]
      exact h32 l g

/-- The store step of `p_mem` keeps the reference invariant. -/
theorem memRefInv_storeStep {s : State} (hs : MemRefInv s) {b g d L : Nat}
    (hb : b < 2 ^ 64) (hL : L = 0) :
    MemRefInv (Step.apply s (.access 0 ⟨b, g, true⟩
      ⟨0, .write, b, .sc, 7, none, 1, 0, L⟩ none d)) := by
  subst hL
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, ?_, ?_, ?_, h13, h14, h15, h16, h17,
    h18, h19, ?_, ?_, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩
  · intro l
    show (if (⟨0, AccessKind.write, b, Order.sc, 7, none, 1, 0, 0⟩ : Event).kind.writes
      then upd s.word b 7 else s.word) l = 0 ∨ (if (⟨0, AccessKind.write, b, Order.sc,
        7, none, 0, 1, 0⟩ : Event).kind.writes then upd s.word b 7 else s.word) l = 7
    simp only [AccessKind.writes, ↓reduceIte]
    by_cases hlb : l = b
    · subst hlb
      rw [updAtSelf]
      exact Or.inr rfl
    · rw [updAtOther _ _ hlb]
      exact h8 l
  · intro p hp
    change p ∈ (b, 7) :: s.dirty at hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact h10 p hp
  · intro p hp
    change p ∈ (0, b) :: s.written at hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact h11 p hp
  · show (if (⟨0, AccessKind.write, b, Order.sc, 7, none, 1, 0, 0⟩ : Event).kind.writes &&
      decide (0 < (⟨0, AccessKind.write, b, Order.sc, 7, none, 1, 0, 0⟩ :
        Event).label) then (s.dom 0, b, b, g) :: s.secretWrites else s.secretWrites) = []
    exact h12
  · intro p hp
    change p ∈ (0, b, s.word b, false) :: s.bypass at hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨rfl, by show s.word b ≤ 7; rcases h8 b with h | h <;> omega⟩
    · exact h20 p hp
  · intro ev hev
    change ev ∈ s.events ++ [⟨0, AccessKind.write, b, Order.sc, 7, none, 1, 0, 0⟩] at hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with hev | rfl
    · exact h21 ev hev
    · exact ⟨rfl, rfl, rfl, rfl, le_refl 7, hb⟩

/-- The load step of `p_mem` keeps the reference invariant. -/
theorem memRefInv_loadStep {s : State} (hs : MemRefInv s) {b g d v L : Nat} {rf : Option Nat}
    (hb : b < 2 ^ 64) (hv : v ≤ 7) (hL : L = 0) :
    MemRefInv (Step.apply s (.access 0 ⟨b, g, true⟩
      ⟨0, .read, b, .sc, v, rf, 1, 0, L⟩ none d)) := by
  subst hL
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, ?_, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩
  intro ev hev
  change ev ∈ s.events ++ [⟨0, AccessKind.read, b, Order.sc, v, rf, 1, 0, 0⟩] at hev
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with hev | rfl
  · exact h21 ev hev
  · exact ⟨rfl, rfl, rfl, rfl, hv, hb⟩

/-- Setting a register to a word of label `0` and advancing keeps the control
    invariant, when the register is not `1`, is one of `0, 2, 3, 4`, and is `0` at
    register `4`. -/
theorem memCtlInv_set_next_zero {l : Ctl} (hl : MemCtlInv l) {r v : Nat}
    (h4 : r ≠ 4 ∨ v % 2 ^ 64 = 0) (h1 : r ≠ 1) (hro : r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4) :
    MemCtlInv (l.set r v 0).next := by
  obtain ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctl, hcap, hcapLab, hreg4, hreg1,
    hregO⟩ := hl
  refine ⟨?_, ?_, hmsg, hmsgLab, htaken, hctl, hcap, hcapLab, ?_, ?_, ?_⟩
  · intro x
    show upd l.lab r 0 x = 0
    by_cases hx : x = r
    · rw [hx, updAtSelf]
    · rw [updAtOther _ _ hx]
      exact hlab x
  · intro x
    show upd l.rel r false x = false
    by_cases hx : x = r
    · rw [hx, updAtSelf]
    · rw [updAtOther _ _ hx]
      exact hrel x
  · show upd l.reg r (v % 2 ^ 64) 4 = 0
    rcases h4 with h4ne | h4z
    · rw [updAtOther _ _ (fun h => h4ne h.symm)]
      exact hreg4
    · by_cases hx : r = 4
      · subst hx
        rw [updAtSelf]
        exact h4z
      · rw [updAtOther _ _ (fun h => hx h.symm)]
        exact hreg4
  · show upd l.reg r (v % 2 ^ 64) 1 = 0
    rw [updAtOther _ _ (fun h => h1 h.symm)]
    exact hreg1
  · refine ⟨fun x hx0 hx1 hx2 hx3 hx4 hx8 => ?_, ?_⟩
    · show upd l.reg r (v % 2 ^ 64) x = 0
      by_cases hx : x = r
      · subst hx
        rcases hro with rfl | rfl | rfl | rfl
        · exact (hx0 rfl).elim
        · exact (hx2 rfl).elim
        · exact (hx3 rfl).elim
        · exact (hx4 rfl).elim
      · rw [updAtOther _ _ hx]
        exact hregO.1 x hx0 hx1 hx2 hx3 hx4 hx8
    · show upd l.reg r (v % 2 ^ 64) 8 = 0 ∨ upd l.reg r (v % 2 ^ 64) 8 = 1
      have h8ne : r ≠ 8 := by
        rcases hro with rfl | rfl | rfl | rfl <;> omega
      rw [updAtOther _ _ (fun h => h8ne h.symm)]
      exact hregO.2

/-- Advancing the address keeps the control invariant. -/
theorem memCtlInv_next {l : Ctl} (hl : MemCtlInv l) : MemCtlInv l.next :=
  hl

/-- Putting a handle in register `1` with label `0` and advancing keeps the control
    invariant. -/
theorem memCtlInv_allocCtl {l : Ctl} {cap : Cap} {cl : Nat} (hl : MemCtlInv l)
    (hcl : cl = 0) : MemCtlInv ((l.withCap 1 cap).withCapLab 1 cl) := by
  obtain ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctl, hcap, hcapLab, hreg4, hreg1,
    hregO⟩ := hl
  refine ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctl, ?_, ?_, hreg4, hreg1, hregO⟩
  · intro x hx
    show upd l.cap 1 cap x = noCap
    rw [updAtOther _ _ hx]
    exact hcap x hx
  · intro x
    show upd l.capLab 1 cl x = 0
    by_cases hx : x = 1
    · rw [hx, updAtSelf]
      exact hcl
    · rw [updAtOther _ _ hx]
      exact hcapLab x

/-- Putting a handle in register `1` with label `0` and the status `0` or `1` in register
    `8` with label `0` keeps the control invariant. -/
theorem memCtlInv_allocS {l : Ctl} {cap : Cap} {cl nv : Nat} (hl : MemCtlInv l)
    (hcl : cl = 0) (hnv : nv = 0 ∨ nv = 1) :
    MemCtlInv (((l.withCap 1 cap).withCapLab 1 cl).set 8 nv 0) := by
  obtain ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctl, hcap, hcapLab, hreg4, hreg1,
    hregO⟩ := hl
  refine ⟨?_, ?_, hmsg, hmsgLab, htaken, hctl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    show upd l.lab 8 0 x = 0
    by_cases hx : x = 8
    · rw [hx, updAtSelf]
    · rw [updAtOther _ _ hx]
      exact hlab x
  · intro x
    show upd l.rel 8 false x = false
    by_cases hx : x = 8
    · rw [hx, updAtSelf]
    · rw [updAtOther _ _ hx]
      exact hrel x
  · intro x hx
    show upd l.cap 1 cap x = noCap
    rw [updAtOther _ _ hx]
    exact hcap x hx
  · intro x
    show upd l.capLab 1 cl x = 0
    by_cases hx : x = 1
    · rw [hx, updAtSelf]
      exact hcl
    · rw [updAtOther _ _ hx]
      exact hcapLab x
  · show upd l.reg 8 (nv % 2 ^ 64) 4 = 0
    rw [updAtOther _ _ (by omega : (4 : Nat) ≠ 8)]
    exact hreg4
  · show upd l.reg 8 (nv % 2 ^ 64) 1 = 0
    rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 8)]
    exact hreg1
  · refine ⟨fun x hx0 hx1 hx2 hx3 hx4 hx8 => ?_, ?_⟩
    · show upd l.reg 8 (nv % 2 ^ 64) x = 0
      rw [updAtOther _ _ hx8]
      exact hregO.1 x hx0 hx1 hx2 hx3 hx4 hx8
    · show upd l.reg 8 (nv % 2 ^ 64) 8 = 0 ∨ upd l.reg 8 (nv % 2 ^ 64) 8 = 1
      rw [updAtSelf]
      rcases hnv with rfl | rfl
      · exact Or.inl (by simp only [Nat.zero_mod])
      · exact Or.inr (Nat.mod_eq_of_lt (by omega))

/-- Opening a branch on a register of label `0` keeps the control invariant: the opened
    label joins the register label with the label an earlier entry at this address may
    carry, both `0`. -/
theorem memCtlInv_branched {l : Ctl} (hl : MemCtlInv l) {r t : Nat} :
    MemCtlInv (l.branched r t) := by
  obtain ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctl, hcap, hcapLab, hreg4, hreg1,
    hregO⟩ := hl
  refine ⟨hlab, hrel, hmsg, hmsgLab, htaken, ?_, hcap, hcapLab, hreg4, hreg1, hregO⟩
  intro e he
  change e ∈ (l.lab r ||| ((l.ctl.find? fun e => e.2 == l.pc).map Prod.fst).getD 0, l.pc) ::
    l.ctl.filter (fun e => e.2 != l.pc) at he
  simp only [List.mem_cons, List.mem_filter] at he
  rcases he with rfl | ⟨he1, -⟩
  · show l.lab r ||| ((l.ctl.find? fun e => e.2 == l.pc).map Prod.fst).getD 0 = 0
    rw [hlab r]
    cases hf : l.ctl.find? (fun e => e.2 == l.pc) with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      exact joinLabel_zero_zero
    | some f =>
      have hfmem : f ∈ l.ctl := List.mem_of_find?_eq_some hf
      have hf1 : f.1 = 0 := hctl f hfmem
      simp only [Option.map_some, Option.getD_some, hf1]
      exact joinLabel_zero_zero
  · exact hctl e he1

end Gabbro.Core.Goal.M1.Inout
