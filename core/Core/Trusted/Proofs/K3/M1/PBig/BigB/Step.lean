module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.PcFacts
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Inv

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Successor assembly for the pc-indexed B facts of `p_big` (assignment K3-BB1,
  step 1): one lemma per successor shape a B step of `p_big` takes (a write to a
  register and advance, a release-flag write and advance, advance alone, an
  allocation and advance, a page allocation and advance). Each lemma takes the
  facts at the current address, the label and owed conditions the step needs, and
  the register-range clauses at the successor address as hypotheses — those are
  discharged per segment from the facts at the current address, the value the step
  writes, and arithmetic on the concrete address. The handle ranges follow from
  the universal base bound and, at an allocation, from the handle written.
-/

/-- A handle is the handle of its three fields. -/
theorem handle_eta (h : Handle) : h = ⟨h.base, h.gen, h.write⟩ := by
  cases h
  rfl

/-- The open-control label of a control whose branch labels are all `0` is `0`. -/
theorem ctlLab_zero {t : TCtl} (h : ∀ e ∈ t.ctl, e.1 = 0) : t.ctlLab = 0 :=
  foldl_or_zero rfl h

/-- A register write and advance keep the pc-indexed facts at the successor address. -/
theorem pcFacts_put_next {pc r v lb : Nat} {t : TCtl} {ins : Instr}
    {vv : View} {tc : Touch} {cell w : Nat}
    (ht : PBigPcFacts pc t) (hlb : r = 9 ∨ lb = 0) (hvv : vv.pc ≤ pc + 1)
    (hrel6 : (pBigBase + 84 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 86) →
      (t.put r v lb).next.rel 6 = true ∧ (t.put r v lb).next.reg 6 < 2 ^ 64)
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 17 ∨
      pc + 1 = pBigBase + 18) → (t.put r v lb).next.reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 16) ∨
      (pBigBase + 19 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 103)) →
      (t.put r v lb).next.reg 0 = 512)
    (h0t : (pBigBase + 104 ≤ pc + 1) → (t.put r v lb).next.reg 0 = 0)
    (h2 : (((pBigBase + 21 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 24) ∨
      (pBigBase + 28 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 31) ∨
      (pBigBase + 38 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 40) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 47) ∨
      (pBigBase + 51 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 54) ∨
      (pBigBase + 58 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 60) ∨
      (pBigBase + 64 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 66) ∨
      (pBigBase + 80 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 93 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 94))) →
      (t.put r v lb).next.reg 2 = 7)
    (h30 : (((pBigBase + 22 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 23) ∨
      (pBigBase + 29 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 30) ∨
      pc + 1 = pBigBase + 39 ∨
      (pBigBase + 45 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 52 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 53) ∨
      pc + 1 = pBigBase + 59 ∨ pc + 1 = pBigBase + 65 ∨
      (pBigBase + 81 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 83))) →
      (t.put r v lb).next.reg 3 = 0)
    (h31 : ((pc + 1 = pBigBase + 68 ∨ pc + 1 = pBigBase + 69 ∨
      pc + 1 = pBigBase + 70 ∨ pc + 1 = pBigBase + 72 ∨
      pc + 1 = pBigBase + 73 ∨ pc + 1 = pBigBase + 74) →
      (t.put r v lb).next.reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 102) →
      (t.put r v lb).next.reg 5 = 1) :
    PBigPcFacts (pc + 1)
      { (t.put r v lb).next with owed := some ⟨ins, vv, tc, cell, w, false⟩ } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hmsg, -, hcapall⟩ := ht
  refine ⟨?_, hcapLab, hmsgLab, hctl, ?_, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    ?_, ?_, ?_, ?_, ?_, hmsg, ?_, hcapall⟩
  · intro q hq
    show (if q = r then lb else t.lab q) = 0
    by_cases hqr : q = r
    · subst hqr
      rw [if_pos rfl]
      rcases hlb with h9 | h0
      · exact (hq h9).elim
      · exact h0
    · rw [if_neg hqr]
      exact hlab q hq
  · intro q hq
    show (if q = r then false else t.rel q) = false
    by_cases hqr : q = r
    · subst hqr
      rw [if_pos rfl]
    · rw [if_neg hqr]
      exact hrel q hq
  · intro _
    exact ⟨(t.cap 1).base, (t.cap 1).gen, (t.cap 1).write, handle_eta _, hcapall 1⟩
  · intro _
    exact ⟨(t.cap 1).base, (t.cap 1).gen, (t.cap 1).write, handle_eta _, hcapall 1⟩
  · intro _
    exact ⟨(t.cap 4).base, (t.cap 4).gen, (t.cap 4).write, handle_eta _, hcapall 4⟩
  · intro _
    exact ⟨(t.cap 2).base, (t.cap 2).gen, (t.cap 2).write, handle_eta _, hcapall 2⟩
  · intro _
    exact ⟨(t.cap 3).base, (t.cap 3).gen, (t.cap 3).write, handle_eta _, hcapall 3⟩
  · intro p hp
    have hp2 : p = ⟨ins, vv, tc, cell, w, false⟩ := (Option.some.inj hp).symm
    subst hp2
    exact hvv

/-- A release-flag write and advance keep the pc-indexed facts at the successor. -/
theorem pcFacts_putRel_next {pc r v lb : Nat} {t : TCtl} {ins : Instr}
    {vv : View} {tc : Touch} {cell w : Nat}
    (ht : PBigPcFacts pc t) (hlb : r = 9 ∨ lb = 0) (hr6 : r = 6) (hvv : vv.pc ≤ pc + 1)
    (hrel6 : (pBigBase + 84 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 86) →
      (t.putRel r v lb).next.rel 6 = true ∧ (t.putRel r v lb).next.reg 6 < 2 ^ 64)
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 17 ∨
      pc + 1 = pBigBase + 18) → (t.putRel r v lb).next.reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 16) ∨
      (pBigBase + 19 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 103)) →
      (t.putRel r v lb).next.reg 0 = 512)
    (h0t : (pBigBase + 104 ≤ pc + 1) → (t.putRel r v lb).next.reg 0 = 0)
    (h2 : (((pBigBase + 21 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 24) ∨
      (pBigBase + 28 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 31) ∨
      (pBigBase + 38 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 40) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 47) ∨
      (pBigBase + 51 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 54) ∨
      (pBigBase + 58 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 60) ∨
      (pBigBase + 64 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 66) ∨
      (pBigBase + 80 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 93 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 94))) →
      (t.putRel r v lb).next.reg 2 = 7)
    (h30 : (((pBigBase + 22 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 23) ∨
      (pBigBase + 29 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 30) ∨
      pc + 1 = pBigBase + 39 ∨
      (pBigBase + 45 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 52 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 53) ∨
      pc + 1 = pBigBase + 59 ∨ pc + 1 = pBigBase + 65 ∨
      (pBigBase + 81 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 83))) →
      (t.putRel r v lb).next.reg 3 = 0)
    (h31 : ((pc + 1 = pBigBase + 68 ∨ pc + 1 = pBigBase + 69 ∨
      pc + 1 = pBigBase + 70 ∨ pc + 1 = pBigBase + 72 ∨
      pc + 1 = pBigBase + 73 ∨ pc + 1 = pBigBase + 74) →
      (t.putRel r v lb).next.reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 102) →
      (t.putRel r v lb).next.reg 5 = 1) :
    PBigPcFacts (pc + 1)
      { (t.putRel r v lb).next with owed := some ⟨ins, vv, tc, cell, w, false⟩ } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hmsg, -, hcapall⟩ := ht
  refine ⟨?_, hcapLab, hmsgLab, hctl, ?_, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    ?_, ?_, ?_, ?_, ?_, hmsg, ?_, hcapall⟩
  · intro q hq
    show (if q = r then lb else t.lab q) = 0
    by_cases hqr : q = r
    · subst hqr
      rw [if_pos rfl]
      rcases hlb with h9 | h0
      · exact (hq h9).elim
      · exact h0
    · rw [if_neg hqr]
      exact hlab q hq
  · intro q hq
    show (if q = r then true else (if q = r then false else t.rel q)) = false
    by_cases hqr : q = r
    · exact (hq (hqr.trans hr6)).elim
    · rw [if_neg hqr, if_neg hqr]
      exact hrel q hq
  · intro _
    exact ⟨(t.cap 1).base, (t.cap 1).gen, (t.cap 1).write, handle_eta _, hcapall 1⟩
  · intro _
    exact ⟨(t.cap 1).base, (t.cap 1).gen, (t.cap 1).write, handle_eta _, hcapall 1⟩
  · intro _
    exact ⟨(t.cap 4).base, (t.cap 4).gen, (t.cap 4).write, handle_eta _, hcapall 4⟩
  · intro _
    exact ⟨(t.cap 2).base, (t.cap 2).gen, (t.cap 2).write, handle_eta _, hcapall 2⟩
  · intro _
    exact ⟨(t.cap 3).base, (t.cap 3).gen, (t.cap 3).write, handle_eta _, hcapall 3⟩
  · intro p hp
    have hp2 : p = ⟨ins, vv, tc, cell, w, false⟩ := (Option.some.inj hp).symm
    subst hp2
    exact hvv

/-- Advance alone keeps the pc-indexed facts at the successor address. -/
theorem pcFacts_next {pc : Nat} {t : TCtl} {ins : Instr}
    {vv : View} {tc : Touch} {cell w : Nat}
    (ht : PBigPcFacts pc t) (hvv : vv.pc ≤ pc + 1)
    (hrel6 : (pBigBase + 84 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 86) →
      t.next.rel 6 = true ∧ t.next.reg 6 < 2 ^ 64)
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 17 ∨
      pc + 1 = pBigBase + 18) → t.next.reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 16) ∨
      (pBigBase + 19 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 103)) →
      t.next.reg 0 = 512)
    (h0t : (pBigBase + 104 ≤ pc + 1) → t.next.reg 0 = 0)
    (h2 : (((pBigBase + 21 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 24) ∨
      (pBigBase + 28 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 31) ∨
      (pBigBase + 38 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 40) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 47) ∨
      (pBigBase + 51 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 54) ∨
      (pBigBase + 58 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 60) ∨
      (pBigBase + 64 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 66) ∨
      (pBigBase + 80 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 93 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 94))) →
      t.next.reg 2 = 7)
    (h30 : (((pBigBase + 22 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 23) ∨
      (pBigBase + 29 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 30) ∨
      pc + 1 = pBigBase + 39 ∨
      (pBigBase + 45 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 52 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 53) ∨
      pc + 1 = pBigBase + 59 ∨ pc + 1 = pBigBase + 65 ∨
      (pBigBase + 81 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 83))) →
      t.next.reg 3 = 0)
    (h31 : ((pc + 1 = pBigBase + 68 ∨ pc + 1 = pBigBase + 69 ∨
      pc + 1 = pBigBase + 70 ∨ pc + 1 = pBigBase + 72 ∨
      pc + 1 = pBigBase + 73 ∨ pc + 1 = pBigBase + 74) →
      t.next.reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 102) →
      t.next.reg 5 = 1) :
    PBigPcFacts (pc + 1)
      { t.next with owed := some ⟨ins, vv, tc, cell, w, false⟩ } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hmsg, -, hcapall⟩ := ht
  refine ⟨hlab, hcapLab, hmsgLab, hctl, hrel, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    ?_, ?_, ?_, ?_, ?_, hmsg, ?_, hcapall⟩
  · intro _
    exact ⟨(t.cap 1).base, (t.cap 1).gen, (t.cap 1).write, handle_eta _, hcapall 1⟩
  · intro _
    exact ⟨(t.cap 1).base, (t.cap 1).gen, (t.cap 1).write, handle_eta _, hcapall 1⟩
  · intro _
    exact ⟨(t.cap 4).base, (t.cap 4).gen, (t.cap 4).write, handle_eta _, hcapall 4⟩
  · intro _
    exact ⟨(t.cap 2).base, (t.cap 2).gen, (t.cap 2).write, handle_eta _, hcapall 2⟩
  · intro _
    exact ⟨(t.cap 3).base, (t.cap 3).gen, (t.cap 3).write, handle_eta _, hcapall 3⟩
  · intro p hp
    have hp2 : p = ⟨ins, vv, tc, cell, w, false⟩ := (Option.some.inj hp).symm
    subst hp2
    exact hvv

end Gabbro.Core.Goal.M1.BigB
