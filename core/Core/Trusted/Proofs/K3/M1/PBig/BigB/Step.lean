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
theorem pcFacts_put_next {pc r v lb : Nat} {t : TCtl} {pd : Pending}
    (ht : PBigPcFacts pc t) (hpcEq : pc = t.pc) (hlb : r = 9 ∨ lb = 0) (hp : pd.view.pc ≤ pc + 1)
    (hrel6 : ((pBigBase + 119 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 121) →
      (t.put r v lb).next.rel 6 = true ∧ (t.put r v lb).next.reg 6 < 2 ^ 64) ∧
      (pc + 1 ≤ pBigBase + 123 → (t.put r v lb).next.reg 6 < 2 ^ 64))
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 28 ∨
      pc + 1 = pBigBase + 29) → (t.put r v lb).next.reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 27) ∨
      (pBigBase + 30 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 141)) →
      (t.put r v lb).next.reg 0 = 512)
    (h0t : (pBigBase + 142 ≤ pc + 1) → (t.put r v lb).next.reg 0 = 0)
    (h2 : (((pBigBase + 34 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 37) ∨
      (pBigBase + 43 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 57 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 59) ∨
      (pBigBase + 65 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 68) ∨
      (pBigBase + 74 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 77) ∨
      (pBigBase + 83 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 91 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 93) ∨
      (pBigBase + 115 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 120) ∨
      (pBigBase + 132 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 133))) →
      (t.put r v lb).next.reg 2 = 7)
    (h30 : (((pBigBase + 35 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 36) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 45) ∨
      pc + 1 = pBigBase + 58 ∨ (pBigBase + 66 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 67) ∨
      (pBigBase + 75 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 76) ∨ pc + 1 = pBigBase + 84 ∨
      pc + 1 = pBigBase + 92 ∨ (pBigBase + 116 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 118))) →
      (t.put r v lb).next.reg 3 = 0)
    (h31 : (pc + 1 = pBigBase + 95 ∨ pc + 1 = pBigBase + 96 ∨
      pc + 1 = pBigBase + 97 ∨ pc + 1 = pBigBase + 98 ∨ pc + 1 = pBigBase + 99 ∨
      pc + 1 = pBigBase + 101 ∨ pc + 1 = pBigBase + 102 ∨ pc + 1 = pBigBase + 103 ∨
      pc + 1 = pBigBase + 104 ∨ pc + 1 = pBigBase + 105) →
      (t.put r v lb).next.reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 2 ∨
      pc + 1 = pBigBase + 3 ∨ pc + 1 = pBigBase + 140) →
      (t.put r v lb).next.reg 5 = 1) :
    PBigPcFacts ({ (t.put r v lb).next with owed := some pd } : TCtl).pc
      { (t.put r v lb).next with owed := some pd } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, -, hcapall⟩ := ht
  subst hpcEq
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
  · intro q hq
    have hq2 : q = pd := (Option.some.inj hq).symm
    subst hq2
    exact hp

/-- A release-flag write and advance keep the pc-indexed facts at the successor. -/
theorem pcFacts_putRel_next {pc r v lb : Nat} {t : TCtl} {pd : Pending}
    (ht : PBigPcFacts pc t) (hpcEq : pc = t.pc) (hlb : r = 9 ∨ lb = 0) (hr6 : r = 6) (hp : pd.view.pc ≤ pc + 1)
    (hrel6 : ((pBigBase + 119 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 121) →
      (t.putRel r v lb).next.rel 6 = true ∧ (t.putRel r v lb).next.reg 6 < 2 ^ 64) ∧
      (pc + 1 ≤ pBigBase + 123 → (t.putRel r v lb).next.reg 6 < 2 ^ 64))
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 28 ∨
      pc + 1 = pBigBase + 29) → (t.putRel r v lb).next.reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 27) ∨
      (pBigBase + 30 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 141)) →
      (t.putRel r v lb).next.reg 0 = 512)
    (h0t : (pBigBase + 142 ≤ pc + 1) → (t.putRel r v lb).next.reg 0 = 0)
    (h2 : (((pBigBase + 34 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 37) ∨
      (pBigBase + 43 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 57 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 59) ∨
      (pBigBase + 65 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 68) ∨
      (pBigBase + 74 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 77) ∨
      (pBigBase + 83 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 91 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 93) ∨
      (pBigBase + 115 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 120) ∨
      (pBigBase + 132 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 133))) →
      (t.putRel r v lb).next.reg 2 = 7)
    (h30 : (((pBigBase + 35 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 36) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 45) ∨
      pc + 1 = pBigBase + 58 ∨ (pBigBase + 66 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 67) ∨
      (pBigBase + 75 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 76) ∨ pc + 1 = pBigBase + 84 ∨
      pc + 1 = pBigBase + 92 ∨ (pBigBase + 116 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 118))) →
      (t.putRel r v lb).next.reg 3 = 0)
    (h31 : (pc + 1 = pBigBase + 95 ∨ pc + 1 = pBigBase + 96 ∨
      pc + 1 = pBigBase + 97 ∨ pc + 1 = pBigBase + 98 ∨ pc + 1 = pBigBase + 99 ∨
      pc + 1 = pBigBase + 101 ∨ pc + 1 = pBigBase + 102 ∨ pc + 1 = pBigBase + 103 ∨
      pc + 1 = pBigBase + 104 ∨ pc + 1 = pBigBase + 105) →
      (t.putRel r v lb).next.reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 2 ∨
      pc + 1 = pBigBase + 3 ∨ pc + 1 = pBigBase + 140) →
      (t.putRel r v lb).next.reg 5 = 1) :
    PBigPcFacts ({ (t.putRel r v lb).next with owed := some pd } : TCtl).pc
      { (t.putRel r v lb).next with owed := some pd } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, -, hcapall⟩ := ht
  subst hpcEq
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
    show (if q = r then true else t.rel q) = false
    by_cases hqr : q = r
    · exact (hq (hqr.trans hr6)).elim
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
  · intro q hq
    have hq2 : q = pd := (Option.some.inj hq).symm
    subst hq2
    exact hp

/-- Advance alone keeps the pc-indexed facts at the successor address. -/
theorem pcFacts_next {pc : Nat} {t : TCtl} {pd : Pending}
    (ht : PBigPcFacts pc t) (hpcEq : pc = t.pc) (hp : pd.view.pc ≤ pc + 1)
    (hrel6 : ((pBigBase + 119 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 121) →
      t.next.rel 6 = true ∧ t.next.reg 6 < 2 ^ 64) ∧
      (pc + 1 ≤ pBigBase + 123 → t.next.reg 6 < 2 ^ 64))
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 28 ∨
      pc + 1 = pBigBase + 29) → t.next.reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 27) ∨
      (pBigBase + 30 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 141)) →
      t.next.reg 0 = 512)
    (h0t : (pBigBase + 142 ≤ pc + 1) → t.next.reg 0 = 0)
    (h2 : (((pBigBase + 34 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 37) ∨
      (pBigBase + 43 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 57 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 59) ∨
      (pBigBase + 65 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 68) ∨
      (pBigBase + 74 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 77) ∨
      (pBigBase + 83 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 91 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 93) ∨
      (pBigBase + 115 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 120) ∨
      (pBigBase + 132 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 133))) →
      t.next.reg 2 = 7)
    (h30 : (((pBigBase + 35 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 36) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 45) ∨
      pc + 1 = pBigBase + 58 ∨ (pBigBase + 66 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 67) ∨
      (pBigBase + 75 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 76) ∨ pc + 1 = pBigBase + 84 ∨
      pc + 1 = pBigBase + 92 ∨ (pBigBase + 116 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 118))) →
      t.next.reg 3 = 0)
    (h31 : (pc + 1 = pBigBase + 95 ∨ pc + 1 = pBigBase + 96 ∨
      pc + 1 = pBigBase + 97 ∨ pc + 1 = pBigBase + 98 ∨ pc + 1 = pBigBase + 99 ∨
      pc + 1 = pBigBase + 101 ∨ pc + 1 = pBigBase + 102 ∨ pc + 1 = pBigBase + 103 ∨
      pc + 1 = pBigBase + 104 ∨ pc + 1 = pBigBase + 105) →
      t.next.reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 2 ∨
      pc + 1 = pBigBase + 3 ∨ pc + 1 = pBigBase + 140) →
      t.next.reg 5 = 1) :
    PBigPcFacts ({ t.next with owed := some pd } : TCtl).pc
      { t.next with owed := some pd } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, -, hcapall⟩ := ht
  subst hpcEq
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
  · intro q hq
    have hq2 : q = pd := (Option.some.inj hq).symm
    subst hq2
    exact hp

/-- A jump keeps the pc-indexed facts at the jump target: only the address changes. -/
theorem pcFacts_jump_next {k : Nat} {t : TCtl} {pd : Pending}
    (ht : PBigPcFacts t.pc t) (hp : pd.view.pc ≤ k)
    (hrel6 : ((pBigBase + 119 ≤ k ∧ k ≤ pBigBase + 121) →
      ({ t with pc := k } : TCtl).rel 6 = true ∧ ({ t with pc := k } : TCtl).reg 6 < 2 ^ 64) ∧
      (k ≤ pBigBase + 123 → ({ t with pc := k } : TCtl).reg 6 < 2 ^ 64))
    (h0z : (k ≤ pBigBase + 4 ∨ k = pBigBase + 28 ∨ k = pBigBase + 29) →
      ({ t with pc := k } : TCtl).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ k ∧ k ≤ pBigBase + 27) ∨
      (pBigBase + 30 ≤ k ∧ k ≤ pBigBase + 141)) → ({ t with pc := k } : TCtl).reg 0 = 512)
    (h0t : (pBigBase + 142 ≤ k) → ({ t with pc := k } : TCtl).reg 0 = 0)
    (h2 : (((pBigBase + 34 ≤ k ∧ k ≤ pBigBase + 37) ∨
      (pBigBase + 43 ≤ k ∧ k ≤ pBigBase + 46) ∨
      (pBigBase + 57 ≤ k ∧ k ≤ pBigBase + 59) ∨
      (pBigBase + 65 ≤ k ∧ k ≤ pBigBase + 68) ∨
      (pBigBase + 74 ≤ k ∧ k ≤ pBigBase + 77) ∨
      (pBigBase + 83 ≤ k ∧ k ≤ pBigBase + 85) ∨
      (pBigBase + 91 ≤ k ∧ k ≤ pBigBase + 93) ∨
      (pBigBase + 115 ≤ k ∧ k ≤ pBigBase + 120) ∨
      (pBigBase + 132 ≤ k ∧ k ≤ pBigBase + 133))) →
      ({ t with pc := k } : TCtl).reg 2 = 7)
    (h30 : (((pBigBase + 35 ≤ k ∧ k ≤ pBigBase + 36) ∨
      (pBigBase + 44 ≤ k ∧ k ≤ pBigBase + 45) ∨
      k = pBigBase + 58 ∨ (pBigBase + 66 ≤ k ∧ k ≤ pBigBase + 67) ∨
      (pBigBase + 75 ≤ k ∧ k ≤ pBigBase + 76) ∨ k = pBigBase + 84 ∨
      k = pBigBase + 92 ∨ (pBigBase + 116 ≤ k ∧ k ≤ pBigBase + 118))) →
      ({ t with pc := k } : TCtl).reg 3 = 0)
    (h31 : (k = pBigBase + 95 ∨ k = pBigBase + 96 ∨ k = pBigBase + 97 ∨
      k = pBigBase + 98 ∨ k = pBigBase + 99 ∨ k = pBigBase + 101 ∨
      k = pBigBase + 102 ∨ k = pBigBase + 103 ∨ k = pBigBase + 104 ∨
      k = pBigBase + 105) → ({ t with pc := k } : TCtl).reg 3 = 1)
    (h5 : (k = pBigBase + 1 ∨ k = pBigBase + 2 ∨ k = pBigBase + 3 ∨
      k = pBigBase + 140) → ({ t with pc := k } : TCtl).reg 5 = 1) :
    PBigPcFacts ({ { t with pc := k } with owed := some pd } : TCtl).pc
      { { t with pc := k } with owed := some pd } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, -, hcapall⟩ := ht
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
  · intro q hq
    have hq2 : q = pd := (Option.some.inj hq).symm
    subst hq2
    exact hp

end Gabbro.Core.Goal.M1.BigB
