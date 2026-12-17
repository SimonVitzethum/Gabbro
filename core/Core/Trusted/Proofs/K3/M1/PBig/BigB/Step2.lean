module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Step

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The remaining successor shapes of `p_big` over machine B (assignment K3-BB1,
  step 1): an allocation (and its failure) with the written handle as a parameter,
  a page allocation with its status write `(1 <<< 64)`-labelled at the exempt
  register `9`, a domain switch clearing the control, a branch, a taken or untaken
  answer, and a waiting lock that stays at its address. The register-range
  hypotheses are discharged per segment as in `Step.lean`.
-/


/-- The successor control of an allocation of `p_big`: the handle register `k`
    receives `capv`, the other registers stand, and the address advances. -/
def allocSucc (t : TCtl) (k sz : Nat) (capv : Handle) (pc : Nat) : TCtl :=
  { t with
      cap := fun q => if q = k then capv else t.cap q,
      capLab := fun q => if q = k then joinLabel (t.lab sz) t.ctlLab else t.capLab q,
      pc := pc + 1 }

/-- The successor control of a page allocation of `p_big`: `allocSucc` with the
    status write to register `st` at label `1 <<< 64` joined with the open label. -/
def allocPSucc (t : TCtl) (k pg st pv : Nat) (capv : Handle) (pc : Nat) : TCtl :=
  (allocSucc t k pg capv pc).put st pv (joinLabel (1 <<< 64) t.ctlLab)

/-- An allocation and advance keep the pc-indexed facts at the successor address,
    for the handle `capv` the allocation writes (the created handle, or the empty
    handle when it fails). -/
theorem pcFacts_alloc_next {pc k sz : Nat} {capv : Handle} {t : TCtl} {pd : Pending}
    (ht : PBigPcFacts pc t) (hpcEq : pc = t.pc) (hjoin : joinLabel (t.lab sz) t.ctlLab = 0)
    (hcapv : capv.base < 2 ^ 64) (hp : pd.view.pc ≤ pc + 1)
    (hrel6 : (pBigBase + 84 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 86) →
      (allocSucc t k sz capv t.pc).rel 6 = true ∧
      (allocSucc t k sz capv t.pc).reg 6 < 2 ^ 64)
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 17 ∨
      pc + 1 = pBigBase + 18) →
      (allocSucc t k sz capv t.pc).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 16) ∨
      (pBigBase + 19 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 103)) →
      (allocSucc t k sz capv t.pc).reg 0 = 512)
    (h0t : (pBigBase + 104 ≤ pc + 1) →
      (allocSucc t k sz capv t.pc).reg 0 = 0)
    (h2 : (((pBigBase + 21 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 24) ∨
      (pBigBase + 28 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 31) ∨
      (pBigBase + 38 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 40) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 47) ∨
      (pBigBase + 51 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 54) ∨
      (pBigBase + 58 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 60) ∨
      (pBigBase + 64 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 66) ∨
      (pBigBase + 80 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 93 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 94))) →
      (allocSucc t k sz capv t.pc).reg 2 = 7)
    (h30 : (((pBigBase + 22 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 23) ∨
      (pBigBase + 29 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 30) ∨
      pc + 1 = pBigBase + 39 ∨
      (pBigBase + 45 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 52 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 53) ∨
      pc + 1 = pBigBase + 59 ∨ pc + 1 = pBigBase + 65 ∨
      (pBigBase + 81 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 83))) →
      (allocSucc t k sz capv t.pc).reg 3 = 0)
    (h31 : (pc + 1 = pBigBase + 68 ∨ pc + 1 = pBigBase + 69 ∨
      pc + 1 = pBigBase + 70 ∨ pc + 1 = pBigBase + 72 ∨
      pc + 1 = pBigBase + 73 ∨ pc + 1 = pBigBase + 74) →
      (allocSucc t k sz capv t.pc).reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 102) →
      (allocSucc t k sz capv t.pc).reg 5 = 1) :
    PBigPcFacts ({ allocSucc t k sz capv t.pc with owed := some pd } : TCtl).pc
      { allocSucc t k sz capv t.pc with owed := some pd } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, -, hcapall⟩ := ht
  subst hpcEq
  have hcapR : ∀ R : Nat, ∃ b g w,
      (allocSucc t k sz capv t.pc).cap R = ⟨b, g, w⟩ ∧ b < 2 ^ 64 := by
    intro R
    by_cases hRk : R = k
    · subst hRk
      refine ⟨capv.base, capv.gen, capv.write, ?_, hcapv⟩
      show (if R = R then capv else t.cap R) = ⟨capv.base, capv.gen, capv.write⟩
      rw [if_pos rfl]
    · refine ⟨(t.cap R).base, (t.cap R).gen, (t.cap R).write, ?_, hcapall R⟩
      show (if R = k then capv else t.cap R) =
        ⟨(t.cap R).base, (t.cap R).gen, (t.cap R).write⟩
      rw [if_neg hRk]
  refine ⟨hlab, ?_, hmsgLab, hctl, hrel, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    ?_, ?_, ?_, ?_, ?_, hmsg, ?_, ?_⟩
  · intro q
    show (if q = k then joinLabel (t.lab sz) t.ctlLab else t.capLab q) = 0
    by_cases hqk : q = k
    · subst hqk
      rw [if_pos rfl]
      exact hjoin
    · rw [if_neg hqk]
      exact hcapLab q
  · intro _
    exact hcapR 1
  · intro _
    exact hcapR 1
  · intro _
    exact hcapR 4
  · intro _
    exact hcapR 2
  · intro _
    exact hcapR 3
  · intro q hq
    have hq2 : q = pd := (Option.some.inj hq).symm
    subst hq2
    exact hp
  · intro q
    obtain ⟨b, g, w, hcap, hb⟩ := hcapR q
    show ((allocSucc t k sz capv t.pc).cap q).base < 2 ^ 64
    rw [hcap]
    exact hb

/-- A page allocation and advance keep the pc-indexed facts at the successor:
    the status write goes to the exempt register `9` with its `1 <<< 64` label. -/
theorem pcFacts_allocP_next {pc k pg st pv : Nat} {capv : Handle} {t : TCtl} {pd : Pending}
    (ht : PBigPcFacts pc t) (hpcEq : pc = t.pc) (hst : st = 9)
    (hjoin : joinLabel (t.lab pg) t.ctlLab = 0)
    (hcapv : capv.base < 2 ^ 64) (hp : pd.view.pc ≤ pc + 1)
    (hrel6 : (pBigBase + 84 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 86) →
      (allocPSucc t k pg st pv capv t.pc).rel 6 = true ∧
      (allocPSucc t k pg st pv capv t.pc).reg 6 < 2 ^ 64)
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 17 ∨
      pc + 1 = pBigBase + 18) →
      (allocPSucc t k pg st pv capv t.pc).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 16) ∨
      (pBigBase + 19 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 103)) →
      (allocPSucc t k pg st pv capv t.pc).reg 0 = 512)
    (h0t : (pBigBase + 104 ≤ pc + 1) →
      (allocPSucc t k pg st pv capv t.pc).reg 0 = 0)
    (h2 : (((pBigBase + 21 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 24) ∨
      (pBigBase + 28 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 31) ∨
      (pBigBase + 38 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 40) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 47) ∨
      (pBigBase + 51 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 54) ∨
      (pBigBase + 58 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 60) ∨
      (pBigBase + 64 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 66) ∨
      (pBigBase + 80 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 93 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 94))) →
      (allocPSucc t k pg st pv capv t.pc).reg 2 = 7)
    (h30 : (((pBigBase + 22 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 23) ∨
      (pBigBase + 29 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 30) ∨
      pc + 1 = pBigBase + 39 ∨
      (pBigBase + 45 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 52 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 53) ∨
      pc + 1 = pBigBase + 59 ∨ pc + 1 = pBigBase + 65 ∨
      (pBigBase + 81 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 83))) →
      (allocPSucc t k pg st pv capv t.pc).reg 3 = 0)
    (h31 : (pc + 1 = pBigBase + 68 ∨ pc + 1 = pBigBase + 69 ∨
      pc + 1 = pBigBase + 70 ∨ pc + 1 = pBigBase + 72 ∨
      pc + 1 = pBigBase + 73 ∨ pc + 1 = pBigBase + 74) →
      (allocPSucc t k pg st pv capv t.pc).reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 102) →
      (allocPSucc t k pg st pv capv t.pc).reg 5 = 1) :
    PBigPcFacts ({ allocPSucc t k pg st pv capv t.pc with owed := some pd } : TCtl).pc
      { allocPSucc t k pg st pv capv t.pc with
        owed := some pd } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, -, hcapall⟩ := ht
  subst hpcEq
  have hcapR : ∀ R : Nat, ∃ b g w,
      (allocPSucc t k pg st pv capv t.pc).cap R =
        ⟨b, g, w⟩ ∧ b < 2 ^ 64 := by
    intro R
    by_cases hRk : R = k
    · subst hRk
      refine ⟨capv.base, capv.gen, capv.write, ?_, hcapv⟩
      show (if R = R then capv else t.cap R) = ⟨capv.base, capv.gen, capv.write⟩
      rw [if_pos rfl]
    · refine ⟨(t.cap R).base, (t.cap R).gen, (t.cap R).write, ?_, hcapall R⟩
      show (if R = k then capv else t.cap R) =
        ⟨(t.cap R).base, (t.cap R).gen, (t.cap R).write⟩
      rw [if_neg hRk]
  refine ⟨?_, ?_, hmsgLab, hctl, ?_, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    ?_, ?_, ?_, ?_, ?_, hmsg, ?_, ?_⟩
  · intro q hq
    show (if q = st then joinLabel (1 <<< 64) t.ctlLab else t.lab q) = 0
    by_cases hqs : q = st
    · exact (hq (hqs.trans hst)).elim
    · rw [if_neg hqs]
      exact hlab q hq
  · intro q
    show (if q = k then joinLabel (t.lab pg) t.ctlLab else t.capLab q) = 0
    by_cases hqk : q = k
    · subst hqk
      rw [if_pos rfl]
      exact hjoin
    · rw [if_neg hqk]
      exact hcapLab q
  · intro q hq
    show (if q = st then false else t.rel q) = false
    by_cases hqs : q = st
    · subst hqs
      rw [if_pos rfl]
    · rw [if_neg hqs]
      exact hrel q hq
  · intro _
    exact hcapR 1
  · intro _
    exact hcapR 1
  · intro _
    exact hcapR 4
  · intro _
    exact hcapR 2
  · intro _
    exact hcapR 3
  · intro q hq
    have hq2 : q = pd := (Option.some.inj hq).symm
    subst hq2
    exact hp
  · intro q
    obtain ⟨b, g, w, hcap, hb⟩ := hcapR q
    show ((allocPSucc t k pg st pv capv t.pc).cap q).base < 2 ^ 64
    rw [hcap]
    exact hb

/-- A domain switch past address `103` and advance keeps the pc-indexed facts:
    the cleared control is empty and every range clause is vacuous or reads `0`. -/
theorem pcFacts_cleared {pc : Nat} {t : TCtl} {pd : Pending}
    (hpc : pBigBase + 103 ≤ pc) (hpcEq : pc = t.pc) (hp : pd.view.pc ≤ pc + 1) :
    PBigPcFacts ({ t.cleared with owed := some pd } : TCtl).pc
      { t.cleared with owed := some pd } := by
  subst hpcEq
  have hsuccpc : ({ t.cleared with owed := some pd } : TCtl).pc = t.pc + 1 := rfl
  refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, ?_, fun _ _ => rfl,
    fun h => absurd h (by omega), fun _ => rfl, fun h => absurd h (by omega),
    fun _ => rfl, fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega), ?_, ?_, fun _ => show (0 : Nat) < 2 ^ 64 from pow_pos (by omega) 64⟩
  · intro e he
    change e ∈ ([] : List (Nat × Nat)) at he
    cases he
  · intro m hm
    have h0 : ({ t.cleared with owed := some pd }).msg 1 =
        none := rfl
    rw [h0] at hm
    cases hm
  · intro q hq
    have hq2 : q = pd := (Option.some.inj hq).symm
    subst hq2
    exact hp

/-- A waiting lock stays at its address and keeps the pc-indexed facts there. -/
theorem pcFacts_stay {t : TCtl} {pd : Pending}
    (ht : PBigPcFacts t.pc t) (hp : pd.view.pc ≤ t.pc) :
    PBigPcFacts ({ t with owed := some pd } : TCtl).pc { t with owed := some pd } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    hc1a, hc1b, hc4, hc2, hc3, hmsg, -, hcapall⟩ := ht
  refine ⟨hlab, hcapLab, hmsgLab, hctl, hrel, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    hc1a, hc1b, hc4, hc2, hc3, hmsg, ?_, hcapall⟩
  intro q hq
  have hq2 : q = pd := (Option.some.inj hq).symm
  subst hq2
  exact hp

end Gabbro.Core.Goal.M1.BigB
