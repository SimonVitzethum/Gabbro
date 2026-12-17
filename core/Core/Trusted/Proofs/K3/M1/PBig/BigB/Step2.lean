module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Step

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The remaining successor shapes of `p_big` over machine B (assignment K3-BB1,
  step 1): a reporting allocation (and its failure) with the written handle and
  status value as parameters and the memory shape `shp` (`x.shapeAt i` at the
  allocation) joined into the handle and status labels, a page allocation with
  its status write at register `9`, a jump-shaped advance, a domain switch
  clearing the control, a waiting lock that stays at its address. The
  register-range hypotheses are discharged per segment as in `Step.lean`.
-/

/-- The successor control of an allocation of `p_big`: the handle register `k`
    receives `capv` at the label of the size joined with the open control and
    the memory shape, the other registers stand, and the address advances. -/
def allocSucc (t : TCtl) (k sz : Nat) (capv : Handle) (pc shp : Nat) : TCtl :=
  { t with
      cap := fun q => if q = k then capv else t.cap q,
      capLab := fun q => if q = k then joinLabel (joinLabel (t.lab sz) t.ctlLab) shp
        else t.capLab q,
      pc := pc + 1 }

/-- The successor control of a reporting allocation of `p_big`: `allocSucc` with
    the status write `pv` to register `st` at the joined label. -/
def allocSSucc (t : TCtl) (k st sz pv : Nat) (capv : Handle) (pc shp : Nat) : TCtl :=
  (allocSucc t k sz capv pc shp).put st pv (joinLabel (joinLabel (t.lab sz) t.ctlLab) shp)

/-- The successor control of a page allocation of `p_big`: `allocSucc` with the
    status write to register `st` at the joined label. -/
def allocPSucc (t : TCtl) (k pg st pv : Nat) (capv : Handle) (pc shp : Nat) : TCtl :=
  (allocSucc t k pg capv pc shp).put st pv (joinLabel (joinLabel (t.lab pg) t.ctlLab) shp)

/-- An allocation and advance keep the pc-indexed facts at the successor address,
    for the handle `capv` the allocation writes (the created handle, or the empty
    handle when it fails). -/
theorem pcFacts_alloc_next {pc k sz shp : Nat} {capv : Handle} {t : TCtl} {pd : Pending}
    (ht : PBigPcFacts pc t) (hpcEq : pc = t.pc)
    (hjoin : joinLabel (joinLabel (t.lab sz) t.ctlLab) shp = 0)
    (hcapv : capv.base < 2 ^ 64) (hp : pd.view.pc ≤ pc + 1)
    (hrel6 : ((pBigBase + 119 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 121) →
      (allocSucc t k sz capv t.pc shp).rel 6 = true ∧
      (allocSucc t k sz capv t.pc shp).reg 6 < 2 ^ 64) ∧
      (pc + 1 ≤ pBigBase + 123 → (allocSucc t k sz capv t.pc shp).reg 6 < 2 ^ 64))
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 28 ∨
      pc + 1 = pBigBase + 29) →
      (allocSucc t k sz capv t.pc shp).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 27) ∨
      (pBigBase + 30 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 141)) →
      (allocSucc t k sz capv t.pc shp).reg 0 = 512)
    (h0t : (pBigBase + 142 ≤ pc + 1) →
      (allocSucc t k sz capv t.pc shp).reg 0 = 0)
    (h2 : (((pBigBase + 34 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 37) ∨
      (pBigBase + 43 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 57 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 59) ∨
      (pBigBase + 65 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 68) ∨
      (pBigBase + 74 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 77) ∨
      (pBigBase + 83 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 91 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 93) ∨
      (pBigBase + 115 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 120) ∨
      (pBigBase + 132 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 133))) →
      (allocSucc t k sz capv t.pc shp).reg 2 = 7)
    (h30 : (((pBigBase + 35 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 36) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 45) ∨
      pc + 1 = pBigBase + 58 ∨ (pBigBase + 66 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 67) ∨
      (pBigBase + 75 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 76) ∨ pc + 1 = pBigBase + 84 ∨
      pc + 1 = pBigBase + 92 ∨ (pBigBase + 116 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 118))) →
      (allocSucc t k sz capv t.pc shp).reg 3 = 0)
    (h31 : (pc + 1 = pBigBase + 95 ∨ pc + 1 = pBigBase + 96 ∨
      pc + 1 = pBigBase + 97 ∨ pc + 1 = pBigBase + 98 ∨ pc + 1 = pBigBase + 99 ∨
      pc + 1 = pBigBase + 101 ∨ pc + 1 = pBigBase + 102 ∨ pc + 1 = pBigBase + 103 ∨
      pc + 1 = pBigBase + 104 ∨ pc + 1 = pBigBase + 105) →
      (allocSucc t k sz capv t.pc shp).reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 2 ∨
      pc + 1 = pBigBase + 3 ∨ pc + 1 = pBigBase + 140) →
      (allocSucc t k sz capv t.pc shp).reg 5 = 1) :
    PBigPcFacts ({ allocSucc t k sz capv t.pc shp with owed := some pd } : TCtl).pc
      { allocSucc t k sz capv t.pc shp with owed := some pd } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, -, hcapall⟩ := ht
  subst hpcEq
  have hcapR : ∀ R : Nat, ∃ b g w,
      (allocSucc t k sz capv t.pc shp).cap R = ⟨b, g, w⟩ ∧ b < 2 ^ 64 := by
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
    show (if q = k then joinLabel (joinLabel (t.lab sz) t.ctlLab) shp else t.capLab q) = 0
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
    show ((allocSucc t k sz capv t.pc shp).cap q).base < 2 ^ 64
    rw [hcap]
    exact hb

/-- A reporting allocation and advance keep the pc-indexed facts at the successor:
    the status write goes to register `st` at the joined label. -/
theorem pcFacts_allocS_next {pc k st sz pv shp : Nat} {capv : Handle} {t : TCtl} {pd : Pending}
    (ht : PBigPcFacts pc t) (hpcEq : pc = t.pc)
    (hjoin : joinLabel (joinLabel (t.lab sz) t.ctlLab) shp = 0)
    (hcapv : capv.base < 2 ^ 64) (hp : pd.view.pc ≤ pc + 1)
    (hrel6 : ((pBigBase + 119 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 121) →
      (allocSSucc t k st sz pv capv t.pc shp).rel 6 = true ∧
      (allocSSucc t k st sz pv capv t.pc shp).reg 6 < 2 ^ 64) ∧
      (pc + 1 ≤ pBigBase + 123 → (allocSSucc t k st sz pv capv t.pc shp).reg 6 < 2 ^ 64))
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 28 ∨
      pc + 1 = pBigBase + 29) →
      (allocSSucc t k st sz pv capv t.pc shp).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 27) ∨
      (pBigBase + 30 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 141)) →
      (allocSSucc t k st sz pv capv t.pc shp).reg 0 = 512)
    (h0t : (pBigBase + 142 ≤ pc + 1) →
      (allocSSucc t k st sz pv capv t.pc shp).reg 0 = 0)
    (h2 : (((pBigBase + 34 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 37) ∨
      (pBigBase + 43 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 57 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 59) ∨
      (pBigBase + 65 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 68) ∨
      (pBigBase + 74 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 77) ∨
      (pBigBase + 83 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 91 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 93) ∨
      (pBigBase + 115 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 120) ∨
      (pBigBase + 132 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 133))) →
      (allocSSucc t k st sz pv capv t.pc shp).reg 2 = 7)
    (h30 : (((pBigBase + 35 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 36) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 45) ∨
      pc + 1 = pBigBase + 58 ∨ (pBigBase + 66 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 67) ∨
      (pBigBase + 75 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 76) ∨ pc + 1 = pBigBase + 84 ∨
      pc + 1 = pBigBase + 92 ∨ (pBigBase + 116 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 118))) →
      (allocSSucc t k st sz pv capv t.pc shp).reg 3 = 0)
    (h31 : (pc + 1 = pBigBase + 95 ∨ pc + 1 = pBigBase + 96 ∨
      pc + 1 = pBigBase + 97 ∨ pc + 1 = pBigBase + 98 ∨ pc + 1 = pBigBase + 99 ∨
      pc + 1 = pBigBase + 101 ∨ pc + 1 = pBigBase + 102 ∨ pc + 1 = pBigBase + 103 ∨
      pc + 1 = pBigBase + 104 ∨ pc + 1 = pBigBase + 105) →
      (allocSSucc t k st sz pv capv t.pc shp).reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 2 ∨
      pc + 1 = pBigBase + 3 ∨ pc + 1 = pBigBase + 140) →
      (allocSSucc t k st sz pv capv t.pc shp).reg 5 = 1) :
    PBigPcFacts ({ allocSSucc t k st sz pv capv t.pc shp with owed := some pd } : TCtl).pc
      { allocSSucc t k st sz pv capv t.pc shp with owed := some pd } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, -, hcapall⟩ := ht
  subst hpcEq
  have hcapR : ∀ R : Nat, ∃ b g w,
      (allocSSucc t k st sz pv capv t.pc shp).cap R =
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
  · intro q
    show (if q = st then joinLabel (joinLabel (t.lab sz) t.ctlLab) shp else t.lab q) = 0
    by_cases hqs : q = st
    · subst hqs
      rw [if_pos rfl]
      exact hjoin
    · rw [if_neg hqs]
      exact hlab q
  · intro q
    show (if q = k then joinLabel (joinLabel (t.lab sz) t.ctlLab) shp else t.capLab q) = 0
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
    show ((allocSSucc t k st sz pv capv t.pc shp).cap q).base < 2 ^ 64
    rw [hcap]
    exact hb

/-- A page allocation and advance keep the pc-indexed facts at the successor:
    the status write goes to the exempt register `9`. -/
theorem pcFacts_allocP_next {pc k pg st pv shp : Nat} {capv : Handle} {t : TCtl} {pd : Pending}
    (ht : PBigPcFacts pc t) (hpcEq : pc = t.pc) (hst : st = 9)
    (hjoin : joinLabel (joinLabel (t.lab pg) t.ctlLab) shp = 0)
    (hcapv : capv.base < 2 ^ 64) (hp : pd.view.pc ≤ pc + 1)
    (hrel6 : ((pBigBase + 119 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 121) →
      (allocPSucc t k pg st pv capv t.pc shp).rel 6 = true ∧
      (allocPSucc t k pg st pv capv t.pc shp).reg 6 < 2 ^ 64) ∧
      (pc + 1 ≤ pBigBase + 123 → (allocPSucc t k pg st pv capv t.pc shp).reg 6 < 2 ^ 64))
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 28 ∨
      pc + 1 = pBigBase + 29) →
      (allocPSucc t k pg st pv capv t.pc shp).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 27) ∨
      (pBigBase + 30 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 141)) →
      (allocPSucc t k pg st pv capv t.pc shp).reg 0 = 512)
    (h0t : (pBigBase + 142 ≤ pc + 1) →
      (allocPSucc t k pg st pv capv t.pc shp).reg 0 = 0)
    (h2 : (((pBigBase + 34 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 37) ∨
      (pBigBase + 43 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 57 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 59) ∨
      (pBigBase + 65 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 68) ∨
      (pBigBase + 74 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 77) ∨
      (pBigBase + 83 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 91 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 93) ∨
      (pBigBase + 115 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 120) ∨
      (pBigBase + 132 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 133))) →
      (allocPSucc t k pg st pv capv t.pc shp).reg 2 = 7)
    (h30 : (((pBigBase + 35 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 36) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 45) ∨
      pc + 1 = pBigBase + 58 ∨ (pBigBase + 66 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 67) ∨
      (pBigBase + 75 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 76) ∨ pc + 1 = pBigBase + 84 ∨
      pc + 1 = pBigBase + 92 ∨ (pBigBase + 116 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 118))) →
      (allocPSucc t k pg st pv capv t.pc shp).reg 3 = 0)
    (h31 : (pc + 1 = pBigBase + 95 ∨ pc + 1 = pBigBase + 96 ∨
      pc + 1 = pBigBase + 97 ∨ pc + 1 = pBigBase + 98 ∨ pc + 1 = pBigBase + 99 ∨
      pc + 1 = pBigBase + 101 ∨ pc + 1 = pBigBase + 102 ∨ pc + 1 = pBigBase + 103 ∨
      pc + 1 = pBigBase + 104 ∨ pc + 1 = pBigBase + 105) →
      (allocPSucc t k pg st pv capv t.pc shp).reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 2 ∨
      pc + 1 = pBigBase + 3 ∨ pc + 1 = pBigBase + 140) →
      (allocPSucc t k pg st pv capv t.pc shp).reg 5 = 1) :
    PBigPcFacts ({ allocPSucc t k pg st pv capv t.pc shp with owed := some pd } : TCtl).pc
      { allocPSucc t k pg st pv capv t.pc shp with
        owed := some pd } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, -, hcapall⟩ := ht
  subst hpcEq
  have hcapR : ∀ R : Nat, ∃ b g w,
      (allocPSucc t k pg st pv capv t.pc shp).cap R =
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
  · intro q
    show (if q = st then joinLabel (joinLabel (t.lab pg) t.ctlLab) shp else t.lab q) = 0
    by_cases hqs : q = st
    · subst hqs
      rw [if_pos rfl]
      exact hjoin
    · rw [if_neg hqs]
      exact hlab q
  · intro q
    show (if q = k then joinLabel (joinLabel (t.lab pg) t.ctlLab) shp else t.capLab q) = 0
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
    show ((allocPSucc t k pg st pv capv t.pc shp).cap q).base < 2 ^ 64
    rw [hcap]
    exact hb

/-- A domain switch past address `141` and advance keeps the pc-indexed facts:
    the cleared control is empty and every range clause is vacuous or reads `0`. -/
theorem pcFacts_cleared {pc : Nat} {t : TCtl} {pd : Pending}
    (hpc : pBigBase + 141 ≤ pc) (hpcEq : pc = t.pc) (hp : pd.view.pc ≤ pc + 1) :
    PBigPcFacts ({ t.cleared with owed := some pd } : TCtl).pc
      { t.cleared with owed := some pd } := by
  subst hpcEq
  have hsuccpc : ({ t.cleared with owed := some pd } : TCtl).pc = t.pc + 1 := rfl
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, fun _ _ => rfl,
    ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩,
    fun h => absurd h (by omega), fun h => absurd h (by omega),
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
