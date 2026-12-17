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

/-- An allocation and advance keep the pc-indexed facts at the successor address,
    for the handle `capv` the allocation writes (the created handle, or the empty
    handle when it fails). -/
theorem pcFacts_alloc_next {pc k sz : Nat} {capv : Handle} {t : TCtl} {ins : Instr}
    {vv : View} {tc : Touch} {cell w : Nat}
    (ht : PBigPcFacts pc t) (hjoin : joinLabel (t.lab sz) t.ctlLab = 0)
    (hcapv : capv.base < 2 ^ 64) (hvv : vv.pc ≤ pc + 1)
    (hrel6 : (pBigBase + 84 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 86) →
      ({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab sz) t.ctlLab else t.capLab q,
        pc := pc + 1 } : TCtl).rel 6 = true ∧
      ({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab sz) t.ctlLab else t.capLab q,
        pc := pc + 1 } : TCtl).reg 6 < 2 ^ 64)
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 17 ∨
      pc + 1 = pBigBase + 18) →
      ({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab sz) t.ctlLab else t.capLab q,
        pc := pc + 1 } : TCtl).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 16) ∨
      (pBigBase + 19 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 103)) →
      ({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab sz) t.ctlLab else t.capLab q,
        pc := pc + 1 } : TCtl).reg 0 = 512)
    (h0t : (pBigBase + 104 ≤ pc + 1) →
      ({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab sz) t.ctlLab else t.capLab q,
        pc := pc + 1 } : TCtl).reg 0 = 0)
    (h2 : (((pBigBase + 21 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 24) ∨
      (pBigBase + 28 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 31) ∨
      (pBigBase + 38 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 40) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 47) ∨
      (pBigBase + 51 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 54) ∨
      (pBigBase + 58 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 60) ∨
      (pBigBase + 64 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 66) ∨
      (pBigBase + 80 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 93 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 94))) →
      ({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab sz) t.ctlLab else t.capLab q,
        pc := pc + 1 } : TCtl).reg 2 = 7)
    (h30 : (((pBigBase + 22 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 23) ∨
      (pBigBase + 29 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 30) ∨
      pc + 1 = pBigBase + 39 ∨
      (pBigBase + 45 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 52 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 53) ∨
      pc + 1 = pBigBase + 59 ∨ pc + 1 = pBigBase + 65 ∨
      (pBigBase + 81 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 83))) →
      ({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab sz) t.ctlLab else t.capLab q,
        pc := pc + 1 } : TCtl).reg 3 = 0)
    (h31 : ((pc + 1 = pBigBase + 68 ∨ pc + 1 = pBigBase + 69 ∨
      pc + 1 = pBigBase + 70 ∨ pc + 1 = pBigBase + 72 ∨
      pc + 1 = pBigBase + 73 ∨ pc + 1 = pBigBase + 74) →
      ({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab sz) t.ctlLab else t.capLab q,
        pc := pc + 1 } : TCtl).reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 102) →
      ({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab sz) t.ctlLab else t.capLab q,
        pc := pc + 1 } : TCtl).reg 5 = 1) :
    PBigPcFacts (pc + 1)
      { { t with cap := fun q => if q = k then capv else t.cap q,
          capLab := fun q => if q = k then joinLabel (t.lab sz) t.ctlLab else t.capLab q,
          pc := pc + 1 } with owed := some ⟨ins, vv, tc, cell, w, false⟩ } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hmsg, -, hcapall⟩ := ht
  have hcapR : ∀ R : Nat, ∃ b g w,
      ({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab sz) t.ctlLab else t.capLab q,
        pc := pc + 1 } : TCtl).cap R = ⟨b, g, w⟩ ∧ b < 2 ^ 64 := by
    intro R
    by_cases hRk : R = k
    · subst hRk
      refine ⟨capv.base, capv.gen, capv.write, ?_, hcapv⟩
      show (if R = R then capv else t.cap R) = ⟨capv.base, capv.gen, capv.write⟩
      rw [if_pos rfl]
      exact handle_eta capv
    · refine ⟨(t.cap R).base, (t.cap R).gen, (t.cap R).write, ?_, hcapall R⟩
      show (if R = k then capv else t.cap R) =
        ⟨(t.cap R).base, (t.cap R).gen, (t.cap R).write⟩
      rw [if_neg hRk]
      exact handle_eta _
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
  · intro p hp
    have hp2 : p = ⟨ins, vv, tc, cell, w, false⟩ := (Option.some.inj hp).symm
    subst hp2
    exact hvv
  · intro q
    obtain ⟨b, g, w, hcap, hb⟩ := hcapR q
    rw [hcap]
    exact hb

/-- A page allocation and advance keep the pc-indexed facts at the successor:
    the status write goes to the exempt register `9` with its `1 <<< 64` label. -/
theorem pcFacts_allocP_next {pc k pg st pv : Nat} {capv : Handle} {t : TCtl} {ins : Instr}
    {vv : View} {tc : Touch} {cell w : Nat}
    (ht : PBigPcFacts pc t) (hst : st = 9)
    (hjoin : joinLabel (t.lab pg) t.ctlLab = 0)
    (hcapv : capv.base < 2 ^ 64) (hvv : vv.pc ≤ pc + 1)
    (hrel6 : (pBigBase + 84 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 86) →
      (({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab pg) t.ctlLab else t.capLab q,
        pc := pc + 1 }).put st pv (joinLabel (1 <<< 64) t.ctlLab)).rel 6 = true ∧
      (({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab pg) t.ctlLab else t.capLab q,
        pc := pc + 1 }).put st pv (joinLabel (1 <<< 64) t.ctlLab)).reg 6 < 2 ^ 64)
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 17 ∨
      pc + 1 = pBigBase + 18) →
      (({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab pg) t.ctlLab else t.capLab q,
        pc := pc + 1 }).put st pv (joinLabel (1 <<< 64) t.ctlLab)).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 16) ∨
      (pBigBase + 19 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 103)) →
      (({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab pg) t.ctlLab else t.capLab q,
        pc := pc + 1 }).put st pv (joinLabel (1 <<< 64) t.ctlLab)).reg 0 = 512)
    (h0t : (pBigBase + 104 ≤ pc + 1) →
      (({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab pg) t.ctlLab else t.capLab q,
        pc := pc + 1 }).put st pv (joinLabel (1 <<< 64) t.ctlLab)).reg 0 = 0)
    (h2 : (((pBigBase + 21 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 24) ∨
      (pBigBase + 28 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 31) ∨
      (pBigBase + 38 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 40) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 47) ∨
      (pBigBase + 51 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 54) ∨
      (pBigBase + 58 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 60) ∨
      (pBigBase + 64 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 66) ∨
      (pBigBase + 80 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 93 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 94))) →
      (({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab pg) t.ctlLab else t.capLab q,
        pc := pc + 1 }).put st pv (joinLabel (1 <<< 64) t.ctlLab)).reg 2 = 7)
    (h30 : (((pBigBase + 22 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 23) ∨
      (pBigBase + 29 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 30) ∨
      pc + 1 = pBigBase + 39 ∨
      (pBigBase + 45 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 52 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 53) ∨
      pc + 1 = pBigBase + 59 ∨ pc + 1 = pBigBase + 65 ∨
      (pBigBase + 81 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 83))) →
      (({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab pg) t.ctlLab else t.capLab q,
        pc := pc + 1 }).put st pv (joinLabel (1 <<< 64) t.ctlLab)).reg 3 = 0)
    (h31 : ((pc + 1 = pBigBase + 68 ∨ pc + 1 = pBigBase + 69 ∨
      pc + 1 = pBigBase + 70 ∨ pc + 1 = pBigBase + 72 ∨
      pc + 1 = pBigBase + 73 ∨ pc + 1 = pBigBase + 74) →
      (({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab pg) t.ctlLab else t.capLab q,
        pc := pc + 1 }).put st pv (joinLabel (1 <<< 64) t.ctlLab)).reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 102) →
      (({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab pg) t.ctlLab else t.capLab q,
        pc := pc + 1 }).put st pv (joinLabel (1 <<< 64) t.ctlLab)).reg 5 = 1) :
    PBigPcFacts (pc + 1)
      { ({ t with cap := fun q => if q = k then capv else t.cap q,
          capLab := fun q => if q = k then joinLabel (t.lab pg) t.ctlLab else t.capLab q,
          pc := pc + 1 }).put st pv (joinLabel (1 <<< 64) t.ctlLab) with
        owed := some ⟨ins, vv, tc, cell, w, false⟩ } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hmsg, -, hcapall⟩ := ht
  have hcapR : ∀ R : Nat, ∃ b g w,
      (({ t with cap := fun q => if q = k then capv else t.cap q,
        capLab := fun q => if q = k then joinLabel (t.lab pg) t.ctlLab else t.capLab q,
        pc := pc + 1 }).put st pv (joinLabel (1 <<< 64) t.ctlLab)).cap R =
        ⟨b, g, w⟩ ∧ b < 2 ^ 64 := by
    intro R
    by_cases hRk : R = k
    · subst hRk
      refine ⟨capv.base, capv.gen, capv.write, ?_, hcapv⟩
      show (if k = k then capv else t.cap k) = ⟨capv.base, capv.gen, capv.write⟩
      rw [if_pos rfl]
      exact handle_eta capv
    · refine ⟨(t.cap R).base, (t.cap R).gen, (t.cap R).write, ?_, hcapall R⟩
      show (if R = k then capv else t.cap R) =
        ⟨(t.cap R).base, (t.cap R).gen, (t.cap R).write⟩
      rw [if_neg hRk]
      exact handle_eta _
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
  · intro p hp
    have hp2 : p = ⟨ins, vv, tc, cell, w, false⟩ := (Option.some.inj hp).symm
    subst hp2
    exact hvv
  · intro q
    obtain ⟨b, g, w, hcap, hb⟩ := hcapR q
    rw [hcap]
    exact hb

/-- A domain switch past address `103` and advance keeps the pc-indexed facts:
    the cleared control is empty and every range clause is vacuous or reads `0`. -/
theorem pcFacts_cleared {pc : Nat} {t : TCtl} {ins : Instr}
    {vv : View} {tc : Touch} {cell w : Nat}
    (hpc : pBigBase + 103 ≤ pc) (hvv : vv.pc ≤ pc + 1) :
    PBigPcFacts (pc + 1)
      { t.cleared with owed := some ⟨ins, vv, tc, cell, w, false⟩ } := by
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
    have h0 : ({ t.cleared with owed := some ⟨ins, vv, tc, cell, w, false⟩ } : TCtl).msg 1 =
        none := rfl
    rw [h0] at hm
    cases hm
  · intro p hp
    have hp2 : p = ⟨ins, vv, tc, cell, w, false⟩ := (Option.some.inj hp).symm
    subst hp2
    exact hvv

/-- A waiting lock stays at its address and keeps the pc-indexed facts there. -/
theorem pcFacts_stay {pc : Nat} {t : TCtl} {ins : Instr}
    {vv : View} {tc : Touch} {cell w : Nat}
    (ht : PBigPcFacts pc t) (hvv : vv.pc ≤ pc) :
    PBigPcFacts pc { t with owed := some ⟨ins, vv, tc, cell, w, false⟩ } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    hc1a, hc1b, hc4, hc2, hc3, hmsg, -, hcapall⟩ := ht
  refine ⟨hlab, hcapLab, hmsgLab, hctl, hrel, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    hc1a, hc1b, hc4, hc2, hc3, hmsg, ?_, hcapall⟩
  intro p hp
  have hp2 : p = ⟨ins, vv, tc, cell, w, false⟩ := (Option.some.inj hp).symm
  subst hp2
  exact hvv

end Gabbro.Core.Goal.M1.BigB
