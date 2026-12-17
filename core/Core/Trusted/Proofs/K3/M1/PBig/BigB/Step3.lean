module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Step2

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The branch, taken-answer and untaken-answer successor shapes of `p_big` over
  machine B (assignment K3-BB1, step 1), completing `Step.lean` and `Step2.lean`:
  a branch opens a zero-labelled control entry, a taken answer stores the received
  message (label `0`, a word payload, by hypothesis) in its register, and an
  untaken answer stores nothing. The register-range hypotheses at the successor
  address are discharged per segment as before.
-/

/-- A branch keeps the pc-indexed facts at the branch target: the opened entry
    carries the branch register's label joined with any entry it replaces, both
    `0` here. -/
theorem pcFacts_branched {r k : Nat} {t : TCtl} {ins : Instr}
    {vv : View} {tc : Touch} {cell w : Nat}
    (ht : PBigPcFacts t.pc t) (hlabr : t.lab r = 0) (hvv : vv.pc ≤ k)
    (hrel6 : (pBigBase + 84 ≤ k ∧ k ≤ pBigBase + 86) →
      (t.branched r k).rel 6 = true ∧ (t.branched r k).reg 6 < 2 ^ 64)
    (h0z : (k ≤ pBigBase + 4 ∨ k = pBigBase + 17 ∨ k = pBigBase + 18) →
      (t.branched r k).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ k ∧ k ≤ pBigBase + 16) ∨
      (pBigBase + 19 ≤ k ∧ k ≤ pBigBase + 103)) → (t.branched r k).reg 0 = 512)
    (h0t : (pBigBase + 104 ≤ k) → (t.branched r k).reg 0 = 0)
    (h2 : (((pBigBase + 21 ≤ k ∧ k ≤ pBigBase + 24) ∨
      (pBigBase + 28 ≤ k ∧ k ≤ pBigBase + 31) ∨
      (pBigBase + 38 ≤ k ∧ k ≤ pBigBase + 40) ∨
      (pBigBase + 44 ≤ k ∧ k ≤ pBigBase + 47) ∨
      (pBigBase + 51 ≤ k ∧ k ≤ pBigBase + 54) ∨
      (pBigBase + 58 ≤ k ∧ k ≤ pBigBase + 60) ∨
      (pBigBase + 64 ≤ k ∧ k ≤ pBigBase + 66) ∨
      (pBigBase + 80 ≤ k ∧ k ≤ pBigBase + 85) ∨
      (pBigBase + 93 ≤ k ∧ k ≤ pBigBase + 94))) → (t.branched r k).reg 2 = 7)
    (h30 : (((pBigBase + 22 ≤ k ∧ k ≤ pBigBase + 23) ∨
      (pBigBase + 29 ≤ k ∧ k ≤ pBigBase + 30) ∨
      k = pBigBase + 39 ∨
      (pBigBase + 45 ≤ k ∧ k ≤ pBigBase + 46) ∨
      (pBigBase + 52 ≤ k ∧ k ≤ pBigBase + 53) ∨
      k = pBigBase + 59 ∨ k = pBigBase + 65 ∨
      (pBigBase + 81 ≤ k ∧ k ≤ pBigBase + 83))) → (t.branched r k).reg 3 = 0)
    (h31 : ((k = pBigBase + 68 ∨ k = pBigBase + 69 ∨ k = pBigBase + 70 ∨
      k = pBigBase + 72 ∨ k = pBigBase + 73 ∨ k = pBigBase + 74) →
      (t.branched r k).reg 3 = 1)
    (h5 : (k = pBigBase + 1 ∨ k = pBigBase + 102) → (t.branched r k).reg 5 = 1) :
    PBigPcFacts k
      { t.branched r k with owed := some ⟨ins, vv, tc, cell, w, false⟩ } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hmsg, -, hcapall⟩ := ht
  refine ⟨hlab, hcapLab, hmsgLab, ?_, hrel, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    ?_, ?_, ?_, ?_, ?_, hmsg, ?_, hcapall⟩
  · intro e he
    have hfind : ((t.ctl.find? fun e => e.2 == t.pc).map Prod.fst).getD 0 = 0 := by
      cases hf : t.ctl.find? (fun e => e.2 == t.pc) with
      | none => rfl
      | some e0 =>
        have he0 : e0 ∈ t.ctl := List.find?_mem hf
        simp only [Option.map_some, Option.getD_some]
        exact hctl e0 he0
    change e ∈ (t.branched r k).ctl at he
    simp only [TCtl.branched, List.mem_cons, List.mem_filter] at he
    rcases he with rfl | ⟨he2, -⟩
    · show (t.lab r ||| ((t.ctl.find? fun e => e.2 == t.pc).map Prod.fst).getD 0) = 0
      rw [hlabr, hfind]
    · exact hctl e he2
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

/-- A taken answer and advance keep the pc-indexed facts at the successor. -/
theorem pcFacts_take_next {pc m q j : Nat} {msg : Message} {t : TCtl} {ins : Instr}
    {vv : View} {tc : Touch} {cell w : Nat}
    (ht : PBigPcFacts pc t) (hjoin : joinLabel (t.lab q) t.ctlLab = 0)
    (hmsgv : msg.label = 0 ∧ msg.payload < 2 ^ 64) (hvv : vv.pc ≤ pc + 1)
    (hrel6 : (pBigBase + 84 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 86) →
      ({ t with msg := fun q0 => if q0 = m then some (j, msg) else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).rel 6 = true ∧
      ({ t with msg := fun q0 => if q0 = m then some (j, msg) else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 6 < 2 ^ 64)
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 17 ∨
      pc + 1 = pBigBase + 18) →
      ({ t with msg := fun q0 => if q0 = m then some (j, msg) else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 16) ∨
      (pBigBase + 19 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 103)) →
      ({ t with msg := fun q0 => if q0 = m then some (j, msg) else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 0 = 512)
    (h0t : (pBigBase + 104 ≤ pc + 1) →
      ({ t with msg := fun q0 => if q0 = m then some (j, msg) else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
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
      ({ t with msg := fun q0 => if q0 = m then some (j, msg) else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 2 = 7)
    (h30 : (((pBigBase + 22 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 23) ∨
      (pBigBase + 29 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 30) ∨
      pc + 1 = pBigBase + 39 ∨
      (pBigBase + 45 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 52 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 53) ∨
      pc + 1 = pBigBase + 59 ∨ pc + 1 = pBigBase + 65 ∨
      (pBigBase + 81 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 83))) →
      ({ t with msg := fun q0 => if q0 = m then some (j, msg) else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 3 = 0)
    (h31 : ((pc + 1 = pBigBase + 68 ∨ pc + 1 = pBigBase + 69 ∨
      pc + 1 = pBigBase + 70 ∨ pc + 1 = pBigBase + 72 ∨
      pc + 1 = pBigBase + 73 ∨ pc + 1 = pBigBase + 74) →
      ({ t with msg := fun q0 => if q0 = m then some (j, msg) else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 102) →
      ({ t with msg := fun q0 => if q0 = m then some (j, msg) else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 5 = 1) :
    PBigPcFacts (pc + 1)
      { { t with msg := fun q0 => if q0 = m then some (j, msg) else t.msg q0,
          msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
          pc := pc + 1 } with owed := some ⟨ins, vv, tc, cell, w, false⟩ } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hmsg, -, hcapall⟩ := ht
  refine ⟨hlab, hcapLab, ?_, hctl, hrel, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcapall⟩
  · intro q0
    show (if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0) = 0
    by_cases hqm : q0 = m
    · subst hqm
      rw [if_pos rfl]
      exact hjoin
    · rw [if_neg hqm]
      exact hmsgLab q0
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
  · intro mm hmm
    by_cases h1m : (1 : Nat) = m
    · subst h1m
      have h1 : ({ t with msg := fun q0 => if q0 = 1 then some (j, msg) else t.msg q0,
        msgLab := fun q0 => if q0 = 1 then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).msg 1 = some (j, msg) := by
        show (if (1 : Nat) = 1 then some (j, msg) else t.msg 1) = some (j, msg)
        rw [if_pos rfl]
      rw [h1] at hmm
      have h2 : mm = (j, msg) := Option.some.inj hmm.symm
      subst h2
      exact hmsgv
    · have h1 : ({ t with msg := fun q0 => if q0 = m then some (j, msg) else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).msg 1 = t.msg 1 := by
        show (if (1 : Nat) = m then some (j, msg) else t.msg 1) = t.msg 1
        rw [if_neg h1m]
      exact hmsg mm (by rw [h1] at hmm; exact hmm)
  · intro p hp
    have hp2 : p = ⟨ins, vv, tc, cell, w, false⟩ := (Option.some.inj hp).symm
    subst hp2
    exact hvv

/-- An untaken answer and advance keep the pc-indexed facts at the successor. -/
theorem pcFacts_takeNone_next {pc m q : Nat} {t : TCtl} {ins : Instr}
    {vv : View} {tc : Touch} {cell w : Nat}
    (ht : PBigPcFacts pc t) (hjoin : joinLabel (t.lab q) t.ctlLab = 0)
    (hvv : vv.pc ≤ pc + 1)
    (hrel6 : (pBigBase + 84 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 86) →
      ({ t with msg := fun q0 => if q0 = m then none else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).rel 6 = true ∧
      ({ t with msg := fun q0 => if q0 = m then none else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 6 < 2 ^ 64)
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 17 ∨
      pc + 1 = pBigBase + 18) →
      ({ t with msg := fun q0 => if q0 = m then none else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 16) ∨
      (pBigBase + 19 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 103)) →
      ({ t with msg := fun q0 => if q0 = m then none else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 0 = 512)
    (h0t : (pBigBase + 104 ≤ pc + 1) →
      ({ t with msg := fun q0 => if q0 = m then none else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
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
      ({ t with msg := fun q0 => if q0 = m then none else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 2 = 7)
    (h30 : (((pBigBase + 22 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 23) ∨
      (pBigBase + 29 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 30) ∨
      pc + 1 = pBigBase + 39 ∨
      (pBigBase + 45 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 52 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 53) ∨
      pc + 1 = pBigBase + 59 ∨ pc + 1 = pBigBase + 65 ∨
      (pBigBase + 81 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 83))) →
      ({ t with msg := fun q0 => if q0 = m then none else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 3 = 0)
    (h31 : ((pc + 1 = pBigBase + 68 ∨ pc + 1 = pBigBase + 69 ∨
      pc + 1 = pBigBase + 70 ∨ pc + 1 = pBigBase + 72 ∨
      pc + 1 = pBigBase + 73 ∨ pc + 1 = pBigBase + 74) →
      ({ t with msg := fun q0 => if q0 = m then none else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 102) →
      ({ t with msg := fun q0 => if q0 = m then none else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).reg 5 = 1) :
    PBigPcFacts (pc + 1)
      { { t with msg := fun q0 => if q0 = m then none else t.msg q0,
          msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
          pc := pc + 1 } with owed := some ⟨ins, vv, tc, cell, w, false⟩ } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hmsg, -, hcapall⟩ := ht
  refine ⟨hlab, hcapLab, ?_, hctl, hrel, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcapall⟩
  · intro q0
    show (if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0) = 0
    by_cases hqm : q0 = m
    · subst hqm
      rw [if_pos rfl]
      exact hjoin
    · rw [if_neg hqm]
      exact hmsgLab q0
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
  · intro mm hmm
    by_cases h1m : (1 : Nat) = m
    · subst h1m
      have h1 : ({ t with msg := fun q0 => if q0 = 1 then none else t.msg q0,
        msgLab := fun q0 => if q0 = 1 then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).msg 1 = none := by
        show (if (1 : Nat) = 1 then (none : Option (Nat × Message)) else t.msg 1) = none
        rw [if_pos rfl]
      rw [h1] at hmm
      cases hmm
    · have h1 : ({ t with msg := fun q0 => if q0 = m then none else t.msg q0,
        msgLab := fun q0 => if q0 = m then joinLabel (t.lab q) t.ctlLab else t.msgLab q0,
        pc := pc + 1 } : TCtl).msg 1 = t.msg 1 := by
        show (if (1 : Nat) = m then (none : Option (Nat × Message)) else t.msg 1) = t.msg 1
        rw [if_neg h1m]
      exact hmsg mm (by rw [h1] at hmm; exact hmm)
  · intro p hp
    have hp2 : p = ⟨ins, vv, tc, cell, w, false⟩ := (Option.some.inj hp).symm
    subst hp2
    exact hvv

end Gabbro.Core.Goal.M1.BigB
