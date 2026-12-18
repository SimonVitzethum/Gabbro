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
theorem pcFacts_branched {r k : Nat} {t : TCtl} {pd : Pending}
    (ht : PBigPcFacts t.pc t) (hlabr : t.lab r = 0) (hp : pd.view.pc ≤ k)
    (hrel6 : ((pBigBase + 119 ≤ k ∧ k ≤ pBigBase + 121) →
      (t.branched r k).rel 6 = true ∧ (t.branched r k).reg 6 < 2 ^ 64) ∧
      (k ≤ pBigBase + 123 → (t.branched r k).reg 6 < 2 ^ 64))
    (h0z : (k ≤ pBigBase + 4 ∨ k = pBigBase + 28 ∨ k = pBigBase + 29) →
      (t.branched r k).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ k ∧ k ≤ pBigBase + 27) ∨
      (pBigBase + 30 ≤ k ∧ k ≤ pBigBase + 141)) → (t.branched r k).reg 0 = 512)
    (h0t : (pBigBase + 142 ≤ k) → (t.branched r k).reg 0 = 0)
    (h2 : (((pBigBase + 34 ≤ k ∧ k ≤ pBigBase + 37) ∨
      (pBigBase + 43 ≤ k ∧ k ≤ pBigBase + 46) ∨
      (pBigBase + 57 ≤ k ∧ k ≤ pBigBase + 59) ∨
      (pBigBase + 65 ≤ k ∧ k ≤ pBigBase + 68) ∨
      (pBigBase + 74 ≤ k ∧ k ≤ pBigBase + 77) ∨
      (pBigBase + 83 ≤ k ∧ k ≤ pBigBase + 85) ∨
      (pBigBase + 91 ≤ k ∧ k ≤ pBigBase + 93) ∨
      (pBigBase + 115 ≤ k ∧ k ≤ pBigBase + 120) ∨
      (pBigBase + 132 ≤ k ∧ k ≤ pBigBase + 133))) → (t.branched r k).reg 2 = 7)
    (h30 : (((pBigBase + 35 ≤ k ∧ k ≤ pBigBase + 36) ∨
      (pBigBase + 44 ≤ k ∧ k ≤ pBigBase + 45) ∨
      k = pBigBase + 58 ∨ (pBigBase + 66 ≤ k ∧ k ≤ pBigBase + 67) ∨
      (pBigBase + 75 ≤ k ∧ k ≤ pBigBase + 76) ∨ k = pBigBase + 84 ∨
      k = pBigBase + 92 ∨ (pBigBase + 116 ≤ k ∧ k ≤ pBigBase + 118))) →
      (t.branched r k).reg 3 = 0)
    (h31 : (k = pBigBase + 95 ∨ k = pBigBase + 96 ∨ k = pBigBase + 97 ∨
      k = pBigBase + 98 ∨ k = pBigBase + 99 ∨ k = pBigBase + 101 ∨
      k = pBigBase + 102 ∨ k = pBigBase + 103 ∨ k = pBigBase + 104 ∨
      k = pBigBase + 105) →
      (t.branched r k).reg 3 = 1)
    (h5 : (k = pBigBase + 1 ∨ k = pBigBase + 2 ∨ k = pBigBase + 3 ∨
      k = pBigBase + 140) → (t.branched r k).reg 5 = 1) :
    PBigPcFacts ({ t.branched r k with owed := some pd } : TCtl).pc
      { t.branched r k with owed := some pd } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, -, hcapall⟩ := ht
  refine ⟨hlab, hcapLab, hmsgLab, ?_, hrel, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    ?_, ?_, ?_, ?_, ?_, hmsg, ?_, hcapall⟩
  · intro e he
    have hfind : ((t.ctl.find? fun e => e.2 == t.pc).map Prod.fst).getD 0 = 0 := by
      cases hf : t.ctl.find? (fun e => e.2 == t.pc) with
      | none => rfl
      | some e0 =>
        have he0 : e0 ∈ t.ctl := List.mem_of_find?_eq_some hf
        simp only [Option.map_some, Option.getD_some]
        exact hctl e0 he0
    change e ∈ (t.branched r k).ctl at he
    simp only [TCtl.branched, List.mem_cons, List.mem_filter] at he
    rcases he with rfl | ⟨he2, -⟩
    · show (t.lab r ||| ((t.ctl.find? fun e => e.2 == t.pc).map Prod.fst).getD 0) = 0
      simp only [hlabr, hfind, Nat.or_zero]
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
  · intro q hq
    have hq2 : q = pd := (Option.some.inj hq).symm
    subst hq2
    exact hp


/-- The successor control of a taken answer of `p_big`: message register `m`
    receives the answer, its label joins the question register's label, and the
    address advances. -/
def takeSucc (t : TCtl) (m q j : Nat) (msg : Message) (pc : Nat) : TCtl :=
  { t with
      msg := fun q0 => if q0 = m then some (j, msg) else t.msg q0,
      msgLab := fun q0 => if q0 = m then joinLabel (joinLabel (t.lab q) msg.label) t.ctlLab
        else t.msgLab q0,
      pc := pc + 1 }

/-- The successor control of an untaken answer of `p_big`. -/
def takeNoneSucc (t : TCtl) (m q pc : Nat) : TCtl :=
  { t with
      msg := fun q0 => if q0 = m then none else t.msg q0,
      msgLab := fun q0 => if q0 = m then joinLabel (joinLabel (t.lab q) 0) t.ctlLab
        else t.msgLab q0,
      pc := pc + 1 }

/-- A taken answer and advance keep the pc-indexed facts at the successor. -/
theorem pcFacts_take_next {pc m q j : Nat} {msg : Message} {t : TCtl} {pd : Pending}
    (ht : PBigPcFacts pc t) (hpcEq : pc = t.pc) (hjoin : joinLabel (t.lab q) t.ctlLab = 0)
    (hmsgv : msg.label = 0 ∧ msg.payload < 2 ^ 64) (hp : pd.view.pc ≤ pc + 1)
    (hrel6 : ((pBigBase + 119 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 121) →
      (takeSucc t m q j msg t.pc).rel 6 = true ∧
      (takeSucc t m q j msg t.pc).reg 6 < 2 ^ 64) ∧
      (pc + 1 ≤ pBigBase + 123 → (takeSucc t m q j msg t.pc).reg 6 < 2 ^ 64))
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 28 ∨
      pc + 1 = pBigBase + 29) →
      (takeSucc t m q j msg t.pc).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 27) ∨
      (pBigBase + 30 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 141)) →
      (takeSucc t m q j msg t.pc).reg 0 = 512)
    (h0t : (pBigBase + 142 ≤ pc + 1) →
      (takeSucc t m q j msg t.pc).reg 0 = 0)
    (h2 : (((pBigBase + 34 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 37) ∨
      (pBigBase + 43 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 57 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 59) ∨
      (pBigBase + 65 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 68) ∨
      (pBigBase + 74 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 77) ∨
      (pBigBase + 83 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 91 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 93) ∨
      (pBigBase + 115 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 120) ∨
      (pBigBase + 132 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 133))) →
      (takeSucc t m q j msg t.pc).reg 2 = 7)
    (h30 : (((pBigBase + 35 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 36) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 45) ∨
      pc + 1 = pBigBase + 58 ∨ (pBigBase + 66 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 67) ∨
      (pBigBase + 75 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 76) ∨ pc + 1 = pBigBase + 84 ∨
      pc + 1 = pBigBase + 92 ∨ (pBigBase + 116 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 118))) →
      (takeSucc t m q j msg t.pc).reg 3 = 0)
    (h31 : (pc + 1 = pBigBase + 95 ∨ pc + 1 = pBigBase + 96 ∨
      pc + 1 = pBigBase + 97 ∨ pc + 1 = pBigBase + 98 ∨ pc + 1 = pBigBase + 99 ∨
      pc + 1 = pBigBase + 101 ∨ pc + 1 = pBigBase + 102 ∨ pc + 1 = pBigBase + 103 ∨
      pc + 1 = pBigBase + 104 ∨ pc + 1 = pBigBase + 105) →
      (takeSucc t m q j msg t.pc).reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 2 ∨
      pc + 1 = pBigBase + 3 ∨ pc + 1 = pBigBase + 140) →
      (takeSucc t m q j msg t.pc).reg 5 = 1) :
    PBigPcFacts ({ takeSucc t m q j msg t.pc with owed := some pd } : TCtl).pc
      { takeSucc t m q j msg t.pc with owed := some pd } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, howed, hcapall⟩ := ht
  subst hpcEq
  refine ⟨hlab, hcapLab, ?_, hctl, hrel, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcapall⟩
  · intro q0
    show (if q0 = m then joinLabel (joinLabel (t.lab q) msg.label) t.ctlLab else t.msgLab q0) = 0
    by_cases hqm : q0 = m
    · subst hqm
      rw [if_pos rfl, hmsgv.1]
      simp only [joinLabel, Nat.or_zero]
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
      have h1 : (takeSucc t 1 q j msg t.pc).msg 1 = some (j, msg) := by
        show (if (1 : Nat) = 1 then some (j, msg) else t.msg 1) = some (j, msg)
        rw [if_pos rfl]
      rw [h1] at hmm
      have h2 : mm = (j, msg) := Option.some.inj hmm.symm
      subst h2
      exact hmsgv
    · have h1 : (takeSucc t m q j msg t.pc).msg 1 = t.msg 1 := by
        show (if (1 : Nat) = m then some (j, msg) else t.msg 1) = t.msg 1
        rw [if_neg h1m]
      exact hmsg mm (by rw [h1] at hmm; exact hmm)
  · intro q hq
    have hq2 : q = pd := (Option.some.inj hq).symm
    subst hq2
    exact hp

/-- An untaken answer and advance keep the pc-indexed facts at the successor. -/
theorem pcFacts_takeNone_next {pc m q : Nat} {t : TCtl} {pd : Pending}
    (ht : PBigPcFacts pc t) (hpcEq : pc = t.pc) (hjoin : joinLabel (t.lab q) t.ctlLab = 0) (hp : pd.view.pc ≤ pc + 1)
    (hrel6 : ((pBigBase + 119 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 121) →
      (takeNoneSucc t m q t.pc).rel 6 = true ∧
      (takeNoneSucc t m q t.pc).reg 6 < 2 ^ 64) ∧
      (pc + 1 ≤ pBigBase + 123 → (takeNoneSucc t m q t.pc).reg 6 < 2 ^ 64))
    (h0z : (pc + 1 ≤ pBigBase + 4 ∨ pc + 1 = pBigBase + 28 ∨
      pc + 1 = pBigBase + 29) →
      (takeNoneSucc t m q t.pc).reg 0 = 0)
    (h0s : ((pBigBase + 5 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 27) ∨
      (pBigBase + 30 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 141)) →
      (takeNoneSucc t m q t.pc).reg 0 = 512)
    (h0t : (pBigBase + 142 ≤ pc + 1) →
      (takeNoneSucc t m q t.pc).reg 0 = 0)
    (h2 : (((pBigBase + 34 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 37) ∨
      (pBigBase + 43 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 46) ∨
      (pBigBase + 57 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 59) ∨
      (pBigBase + 65 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 68) ∨
      (pBigBase + 74 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 77) ∨
      (pBigBase + 83 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 85) ∨
      (pBigBase + 91 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 93) ∨
      (pBigBase + 115 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 120) ∨
      (pBigBase + 132 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 133))) →
      (takeNoneSucc t m q t.pc).reg 2 = 7)
    (h30 : (((pBigBase + 35 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 36) ∨
      (pBigBase + 44 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 45) ∨
      pc + 1 = pBigBase + 58 ∨ (pBigBase + 66 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 67) ∨
      (pBigBase + 75 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 76) ∨ pc + 1 = pBigBase + 84 ∨
      pc + 1 = pBigBase + 92 ∨ (pBigBase + 116 ≤ pc + 1 ∧ pc + 1 ≤ pBigBase + 118))) →
      (takeNoneSucc t m q t.pc).reg 3 = 0)
    (h31 : (pc + 1 = pBigBase + 95 ∨ pc + 1 = pBigBase + 96 ∨
      pc + 1 = pBigBase + 97 ∨ pc + 1 = pBigBase + 98 ∨ pc + 1 = pBigBase + 99 ∨
      pc + 1 = pBigBase + 101 ∨ pc + 1 = pBigBase + 102 ∨ pc + 1 = pBigBase + 103 ∨
      pc + 1 = pBigBase + 104 ∨ pc + 1 = pBigBase + 105) →
      (takeNoneSucc t m q t.pc).reg 3 = 1)
    (h5 : (pc + 1 = pBigBase + 1 ∨ pc + 1 = pBigBase + 2 ∨
      pc + 1 = pBigBase + 3 ∨ pc + 1 = pBigBase + 140) →
      (takeNoneSucc t m q t.pc).reg 5 = 1) :
    PBigPcFacts ({ takeNoneSucc t m q t.pc with owed := some pd } : TCtl).pc
      { takeNoneSucc t m q t.pc with owed := some pd } := by
  obtain ⟨hlab, hcapLab, hmsgLab, hctl, hrel, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, howed, hcapall⟩ := ht
  subst hpcEq
  refine ⟨hlab, hcapLab, ?_, hctl, hrel, hrel6, h0z, h0s, h0t, h2, h30, h31, h5,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcapall⟩
  · intro q0
    show (if q0 = m then joinLabel (joinLabel (t.lab q) 0) t.ctlLab else t.msgLab q0) = 0
    by_cases hqm : q0 = m
    · subst hqm
      rw [if_pos rfl]
      simp only [joinLabel, Nat.or_zero]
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
      have h1 : (takeNoneSucc t 1 q t.pc).msg 1 = none := by
        show (if (1 : Nat) = 1 then (none : Option (Nat × Message)) else t.msg 1) = none
        rw [if_pos rfl]
      rw [h1] at hmm
      cases hmm
    · have h1 : (takeNoneSucc t m q t.pc).msg 1 = t.msg 1 := by
        show (if (1 : Nat) = m then (none : Option (Nat × Message)) else t.msg 1) = t.msg 1
        rw [if_neg h1m]
      exact hmsg mm (by rw [h1] at hmm; exact hmm)
  · intro q hq
    have hq2 : q = pd := (Option.some.inj hq).symm
    subst hq2
    exact hp

end Gabbro.Core.Goal.M1.BigB
