module

public import Core.Trusted.Proofs.K3.M1.Inout.RunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Successor invariants for the ask-once family over machine B (assignment K3-W2b r4),
  extracted from the silent/emitting cases of `thread_inout_class` in
  `Inout/RunsB.lean`, whose statements they reuse verbatim in their successor
  constructions: a ticked or touched owed instruction keeps `InoutBInv`, and a silent
  or emitting step from an invariant control owing nothing leaves the next
  instruction owed. These are the step lemmas the append transfer, the Done
  continuation and the phase bound over B read.
-/

/-- Ticking an owed instruction of an invariant control keeps the invariant. -/
theorem bInv_tick_inout {base : Nat} {t : TCtl} {p : Pending}
    (ht : InoutBInv base t) (hown : t.owed = some p) :
    InoutBInv base { t with owed := some { p with ticked := true } } := by
  obtain ⟨hctl, howed, hsend⟩ := ht
  refine ⟨hctl, ?_, hsend⟩
  rcases howed with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
  · rw [h0] at hown
    cases hown
  · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact Or.inr ⟨_, rfl, hcorr⟩

/-- Touching a ticked owed instruction of an invariant control keeps the invariant,
    with nothing owed. -/
theorem bInv_touch_inout {base : Nat} {t : TCtl} {p : Pending}
    (ht : InoutBInv base t) (hown : t.owed = some p) :
    InoutBInv base { t with owed := none } := by
  obtain ⟨hctl, howed, hsend⟩ := ht
  refine ⟨hctl, ?_, hsend⟩
  rcases howed with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
  · rw [h0] at hown
    cases hown
  · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    refine Or.inl ⟨rfl, ?_⟩
    rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩
    · exact Or.inr (Or.inl hpc)
    · exact Or.inr (Or.inr (Or.inl hpc))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hpc)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hpc)))
    · exact Or.inr (Or.inl hpc)

/-- Silent step of the ask-once thread invariant over B. -/
theorem bInv_silent_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {x : Execution} {hw : Hw} {c : Ctx}
    (hrecv : ∀ i m, x.event i = some (.recv c m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    {t t' : TCtl} {ins : Instr} {evs : List (Nat × Ev)} {dm w : Nat}
    (hown : t.owed = none) (hins : (M.code txt).instr t.pc = some ins)
    (hs : Silent x hw.hash c (nextIndex x evs) (t.atJoin (M.code txt).joinAt) ins t')
    (ht : InoutBInv base t) :
    InoutBInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
      hw.timingCell dm, w, false⟩ } := by
  obtain ⟨hctl, howed, hsend⟩ := ht
  obtain ⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, hmsgLab, hctl0, hmsg, hmsg1⟩ := hctl
  have hctlA : (t.atJoin (M.code txt).joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl0, List.filter_nil]
  have hctlLabA : (t.atJoin (M.code txt).joinAt).ctlLab = 0 := by
    simp only [TCtl.ctlLab, hctlA, List.foldl_nil]
  have hregA0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
    hreg 0 (fun h => Nat.succ_ne_zero 1 h.symm)
  have hlabA0 : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
  rcases howed with ⟨-, hpcDisj⟩ | ⟨p0, h0, hcorr⟩
  · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
      F.instrCases _ _ hins
    · cases hs
    · cases hs with
      | @take _ _ j msg hev hqid hhb hnc hmax =>
        set t' := { t.atJoin (M.code txt).joinAt with
          msg := fun r => if r = 1 then some (j, msg) else
            (t.atJoin (M.code txt).joinAt).msg r,
          msgLab := fun r => if r = 1 then
            joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) msg.label)
              ((t.atJoin (M.code txt).joinAt).ctlLab)
            else (t.atJoin (M.code txt).joinAt).msgLab r,
          pc := (t.atJoin (M.code txt).joinAt).pc + 1 } with ht'def
        refine ⟨⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, ?_, hctlA, ?_, ?_⟩,
          Or.inr ⟨_, rfl, ?_⟩, ?_⟩
        · intro r
          by_cases hr1 : r = 1
          · subst hr1
            show (if 1 = 1 then joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) msg.label)
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).msgLab 1) = 0
            rw [if_pos rfl, hlabA0, hctlLabA, (hrecv j msg hev).1]
            simp only [joinLabel_zero_zero]
          · show (if r = 1 then joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) msg.label)
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).msgLab r) = 0
            rw [if_neg hr1]
            exact hmsgLab r
        · intro r hr
          show (if r = 1 then some (j, msg)
              else (t.atJoin (M.code txt).joinAt).msg r) = none
          rw [if_neg hr]
          exact hmsg r hr
        · intro j' m' hm'
          have hm2 : (if 1 = 1 then some (j, msg)
              else (t.atJoin (M.code txt).joinAt).msg 1) = some (j', m') := hm'
          rw [if_pos rfl] at hm2
          cases hm2
          obtain ⟨hlab0, hpay0⟩ := hrecv j msg hev
          exact ⟨by rw [hqid, hregA0], hlab0, hpay0⟩
        · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          show t.pc + 1 = base + 2
          rw [hpc]
        · intro hbad
          rcases hbad with hbad | hbad
          · change t.pc + 1 = base + 3 at hbad
            rw [hpc] at hbad
            omega
          · change t.pc + 1 = base + 4 at hbad
            rw [hpc] at hbad
            omega
      | @takeNone _ _ hnone =>
        set t' := { t.atJoin (M.code txt).joinAt with
          msg := fun r => if r = 1 then none else
            (t.atJoin (M.code txt).joinAt).msg r,
          msgLab := fun r => if r = 1 then
            joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) 0)
              ((t.atJoin (M.code txt).joinAt).ctlLab)
            else (t.atJoin (M.code txt).joinAt).msgLab r,
          pc := (t.atJoin (M.code txt).joinAt).pc + 1 } with ht'def
        refine ⟨⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, ?_, hctlA, ?_, ?_⟩,
          Or.inr ⟨_, rfl, ?_⟩, ?_⟩
        · intro r
          by_cases hr1 : r = 1
          · subst hr1
            show (if 1 = 1 then joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).msgLab 1) = 0
            rw [if_pos rfl, hlabA0, hctlLabA]
            simp only [joinLabel_zero_zero]
          · show (if r = 1 then joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0) 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).msgLab r) = 0
            rw [if_neg hr1]
            exact hmsgLab r
        · intro r hr
          show (if r = 1 then none
              else (t.atJoin (M.code txt).joinAt).msg r) = none
          rw [if_neg hr]
          exact hmsg r hr
        · intro j' m' hm'
          have hm2 : (if 1 = 1 then none
              else (t.atJoin (M.code txt).joinAt).msg 1) = some (j', m') := hm'
          rw [if_pos rfl] at hm2
          cases hm2
        · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          show t.pc + 1 = base + 2
          rw [hpc]
        · intro hbad
          rcases hbad with hbad | hbad
          · change t.pc + 1 = base + 3 at hbad
            rw [hpc] at hbad
            omega
          · change t.pc + 1 = base + 4 at hbad
            rw [hpc] at hbad
            omega
    · cases hs with
      | @msgPayload _ _ =>
        have hlab2 : joinLabel (joinLabel
            (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.label)
            (((t.atJoin (M.code txt).joinAt).msgLab 1)))
            (((t.atJoin (M.code txt).joinAt)).ctlLab) = 0 := by
          have hml : ((t.atJoin (M.code txt).joinAt)).msgLab 1 = 0 := hmsgLab 1
          cases hm1 : ((t.atJoin (M.code txt).joinAt)).msg 1 with
          | none =>
            simp only [hm1, Option.elim_none, hml, hctlLabA, joinLabel, Nat.or_zero]
          | some p =>
            have hmprop := hmsg1 p.1 p.2 hm1
            simp only [hm1, Option.elim_some, hmprop.2.1, hml, hctlLabA, joinLabel,
              Nat.or_zero]
        set t' := (((t.atJoin (M.code txt).joinAt).put 2
            (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.payload)
            (joinLabel (joinLabel
              (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.label)
              (((t.atJoin (M.code txt).joinAt).msgLab 1)))
              (((t.atJoin (M.code txt).joinAt)).ctlLab))).next) with ht'def
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          Or.inr ⟨_, rfl, ?_⟩, ?_⟩
        · intro r' hr'
          show (if r' = 2 then
              (((t.atJoin (M.code txt).joinAt).msg 1).elim 0
                fun p => p.2.payload) % 2 ^ 64
            else (t.atJoin (M.code txt).joinAt).reg r') = 0
          by_cases hrr : r' = 2
          · subst hrr
            exact absurd rfl hr'
          · rw [if_neg hrr]
            exact hreg r' hr'
        · show (((t.atJoin (M.code txt).joinAt).msg 1).elim 0
              fun p => p.2.payload) % 2 ^ 64 < 2 ^ 64
          exact Nat.mod_lt _ (pow_pos (show (0 : Nat) < 2 by omega) 64)
        · intro r'
          show (if r' = 2 then joinLabel (joinLabel
              (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.label)
              (((t.atJoin (M.code txt).joinAt).msgLab 1)))
              (((t.atJoin (M.code txt).joinAt)).ctlLab)
            else (t.atJoin (M.code txt).joinAt).lab r') = 0
          by_cases hrr : r' = 2
          · subst hrr
            rw [if_pos rfl]
            exact hlab2
          · rw [if_neg hrr]
            exact hlab r'
        · intro r'
          show (if r' = 2 then false
            else (t.atJoin (M.code txt).joinAt).rel r') = false
          by_cases hrr : r' = 2
          · subst hrr
            rw [if_pos rfl]
          · rw [if_neg hrr]
            exact hrel r'
        · intro r'
          exact hcap r'
        · intro r'
          exact hcapLab r'
        · intro r'
          exact hmsgLab r'
        · exact hctlA
        · intro r' hr'
          show (t.atJoin (M.code txt).joinAt).msg r' = none
          exact hmsg r' hr'
        · intro j' m' hm'
          exact hmsg1 j' m' hm'
        · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
          show t.pc + 1 = base + 3
          rw [hpc]
        · intro hbad
          rcases hbad with hbad | hbad
          · show (((t.atJoin (M.code txt).joinAt).msg 1).elim 0
                fun p => p.2.payload) % 2 ^ 64 =
              (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.payload)
            cases hm1 : ((t.atJoin (M.code txt).joinAt)).msg 1 with
            | none =>
              simp only [hm1, Option.elim_none]
            | some p =>
              have hmprop := hmsg1 p.1 p.2 hm1
              simp only [hm1, Option.elim_some]
              exact Nat.mod_eq_of_lt hmprop.2.2
          · change t.pc + 1 = base + 4 at hbad
            rw [hpc] at hbad
            omega
    · cases hs
    · cases hs with
      | @jump _ =>
        refine ⟨⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, hmsgLab, hctlA,
          hmsg, hmsg1⟩, Or.inr ⟨_, rfl, ?_⟩, ?_⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · intro hbad
          rcases hbad with hbad | hbad
          · change base + 1 = base + 3 at hbad
            omega
          · change base + 1 = base + 4 at hbad
            omega
  · rw [h0] at hown
    cases hown

/-- Emitting step of the ask-once thread invariant over B. -/
theorem bInv_emit_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {x : Execution} {hw : Hw} {c : Ctx}
    {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev} {dm w : Nat}
    (hown : t.owed = none) (hins : (M.code txt).instr t.pc = some ins)
    (hem : Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) c i
      (t.atJoin (M.code txt).joinAt) ins e t')
    (ht : InoutBInv base t) :
    InoutBInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
      hw.timingCell dm, w, false⟩ } := by
  obtain ⟨hctl, howed, hsend⟩ := ht
  obtain ⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, hmsgLab, hctl0, hmsg, hmsg1⟩ := hctl
  have hctlA : (t.atJoin (M.code txt).joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl0, List.filter_nil]
  rcases howed with ⟨-, hpcDisj⟩ | ⟨p0, h0, hcorr⟩
  · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
      F.instrCases _ _ hins
    · cases hem with
      | @ask _ =>
        refine ⟨⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, hmsgLab, hctlA,
          hmsg, hmsg1⟩, Or.inr ⟨_, rfl, ?_⟩, ?_⟩
        · exact Or.inl ⟨rfl, by
            show t.pc + 1 = base + 1
            rw [hpc]⟩
        · intro hbad
          rcases hbad with hbad | hbad
          · change t.pc + 1 = base + 3 at hbad
            rw [hpc] at hbad
            omega
          · change t.pc + 1 = base + 4 at hbad
            rw [hpc] at hbad
            omega
    · cases hem
    · cases hem
    · cases hem with
      | @send _ _ _ _ _ _ _ hA =>
        refine ⟨⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, hmsgLab, hctlA,
          hmsg, hmsg1⟩, Or.inr ⟨_, rfl, ?_⟩, ?_⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by
            show t.pc + 1 = base + 4
            rw [hpc]⟩)))
        · intro _
          exact hsend (Or.inl hpc)
    · cases hem
  · rw [h0] at hown
    cases hown

end Gabbro.Core.Goal.M1.Inout
