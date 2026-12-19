module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn3.PmRunsB
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.DoneSj10

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-!
  Invariant preservation at `p_preempt` (assignment K3-W6 r5): the
  `PmBInv0`/`PmBInv2` step preservations the transfer consumes, the event and
  tail forms, and the full instruction table.
-/

/-- The full instruction table of the `p_preempt` shape, as a function. -/
def PmInstrTableF (C : Code) : Prop :=
  ∀ pc, C.instr pc =
    if pc = 4 then some (.const 0 2)
    else if pc = 5 then some (.send 0 0 0 0 false none)
    else if pc = 6 then some (.spawn 0 0)
    else if pc = 7 then some (.preempt 0)
    else if pc = 8 then some (.const 0 0)
    else if pc = 9 then some (.send 0 0 0 0 false none)
    else if pc = 10 then some .stop
    else if pc = 11 then some (.send 0 0 0 0 false none)
    else if pc = 12 then some (.jump 11) else none

/-- The instruction at address `4` of the preempt table. -/
theorem pm_instr1 {C : Code} (hF : PmInstrTableF C) :
    C.instr 4 = some (.const 0 2) := by
  have hh := hF 4
  simpa only [↓reduceIte, ite_false] using hh

/-- The instruction at address `5` of the preempt table. -/
theorem pm_instr2 {C : Code} (hF : PmInstrTableF C) :
    C.instr 5 = some (.send 0 0 0 0 false none) := by
  have hh := hF 5
  simpa only [↓reduceIte, ite_false, show ¬((5 : Nat) = 4) by omega] using hh

/-- The instruction at address `6` of the preempt table. -/
theorem pm_instr3 {C : Code} (hF : PmInstrTableF C) :
    C.instr 6 = some (.spawn 0 0) := by
  have hh := hF 6
  simpa only [↓reduceIte, ite_false, show ¬((6 : Nat) = 4) by omega,
    show ¬((6 : Nat) = 5) by omega] using hh

/-- The instruction at address `7` of the preempt table. -/
theorem pm_instr4 {C : Code} (hF : PmInstrTableF C) :
    C.instr 7 = some (.preempt 0) := by
  have hh := hF 7
  simpa only [↓reduceIte, ite_false, show ¬((7 : Nat) = 4) by omega,
    show ¬((7 : Nat) = 5) by omega, show ¬((7 : Nat) = 6) by omega] using hh

/-- The instruction at address `8` of the preempt table. -/
theorem pm_instr5 {C : Code} (hF : PmInstrTableF C) :
    C.instr 8 = some (.const 0 0) := by
  have hh := hF 8
  simpa only [↓reduceIte, ite_false, show ¬((8 : Nat) = 4) by omega,
    show ¬((8 : Nat) = 5) by omega, show ¬((8 : Nat) = 6) by omega,
    show ¬((8 : Nat) = 7) by omega] using hh

/-- The instruction at address `9` of the preempt table. -/
theorem pm_instr6 {C : Code} (hF : PmInstrTableF C) :
    C.instr 9 = some (.send 0 0 0 0 false none) := by
  have hh := hF 9
  simpa only [↓reduceIte, ite_false, show ¬((9 : Nat) = 4) by omega,
    show ¬((9 : Nat) = 5) by omega, show ¬((9 : Nat) = 6) by omega,
    show ¬((9 : Nat) = 7) by omega, show ¬((9 : Nat) = 8) by omega] using hh

/-- The instruction at address `10` of the preempt table. -/
theorem pm_instr7 {C : Code} (hF : PmInstrTableF C) :
    C.instr 10 = some .stop := by
  have hh := hF 10
  simpa only [↓reduceIte, ite_false, show ¬((10 : Nat) = 4) by omega,
    show ¬((10 : Nat) = 5) by omega, show ¬((10 : Nat) = 6) by omega,
    show ¬((10 : Nat) = 7) by omega, show ¬((10 : Nat) = 8) by omega,
    show ¬((10 : Nat) = 9) by omega] using hh

/-- The instruction at address `11` of the preempt table. -/
theorem pm_instr8 {C : Code} (hF : PmInstrTableF C) :
    C.instr 11 = some (.send 0 0 0 0 false none) := by
  have hh := hF 11
  simpa only [↓reduceIte, ite_false, show ¬((11 : Nat) = 4) by omega,
    show ¬((11 : Nat) = 5) by omega, show ¬((11 : Nat) = 6) by omega,
    show ¬((11 : Nat) = 7) by omega, show ¬((11 : Nat) = 8) by omega,
    show ¬((11 : Nat) = 9) by omega, show ¬((11 : Nat) = 10) by omega] using hh

/-- The instruction at address `12` of the preempt table. -/
theorem pm_instr9 {C : Code} (hF : PmInstrTableF C) :
    C.instr 12 = some (.jump 11) := by
  have hh := hF 12
  simpa only [↓reduceIte, ite_false, show ¬((12 : Nat) = 4) by omega,
    show ¬((12 : Nat) = 5) by omega, show ¬((12 : Nat) = 6) by omega,
    show ¬((12 : Nat) = 7) by omega, show ¬((12 : Nat) = 8) by omega,
    show ¬((12 : Nat) = 9) by omega, show ¬((12 : Nat) = 10) by omega,
    show ¬((12 : Nat) = 11) by omega] using hh

/-- The full preempt table, as a function, gives the instruction table. -/
theorem pmInstrTable_of_F {C : Code} (hF : PmInstrTableF C) : PmInstrTable C := by
  intro pc i hi
  by_cases h1 : pc = 4
  · subst h1
    rw [pm_instr1 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inl ⟨rfl, rfl⟩
  by_cases h2 : pc = 5
  · subst h2
    rw [pm_instr2 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  by_cases h3 : pc = 6
  · subst h3
    rw [pm_instr3 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  by_cases h4 : pc = 7
  · subst h4
    rw [pm_instr4 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  by_cases h5 : pc = 8
  · subst h5
    rw [pm_instr5 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  by_cases h6 : pc = 9
  · subst h6
    rw [pm_instr6 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  by_cases h7 : pc = 10
  · subst h7
    rw [pm_instr7 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  by_cases h8 : pc = 11
  · subst h8
    rw [pm_instr8 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
  by_cases h9 : pc = 12
  · subst h9
    rw [pm_instr9 hF] at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))
  · have hh := hF pc
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte, ite_false] at hh
    rw [hh] at hi
    cases hi

/-- An event the preempt appendage builds at context `0` or `2`. -/
def PmTailForm (e : Ev) : Prop :=
  e = .send 0 ⟨2, 0, 2⟩ 0 false none ∨ e = .send 0 ⟨0, 0, 0⟩ 0 false none ∨
  e = .spawn 0 2 0 ∨ (∃ hs shp, e = .preempt 0 2 hs shp) ∨ e = .send 2 ⟨0, 0, 0⟩ 0 false none ∨
  e = .endCtx 0 shp ∨ (∃ d rd, e = .tick 0 d rd) ∨ (∃ d rd, e = .tick 2 d rd) ∨
  (∃ cell w, e = .touch 0 cell w) ∨ ∃ cell w, e = .touch 2 cell w

/-- A built tail event of `p_preempt` has the classified form. -/
theorem pmTailForm_class {qlab : Nat → Nat} {e : Ev} (h : PmTailForm e) :
    PmBEventForm qlab e := by
  rcases h with rfl | rfl | rfl | ⟨hs, rfl⟩ | rfl | rfl | ⟨d, rd, rfl⟩ |
    ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨cell, w, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w,
      rfl⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w,
      rfl⟩)))))))))

/-- No classified or built event of `p_preempt` is a domain switch, and a spawn
    of context `0` names domain `0`, a spawn of context `2` names domain `0`. -/
theorem pmForm_props0 {qlab : Nat → Nat} {e : Ev} (h : PmBEventForm qlab e) :
    (∀ d' shp, e ≠ .switchDomain 0 d' shp) ∧ (∀ c0 d', e = .spawn c0 0 d' → d' = 0) := by
  rcases h with rfl | rfl | rfl | rfl | ⟨hs, rfl⟩ | rfl | ⟨d, rd, rfl⟩ | ⟨d, rd, rfl⟩ |
    ⟨cell, w, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
    exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false,
        show ¬((5 : Nat) = 3) by omega] at hh⟩

/-- No classified or built event of `p_preempt` is a domain switch of context
    `2`, and a spawn of context `2` names domain `0`. -/
theorem pmForm_props2 {qlab : Nat → Nat} {e : Ev} (h : PmBEventForm qlab e) :
    (∀ d' shp, e ≠ .switchDomain 2 d' shp) ∧ (∀ c0 d', e = .spawn c0 2 d' → d' = 0) := by
  rcases h with rfl | rfl | rfl | rfl | ⟨hs, rfl⟩ | rfl | ⟨d, rd, rfl⟩ | ⟨d, rd, rfl⟩ |
    ⟨cell, w, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun c0 d' hh => by simp only [Ev.spawn.injEq] at hh; exact hh.2.2.symm⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩
/-- Tail-form version of `pmForm_props0`. -/
theorem pmTailForm_props0 {e : Ev} (h : PmTailForm e) :
    (∀ d' shp, e ≠ .switchDomain 0 d' shp) ∧ (∀ c0 d', e = .spawn c0 0 d' → d' = 0) :=
  pmForm_props0 (pmTailForm_class (qlab := fun _ => 0) h)

/-- Tail-form version of `pmForm_props2`. -/
theorem pmTailForm_props2 {e : Ev} (h : PmTailForm e) :
    (∀ d' shp, e ≠ .switchDomain 2 d' shp) ∧ (∀ c0 d', e = .spawn c0 2 d' → d' = 0) :=
  pmForm_props2 (pmTailForm_class (qlab := fun _ => 0) h)

/-- `PmBInv0` is preserved by a silent step at the `p_preempt` table. -/
theorem pmBInv0_pres_silent {C : Code} (hInstr : PmInstrTable C) {hw : Hw}
    {x : Execution} {hashf : Nat → Nat → Nat} {n : Nat} :
    ∀ {t t' : TCtl} {ins : Instr} {dm w : Nat}, t.owed = none →
      C.instr t.pc = some ins → Silent x hashf 0 n (t.atJoin C.joinAt) ins t' →
      PmBInv0 t →
      PmBInv0 { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } := by
  intro t t' ins dm w hown hins hs ht
  obtain ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2, hreg0c, howed⟩ := ht
  have htInv : PmBInv0 t := ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2,
    hreg0c, Or.inl ⟨hown, by
      rcases howed with ⟨-, hpc⟩ | ⟨qd, h0, -, -⟩ | ⟨qd, h0, -, -⟩
      · exact hpc
      · rw [h0] at hown
        cases hown
      · rw [h0] at hown
        cases hown⟩⟩
  rcases howed with ⟨-, hpcNone⟩ | ⟨qd, h0, -, -⟩ | ⟨qd, h0, -, -⟩
  · rcases hInstr t.pc ins hins with ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ |
      ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩
    · rw [rins] at hs
      cases hs with
      | const r v =>
        have hpc' : ((t.atJoin C.joinAt).put 0 2 (t.atJoin C.joinAt).ctlLab).next.pc = 5 := by
          show t.pc + 1 = 5
          rw [hpc]
        refine ⟨?_, ?_, ?_, hcap, hcapLab, hmsg, hmsgLab, pmBInv0_atJoin_ctl htInv, ?_, ?_,
          Or.inr (Or.inl ⟨_, rfl, rfl, Or.inl ⟨rins, hpc'⟩⟩)⟩
        · intro r' hr'
          show (if r' = 0 then 2 % 2 ^ 64 else t.reg r') = 0
          rw [if_neg hr']
          exact hregne r' hr'
        · intro r'
          show (if r' = 0 then (t.atJoin C.joinAt).ctlLab else t.lab r') =
            if r' = 0 ∧ ((t.atJoin C.joinAt).put 0 2 (t.atJoin C.joinAt).ctlLab).next.pc = 8
              then 1 <<< 64 else 0
          by_cases hr' : r' = 0
          · subst hr'
            rw [if_pos rfl, if_neg (fun hh => by rw [hpc'] at hh; cases hh.2),
              pmBInv0_atJoin_ctlLab htInv]
          · rw [if_neg hr', hlab r', if_neg (fun hh => hr' hh.1),
              if_neg (fun hh => hr' hh.1)]
        · intro r'
          show (if r' = 0 then false else t.rel r') = false
          by_cases hr' : r' = 0
          · subst hr'
            rw [if_pos rfl]
          · rw [if_neg hr']
            exact hrel r'
        · intro _
          rfl
        · intro hh
          exact absurd hpc' hh.1
    · rw [rins] at hs
      cases hs
    · rw [rins] at hs
      cases hs
    · rw [rins] at hs
      cases hs
    · rw [rins] at hs
      cases hs with
      | const r v =>
        have hpc' : ((t.atJoin C.joinAt).put 0 0 (t.atJoin C.joinAt).ctlLab).next.pc = 9 := by
          show t.pc + 1 = 9
          rw [hpc]
        refine ⟨?_, ?_, ?_, hcap, hcapLab, hmsg, hmsgLab, pmBInv0_atJoin_ctl htInv, ?_, ?_,
          Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rins, hpc'⟩)))⟩)⟩
        · intro r' hr'
          show (if r' = 0 then 0 % 2 ^ 64 else t.reg r') = 0
          rw [if_neg hr']
          exact hregne r' hr'
        · intro r'
          show (if r' = 0 then (t.atJoin C.joinAt).ctlLab else t.lab r') =
            if r' = 0 ∧ ((t.atJoin C.joinAt).put 0 0 (t.atJoin C.joinAt).ctlLab).next.pc = 8
              then 1 <<< 64 else 0
          by_cases hr' : r' = 0
          · subst hr'
            rw [if_pos rfl, if_neg (fun hh => by rw [hpc'] at hh; cases hh.2),
              pmBInv0_atJoin_ctlLab htInv]
          · rw [if_neg hr', hlab r', if_neg (fun hh => hr' hh.1),
              if_neg (fun hh => hr' hh.1)]
        · intro r'
          show (if r' = 0 then false else t.rel r') = false
          by_cases hr' : r' = 0
          · subst hr'
            rw [if_pos rfl]
          · rw [if_neg hr']
            exact hrel r'
        · show (((t.atJoin C.joinAt).put 0 0 (t.atJoin C.joinAt).ctlLab).next.pc = 5 ∨
            ((t.atJoin C.joinAt).put 0 0 (t.atJoin C.joinAt).ctlLab).next.pc = 6 ∨
            ((t.atJoin C.joinAt).put 0 0 (t.atJoin C.joinAt).ctlLab).next.pc = 7) → _
          intro hh
          rw [hpc'] at hh
          rcases hh with h | h | h <;> cases h
        · intro _
          rfl
    · rw [rins] at hs
      cases hs
    · rw [rins] at hs
      cases hs
    · exfalso
      rw [hpc] at hpcNone
      rcases hpcNone with h | h | h | h | h | h | h <;> cases h
    · exfalso
      rw [hpc] at hpcNone
      rcases hpcNone with h | h | h | h | h | h | h <;> cases h
  · rw [h0] at hown
    cases hown
  · rw [h0] at hown
    cases hown


end Gabbro.Core.Goal.M1.Spawn5
