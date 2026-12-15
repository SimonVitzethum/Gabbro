module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn3.SjRunsB
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.Transfer
public import Core.Trusted.Proofs.K3.B.PortableBSim

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-!
  Invariant preservation and finished-thread appendages at `p_spawnjoin`
  (assignment K3-W6 r5): the `SjBInv0`/`SjBInv1` step preservations the transfer
  of `Transfer.lean` consumes (the component proofs of the classification in
  `Spawn3/SjThreadB.lean`), the event and tail forms, and the appendage of a
  finished thread of context `0` to its next send (or its next single event) and
  of context `1` to its end, with tick and touch values read off the timing-cell
  fold of the prefix list.
-/

/-- Folding one touch on the cell sets the state to its word. -/
theorem cellFold_touch_append {cell : Nat} {L : List Ev} {c w : Nat} :
    cellFold cell (L ++ [Ev.touch c cell w]) = w := by
  show (L ++ [Ev.touch c cell w]).foldl _ 0 = w
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  show ((Ev.touch c cell w).setsCell).elim _ _ = w
  rw [show (Ev.touch c cell w).setsCell = some (cell, w) from rfl]
  exact if_pos rfl

/-- An event the spawnjoin appendage builds at context `0` or `1`. -/
def SjTailForm (e : Ev) : Prop :=
  e = .send 0 ⟨1, 0, 1⟩ 0 false none ∨ e = .spawn 0 1 0 ∨ e = .join 0 1 ∨
  e = .endCtx 1 ∨ (∃ d rd, e = .tick 0 d rd) ∨ (∃ d rd, e = .tick 1 d rd) ∨
  (∃ cell w, e = .touch 0 cell w) ∨ ∃ cell w, e = .touch 1 cell w

/-- A built tail event of `p_spawnjoin` has the classified form. -/
theorem sjTailForm_class {qlab : Nat → Nat} {e : Ev} (h : SjTailForm e) :
    SjBEventForm qlab e := by
  rcases h with rfl | rfl | rfl | rfl | ⟨d, rd, rfl⟩ | ⟨d, rd, rfl⟩ |
    ⟨cell, w, rfl⟩ | ⟨cell, w, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w,
      rfl⟩)))))))

/-- No classified or built event of `p_spawnjoin` is a domain switch, and a spawn
    of context `0` never stands there while a spawn of context `1` names `0`. -/
theorem sjForm_props1 {qlab : Nat → Nat} {e : Ev} (h : SjBEventForm qlab e) :
    (∀ d', e ≠ .switchDomain 1 d') ∧ (∀ c0 d', e = .spawn c0 1 d' → d' = 0) := by
  rcases h with rfl | rfl | rfl | rfl | ⟨d, rd, rfl⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun c0 d' hh => by simp only [Ev.spawn.injEq] at hh; exact hh.2.2.symm⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩
  · exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh, fun _ _ hh => by simp only [reduceCtorEq] at hh⟩

/-- No classified or built event of `p_spawnjoin` is a domain switch of context
    `0`, and no spawn of context `0` stands there. -/
theorem sjForm_props0 {qlab : Nat → Nat} {e : Ev} (h : SjBEventForm qlab e) :
    (∀ d', e ≠ .switchDomain 0 d') ∧ (∀ c0 d', e = .spawn c0 0 d' → d' = 0) := by
  rcases h with rfl | rfl | rfl | rfl | ⟨d, rd, rfl⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;>
    exact ⟨fun _ hh => by simp only [reduceCtorEq] at hh,
      fun _ _ hh => by simp only [Ev.spawn.injEq, reduceCtorEq, false_and, and_false] at hh⟩

/-- Tail-form version of `sjForm_props1`. -/
theorem sjTailForm_props1 {e : Ev} (h : SjTailForm e) :
    (∀ d', e ≠ .switchDomain 1 d') ∧ (∀ c0 d', e = .spawn c0 1 d' → d' = 0) :=
  sjForm_props1 (sjTailForm_class (qlab := fun _ => 0) h)

/-- Tail-form version of `sjForm_props0`. -/
theorem sjTailForm_props0 {e : Ev} (h : SjTailForm e) :
    (∀ d', e ≠ .switchDomain 0 d') ∧ (∀ c0 d', e = .spawn c0 0 d' → d' = 0) :=
  sjForm_props0 (sjTailForm_class (qlab := fun _ => 0) h)

/-- `SjBInv0` is preserved by a silent step at the `p_spawnjoin` table. -/
theorem sjBInv0_pres_silent {C : Code} (hInstr : SjInstrTable C) {hw : Hw}
    {x : Execution} {hashf : Nat → Nat → Nat} {n : Nat} :
    ∀ {t t' : TCtl} {ins : Instr} {dm w : Nat}, t.owed = none →
      C.instr t.pc = some ins → Silent x hashf 0 n (t.atJoin C.joinAt) ins t' →
      SjBInv0 t →
      SjBInv0 { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } := by
  intro t t' ins dm w hown hins hs ht
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
  rcases howed with ⟨-, hpcNone⟩ | ⟨qd, h0, -, -⟩ | ⟨qd, h0, -, -⟩
  · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ |
      ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) :=
      hInstr t.pc ins hins
    · rw [rins] at hs
      cases hs with
      | const r v =>
        have hpc' : ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next.pc = 2 := by
          show t.pc + 1 = 2
          rw [hpc]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          Or.inr (Or.inl ⟨_, rfl, rfl, Or.inl ⟨rins, hpc'⟩⟩)⟩
        · intro r'
          by_cases hr' : r' = 0
          · subst hr'
            show ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next.reg 0 = _
            rw [if_pos ⟨rfl, Or.inl hpc'⟩]
            rfl
          · show ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next.reg r' = _
            rw [if_neg (fun hh => hr' hh.1)]
            show (if r' = 0 then 1 % 2 ^ 64 else t.reg r') = 0
            rw [if_neg hr', hreg r', hpc, if_neg (fun hh => hr' hh.1)]
        · intro r'
          by_cases hr' : r' = 0
          · subst hr'
            show (t.atJoin C.joinAt).ctlLab = 0
            exact sjBInv0_atJoin_ctlLab ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
              hctl, Or.inl ⟨hown, Or.inl hpc⟩⟩
          · show (if r' = 0 then (t.atJoin C.joinAt).ctlLab else t.lab r') = 0
            rw [if_neg hr']
            exact hlab r'
        · intro r'
          by_cases hr' : r' = 0
          · subst hr'
            rfl
          · show (if r' = 0 then false else t.rel r') = false
            rw [if_neg hr']
            exact hrel r'
        · exact hcap
        · exact hcapLab
        · exact hmsg
        · exact hmsgLab
        · exact sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
            Or.inl ⟨hown, Or.inl hpc⟩⟩
    · rw [rins] at hs
      cases hs
    · rw [rins] at hs
      cases hs
    · rw [rins] at hs
      cases hs
    · rw [rins] at hs
      cases hs
    · rw [rins] at hs
      cases hs
    · rw [rins] at hs
      cases hs with
      | jump k =>
        have hreg1 := (sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
          hctl, Or.inl ⟨hown, hpcNone⟩⟩ (by rw [hpc]; exact Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl rfl))))))).1
        refine ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
          sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
            Or.inl ⟨hown, hpcNone⟩⟩,
          Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rins, rfl⟩)))⟩)⟩
        intro r'
        show t.reg r' = _
        rw [hreg1 r']
        by_cases hr' : r' = 0
        · subst hr'
          rw [if_pos rfl, if_pos ⟨rfl,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩]
        · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
    · exfalso
      rw [hpc] at hpcNone
      rcases hpcNone with h | h | h | h | h | h | h | h | h <;> omega
    · rw [rins] at hs
      cases hs
    · rw [rins] at hs
      cases hs with
      | jump k =>
        have hreg1 := (sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
          hctl, Or.inl ⟨hown, hpcNone⟩⟩ (by rw [hpc]; exact Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).1
        refine ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
          sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
            Or.inl ⟨hown, hpcNone⟩⟩,
          Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rins, rfl⟩)))⟩)⟩
        intro r'
        show t.reg r' = _
        rw [hreg1 r']
        by_cases hr' : r' = 0
        · subst hr'
          rw [if_pos rfl, if_pos ⟨rfl,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩]
        · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
  · rw [hown] at h0
    cases h0
  · rw [hown] at h0
    cases h0


/-- `SjBInv0` is preserved by an emitting step at the `p_spawnjoin` table. -/
theorem sjBInv0_pres_emit {C : Code} (hInstr : SjInstrTable C) {hw : Hw}
    {x : Execution} {durF : Instr → Nat} :
    ∀ {t t' : TCtl} {ins : Instr} {e : Ev} {i dm w : Nat}, t.owed = none →
      C.instr t.pc = some ins →
      Emits x hw durF 0 i (t.atJoin C.joinAt) ins e t' → SjBInv0 t →
      SjBInv0 { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } := by
  intro t t' ins e i dm w hown hins hem ht
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
  rcases howed with ⟨-, hpcNone⟩ | ⟨qd, h0, -, -⟩ | ⟨qd, h0, -, -⟩
  · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ |
      ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) :=
      hInstr t.pc ins hins
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      have hreg1 := sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inl ⟨hown, hpcNone⟩⟩ (Or.inl hpc)
      have hpc1 : (t.atJoin C.joinAt).pc + 1 = 3 := by
        show t.pc + 1 = 3
        rw [hpc]
      cases hem
      refine ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
        sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨hown, hpcNone⟩⟩,
        Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inl ⟨rins, Or.inl hpc1⟩)⟩)⟩
      intro r'
      show t.reg r' = _
      rw [hreg1.1 r']
      by_cases hr' : r' = 0
      · subst hr'
        rw [if_pos rfl, if_pos ⟨rfl, by simp only [TCtl.next, TCtl.atJoin]; omega⟩]
      · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
    · rw [rins] at hem
      have hreg1 := sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inl ⟨hown, hpcNone⟩⟩ (Or.inr (Or.inl hpc))
      have hpc1 : (t.atJoin C.joinAt).pc + 1 = 4 := by
        show t.pc + 1 = 4
        rw [hpc]
      cases hem
      refine ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
        sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨hown, hpcNone⟩⟩,
        Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rins, hpc1⟩))⟩)⟩
      intro r'
      show t.reg r' = _
      rw [hreg1.1 r']
      by_cases hr' : r' = 0
      · subst hr'
        rw [if_pos rfl, if_pos ⟨rfl, by simp only [TCtl.next, TCtl.atJoin]; omega⟩]
      · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
    · rw [rins] at hem
      have hreg1 := sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inl ⟨hown, hpcNone⟩⟩ (Or.inr (Or.inr (Or.inl hpc)))
      have hpc1 : (t.atJoin C.joinAt).pc + 1 = 5 := by
        show t.pc + 1 = 5
        rw [hpc]
      cases hem
      refine ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
        sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨hown, hpcNone⟩⟩,
        Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inl ⟨rins, Or.inr (Or.inl hpc1)⟩)⟩)⟩
      intro r'
      show t.reg r' = _
      rw [hreg1.1 r']
      by_cases hr' : r' = 0
      · subst hr'
        rw [if_pos rfl, if_pos ⟨rfl, by simp only [TCtl.next, TCtl.atJoin]; omega⟩]
      · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
    · rw [rins] at hem
      have hreg1 := sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inl ⟨hown, hpcNone⟩⟩ (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
      have hpc1 : (t.atJoin C.joinAt).pc + 1 = 6 := by
        show t.pc + 1 = 6
        rw [hpc]
      cases hem
      refine ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
        sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨hown, hpcNone⟩⟩,
        Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rins, hpc1⟩)))⟩)⟩
      intro r'
      show t.reg r' = _
      rw [hreg1.1 r']
      by_cases hr' : r' = 0
      · subst hr'
        rw [if_pos rfl, if_pos ⟨rfl, by simp only [TCtl.next, TCtl.atJoin]; omega⟩]
      · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
    · rw [rins] at hem
      have hreg1 := sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inl ⟨hown, hpcNone⟩⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))
      have hpc1 : (t.atJoin C.joinAt).pc + 1 = 7 := by
        show t.pc + 1 = 7
        rw [hpc]
      cases hem
      refine ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
        sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨hown, hpcNone⟩⟩,
        Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inl ⟨rins,
          Or.inr (Or.inr (Or.inl hpc1))⟩)⟩)⟩
      intro r'
      show t.reg r' = _
      rw [hreg1.1 r']
      by_cases hr' : r' = 0
      · subst hr'
        rw [if_pos rfl, if_pos ⟨rfl, by simp only [TCtl.next, TCtl.atJoin]; omega⟩]
      · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
    · rw [rins] at hem
      cases hem
    · exfalso
      rw [hpc] at hpcNone
      rcases hpcNone with h | h | h | h | h | h | h | h | h <;> omega
    · rw [rins] at hem
      have hreg1 := sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inl ⟨hown, hpcNone⟩⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))
      have hpc1 : (t.atJoin C.joinAt).pc + 1 = 10 := by
        show t.pc + 1 = 10
        rw [hpc]
      cases hem
      refine ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
        sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨hown, hpcNone⟩⟩,
        Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inl ⟨rins,
          Or.inr (Or.inr (Or.inr hpc1))⟩)⟩)⟩
      intro r'
      show t.reg r' = _
      rw [hreg1.1 r']
      by_cases hr' : r' = 0
      · subst hr'
        rw [if_pos rfl, if_pos ⟨rfl, by simp only [TCtl.next, TCtl.atJoin]; omega⟩]
      · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
    · rw [rins] at hem
      cases hem
  · rw [hown] at h0
    cases h0
  · rw [hown] at h0
    cases h0

/-- `SjBInv0` is preserved by the tick of an owed instruction. -/
theorem sjBInv0_pres_tick {t : TCtl} {p : Pending} (hown : t.owed = some p)
    (htk : p.ticked = false) (ht : SjBInv0 t) :
    SjBInv0 { t with owed := some { p with ticked := true } } := by
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
  rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, hdisj⟩ | ⟨qd, h0, htk0, -⟩
  · rw [h0] at hown
    cases hown
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
      Or.inr (Or.inr ⟨_, rfl, rfl, hdisj⟩)⟩
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk

/-- `SjBInv0` is preserved by the touch of an owed instruction. -/
theorem sjBInv0_pres_touch {t : TCtl} {p : Pending} (hown : t.owed = some p)
    (htk : p.ticked = true) (ht : SjBInv0 t) :
    SjBInv0 { t with owed := none } := by
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
  rcases howed with ⟨h0, -⟩ | ⟨qd, h0, htk0, -⟩ | ⟨qd, h0, -, hdisj⟩
  · rw [h0] at hown
    cases hown
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    refine ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, Or.inl ⟨rfl, ?_⟩⟩
    show t.pc = 1 ∨ t.pc = 2 ∨ t.pc = 3 ∨ t.pc = 4 ∨ t.pc = 5 ∨ t.pc = 6 ∨ t.pc = 7 ∨
      t.pc = 9 ∨ t.pc = 10
    rcases hdisj with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ <;> omega

/-- `SjBInv1` admits no silent step at the `p_spawnjoin` table: its control
    stands at the stop. -/
theorem sjBInv1_pres_silent {C : Code} (hInstr : SjInstrTable C) {hw : Hw}
    {x : Execution} {hashf : Nat → Nat → Nat} {n : Nat} :
    ∀ {t t' : TCtl} {ins : Instr} {dm w : Nat}, t.owed = none →
      C.instr t.pc = some ins → Silent x hashf 1 n (t.atJoin C.joinAt) ins t' →
      SjBInv1 t →
      SjBInv1 { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } := by
  intro t t' ins dm w hown hins hs ht
  have hpc8 : t.pc = 8 := ht.2.2.2.2.2.2.2.2.1
  rw [hpc8] at hins
  rcases hInstr 8 ins hins with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
    ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · subst h
    cases hs
  · omega
  · omega

/-- `SjBInv1` admits no emitting step at the `p_spawnjoin` table. -/
theorem sjBInv1_pres_emit {C : Code} (hInstr : SjInstrTable C) {hw : Hw}
    {x : Execution} {durF : Instr → Nat} :
    ∀ {t t' : TCtl} {ins : Instr} {e : Ev} {i dm w : Nat}, t.owed = none →
      C.instr t.pc = some ins →
      Emits x hw durF 1 i (t.atJoin C.joinAt) ins e t' → SjBInv1 t →
      SjBInv1 { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } := by
  intro t t' ins e i dm w hown hins hem ht
  have hpc8 : t.pc = 8 := ht.2.2.2.2.2.2.2.2.1
  rw [hpc8] at hins
  rcases hInstr 8 ins hins with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
    ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · subst h
    cases hem
  · omega
  · omega

/-- `SjBInv1` owes no tick: its preservation is vacuous. -/
theorem sjBInv1_pres_tick {t : TCtl} {p : Pending} (hown : t.owed = some p)
    (ht : SjBInv1 t) :
    SjBInv1 { t with owed := some { p with ticked := true } } := by
  have hnone : t.owed = none := ht.2.2.2.2.2.2.2.2.2
  rw [hnone] at hown
  cases hown

/-- `SjBInv1` owes no touch: its preservation is vacuous. -/
theorem sjBInv1_pres_touch {t : TCtl} {p : Pending} (hown : t.owed = some p)
    (ht : SjBInv1 t) :
    SjBInv1 { t with owed := none } := by
  have hnone : t.owed = none := ht.2.2.2.2.2.2.2.2.2
  rw [hnone] at hown
  cases hown

end Gabbro.Core.Goal.M1.Spawn5
