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


/-- The full instruction table of the `p_spawnjoin` shape, as a function. -/
def SjInstrTableF (C : Code) : Prop :=
  ∀ pc, C.instr pc =
    if pc = 1 then some (.const 0 1)
    else if pc = 2 then some (.send 0 0 0 0 false none)
    else if pc = 3 then some (.spawn 0 0)
    else if pc = 4 then some (.send 0 0 0 0 false none)
    else if pc = 5 then some (.join 0)
    else if pc = 6 then some (.send 0 0 0 0 false none)
    else if pc = 7 then some (.jump 9)
    else if pc = 8 then some .stop
    else if pc = 9 then some (.send 0 0 0 0 false none)
    else if pc = 10 then some (.jump 9) else none


/-- The instruction at address `2` of the spawnjoin table. -/
theorem sj_instr2 {C : Code} (hF : SjInstrTableF C) :
    C.instr 2 = some (.send 0 0 0 0 false none) := by
  have hh := hF 2
  simpa only [↓reduceIte, ite_false, show ¬((2 : Nat) = 1) by omega] using hh

/-- The instruction at address `4` of the spawnjoin table. -/
theorem sj_instr4 {C : Code} (hF : SjInstrTableF C) :
    C.instr 4 = some (.send 0 0 0 0 false none) := by
  have hh := hF 4
  simpa only [↓reduceIte, ite_false, show ¬((4 : Nat) = 1) by omega,
    show ¬((4 : Nat) = 2) by omega, show ¬((4 : Nat) = 3) by omega] using hh

/-- The instruction at address `6` of the spawnjoin table. -/
theorem sj_instr6 {C : Code} (hF : SjInstrTableF C) :
    C.instr 6 = some (.send 0 0 0 0 false none) := by
  have hh := hF 6
  simpa only [↓reduceIte, ite_false, show ¬((6 : Nat) = 1) by omega,
    show ¬((6 : Nat) = 2) by omega, show ¬((6 : Nat) = 3) by omega,
    show ¬((6 : Nat) = 4) by omega, show ¬((6 : Nat) = 5) by omega] using hh

/-- The instruction at address `9` of the spawnjoin table. -/
theorem sj_instr9 {C : Code} (hF : SjInstrTableF C) :
    C.instr 9 = some (.send 0 0 0 0 false none) := by
  have hh := hF 9
  simpa only [↓reduceIte, ite_false, show ¬((9 : Nat) = 1) by omega,
    show ¬((9 : Nat) = 2) by omega, show ¬((9 : Nat) = 3) by omega,
    show ¬((9 : Nat) = 4) by omega, show ¬((9 : Nat) = 5) by omega,
    show ¬((9 : Nat) = 6) by omega, show ¬((9 : Nat) = 7) by omega,
    show ¬((9 : Nat) = 8) by omega] using hh

/-- The send of an invariant control emits the plain sending event. -/
theorem sj_emits_send {C : Code} {hw : Hw} {z : Execution} {t : TCtl}
    (ht : SjBInv0 t) (hpc : t.pc = 2 ∨ t.pc = 4 ∨ t.pc = 6 ∨ t.pc = 9) (i w : Nat) :
    Emits z hw (fun ins' => hw.dur ins' w (t.view ins')) 0 i (t.atJoin C.joinAt)
      (.send 0 0 0 0 false none) (.send 0 ⟨1, 0, 1⟩ 0 false none)
      ((t.atJoin C.joinAt).next) := by
  have hreg1 := sjBInv0_reg_one ht (by rcases hpc with h | h | h | h <;> omega)
  have hctlLab : (t.atJoin C.joinAt).ctlLab = 0 := sjBInv0_atJoin_ctlLab ht
  obtain ⟨hreg, hlab, hrel, -, -, -, -, -, -⟩ := ht
  have hreg0 : (t.atJoin C.joinAt).reg 0 = 1 := hreg1.2.1
  have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := hreg1.2.2
  have hrel0 : (t.atJoin C.joinAt).rel 0 = false := hrel 0
  have hem := Emits.send (x := z) (hw := hw)
    (dur := fun ins' => hw.dur ins' w (t.view ins')) (c := 0) (i := i)
    (t := t.atJoin C.joinAt) 0 0 0 0 false none none rfl
  simpa only [hreg0, hlab0, hrel0, hctlLab, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, ite_false, joinLabel, Nat.or_zero, Nat.zero_or] using hem

/-- Context `0` is in domain `0` in an execution built from classified events
    of `p_spawnjoin` followed by built tail events. -/
theorem sj_domainAt_append {L tail : List Ev} {dom0 : Ctx → Nat}
    {dur : Option (Nat × Nat)} {qlab : Nat → Nat} (hdom0 : dom0 0 = 0)
    (hL : ∀ e ∈ L, SjBEventForm qlab e) (htail : ∀ e ∈ tail, SjTailForm e) (i : Nat) :
    (Execution.ofList (L ++ tail) dom0 dur).DomainAt 0 i 0 := by
  refine domainAt_ofList_spawn0 hdom0 (fun e he => ?_) i
  rcases List.mem_append.mp he with h | h
  · exact sjForm_props0 (hL e h)
  · exact sjTailForm_props0 (htail e h)

/-- From a control standing at a send owing nothing, the send event alone extends
    the thread by one event. -/
theorem sj0_thread_append_send1 {C : Code} (hInstrF : SjInstrTableF C)
    {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0) {dur : Option (Nat × Nat)}
    {L : List Ev} {qlab : Nat → Nat} (hL : ∀ e ∈ L, SjBEventForm qlab e)
    {hw : Hw} {t : TCtl} (ht : SjBInv0 t)
    (hpc : t.pc = 2 ∨ t.pc = 4 ∨ t.pc = 6 ∨ t.pc = 9) (h0 : t.owed = none) :
    Thread (Execution.ofList (L ++ [.send 0 ⟨1, 0, 1⟩ 0 false none]) dom0 dur)
      C hw 0 t (idxList L.length [.send 0 ⟨1, 0, 1⟩ 0 false none]) := by
  have hins : C.instr t.pc = some (.send 0 0 0 0 false none) := by
    rcases hpc with h | h | h | h <;> rw [h]
    · exact sj_instr2 hInstrF
    · exact sj_instr4 hInstrF
    · exact sj_instr6 hInstrF
    · exact sj_instr9 hInstrF
  have htail : ∀ e ∈ [.send 0 ⟨1, 0, 1⟩ 0 false none], SjTailForm e := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact Or.inl rfl
  exact Thread.emit 0 0 h0 hins (sj_emits_send ht hpc L.length 0)
    (sj_domainAt_append hdom0 hL htail _) (Thread.done _)

/-- From a control standing at a send owing nothing, the send with its tick and
    touch extends the thread. -/
theorem sj0_thread_append_send {C : Code} (hInstrF : SjInstrTableF C)
    {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0) {dur : Option (Nat × Nat)}
    {L : List Ev} {qlab : Nat → Nat} (hL : ∀ e ∈ L, SjBEventForm qlab e)
    {hw : Hw} {t : TCtl} (ht : SjBInv0 t)
    (hpc : t.pc = 2 ∨ t.pc = 4 ∨ t.pc = 6 ∨ t.pc = 9) (h0 : t.owed = none) :
    ∃ tickEv touchEv,
      Thread (Execution.ofList (L ++ [.send 0 ⟨1, 0, 1⟩ 0 false none, tickEv, touchEv])
        dom0 dur) C hw 0 t
        (idxList L.length [.send 0 ⟨1, 0, 1⟩ 0 false none, tickEv, touchEv]) ∧
      tickEv = .tick 0 (hw.dur (.send 0 0 0 0 false none)
        (cellFold (hw.timingCell 0) L) (t.view (.send 0 0 0 0 false none)))
        (Instr.send 0 0 0 0 false none).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))) := by
  refine ⟨.tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
      (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
    .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
      (.send 0 0 0 0 false none)
      (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))), ?_, rfl, rfl⟩
  have htail : ∀ e ∈ [.send 0 ⟨1, 0, 1⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))], SjTailForm e := by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
  have hins : C.instr t.pc = some (.send 0 0 0 0 false none) := by
    rcases hpc with h | h | h | h <;> rw [h]
    · exact sj_instr2 hInstrF
    · exact sj_instr4 hInstrF
    · exact sj_instr6 hInstrF
    · exact sj_instr9 hInstrF
  have huarch1 : (Execution.ofList (L ++ [.send 0 ⟨1, 0, 1⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur).uarchAt
      (L.length + 1) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h1 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.send 0 ⟨1, 0, 1⟩ 0 false none,
        .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
          (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
          (.send 0 0 0 0 false none)
          (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) 1
      (hw.timingCell 0)
    rw [h1]
    exact cellFold_append_single_none rfl
  refine Thread.emit (x := Execution.ofList (L ++ [.send 0 ⟨1, 0, 1⟩ 0 false none, .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L) (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival, .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.send 0 0 0 0 false none) (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur) (code := C) (hw := hw) (c := 0) (t := t) (t' := (t.atJoin C.joinAt).next) (ins := .send 0 0 0 0 false none) (i := L.length) (e := .send 0 ⟨1, 0, 1⟩ 0 false none) 0
    (sj_emits_send ht hpc L.length _) (sj_domainAt_append (dur := dur) hdom0 hL htail _) ?_
  have huarch2 : (Execution.ofList (L ++ [.send 0 ⟨1, 0, 1⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))])
      dom0 dur).uarchAt (L.length + 2) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := by
    have h2 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [.send 0 ⟨1, 0, 1⟩ 0 false none,
        .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
          (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
        .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
          (.send 0 0 0 0 false none)
          (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) 2
      (hw.timingCell 0)
    rw [h2]
    exact cellFold_append_none (mid := [.send 0 ⟨1, 0, 1⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival])
      (fun e he => by
        rcases List.mem_cons.mp he with rfl | h2
        · rfl
        · rw [List.mem_singleton] at h2
          subst h2
          rfl)
  have hderTouch : Thread (Execution.ofList (L ++ [.send 0 ⟨1, 0, 1⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur)
      C hw 0
      { (t.atJoin C.joinAt).next with owed := some (Pending.mk
            (.send 0 0 0 0 false none) (t.view (.send 0 0 0 0 false none))
            (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))
            (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) }
      [(L.length + 2, .touch 0 (hw.timingCell 0)
        (hw.touch ((Execution.ofList (L ++ [.send 0 ⟨1, 0, 1⟩ 0 false none,
          .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
            (t.view (.send 0 0 0 0 false none)))
            (Instr.send 0 0 0 0 false none).readsArrival,
          .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
            (.send 0 0 0 0 false none)
            (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur).uarchAt
          (L.length + 2) (hw.timingCell 0)) (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))))] := by
    refine Thread.touch (p := Pending.mk (.send 0 0 0 0 false none)
      (t.view (.send 0 0 0 0 false none))
      (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) rfl rfl (Thread.done _)
  have heqTouch : hw.touch ((Execution.ofList (L ++ [.send 0 ⟨1, 0, 1⟩ 0 false none,
      .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L)
        (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival,
      .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (.send 0 0 0 0 false none)
        (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur).uarchAt
      (L.length + 2) (hw.timingCell 0)) (.send 0 0 0 0 false none)
      (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)) =
      hw.touch (cellFold (hw.timingCell 0) L) (.send 0 0 0 0 false none)
      (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)) := by
    rw [huarch2]
  rw [heqTouch] at hderTouch
  refine Thread.emit 0
    (cellFold (hw.timingCell 0) L) h0 hins
    (sj_emits_send (hw := hw) (z := Execution.ofList (L ++ [.send 0 ⟨1, 0, 1⟩ 0 false none, .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L) (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival, .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.send 0 0 0 0 false none) (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur) ht hpc L.length (cellFold (hw.timingCell 0) L))
    (sj_domainAt_append (dur := dur) hdom0 hL htail _) ?_
  show Thread (Execution.ofList (L ++ [.send 0 ⟨1, 0, 1⟩ 0 false none, .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L) (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival, .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.send 0 0 0 0 false none) (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur) C hw 0
    { (t.atJoin C.joinAt).next with owed := some (Pending.mk (.send 0 0 0 0 false none)
      (t.view (.send 0 0 0 0 false none)) (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) false) }
    [(L.length + 1, .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L) (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival), (L.length + 2, .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.send 0 0 0 0 false none) (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))))]
  refine Thread.tick (p := ⟨.send 0 0 0 0 false none, t.view (.send 0 0 0 0 false none),
    t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none), hw.timingCell 0,
    cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch1 ?_
  show Thread (Execution.ofList (L ++ [.send 0 ⟨1, 0, 1⟩ 0 false none, .tick 0 (hw.dur (.send 0 0 0 0 false none) (cellFold (hw.timingCell 0) L) (t.view (.send 0 0 0 0 false none))) (Instr.send 0 0 0 0 false none).readsArrival, .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.send 0 0 0 0 false none) (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none)))]) dom0 dur) C hw 0
    { (t.atJoin C.joinAt).next with owed := some (Pending.mk (.send 0 0 0 0 false none)
      (t.view (.send 0 0 0 0 false none)) (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))
      (hw.timingCell 0) (cellFold (hw.timingCell 0) L) true) }
    [(L.length + 2, .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L) (.send 0 0 0 0 false none) (t.touchOf (t.atJoin C.joinAt).next (.send 0 0 0 0 false none))))]
  exact hderTouch

end Gabbro.Core.Goal.M1.Spawn5
