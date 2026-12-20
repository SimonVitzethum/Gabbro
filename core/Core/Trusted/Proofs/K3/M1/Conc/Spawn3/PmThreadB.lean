module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn3.PmThread2B

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-B thread classification of context `0` of `p_preempt` (`pm_thread0_class`):
  by induction on the `Thread` derivations, every event of a context entering at `1`
  whose control keeps `PmBInv0` is allowed, under hardware whose registers do not
  fault. Context `0` runs `const 2; send; spawn 2; preempt 2; const 0; send; stop`:
  register `0` holds `2` at the send, the spawn and the preempt, the preempt leaves
  the count of the victim's distinct handles in it at the phantom label `1 <<< 64`
  at address `5` (any count at this level; the execution classification reads the
  held list off the classified events), and the second `const` clears it. The
  context then stops. This is the `p_spawnjoin` context-`0` classification
  (`sj_thread0_class`) over the `p_preempt` shape.
-/

/-- The control invariant of a context-`0`-shaped thread of `p_preempt`. -/
def PmBInv0 (t : TCtl) : Prop :=
  (∀ r, r ≠ 0 → t.reg r = 0) ∧
  (∀ r, t.lab r = if r = 0 ∧ t.pc = 8 then 1 <<< 64 else 0) ∧
  (∀ r, t.rel r = false) ∧
  (∀ r, t.cap r = noHandle) ∧ (∀ r, t.capLab r = 0) ∧
  (∀ r, t.msg r = none) ∧ (∀ r, t.msgLab r = 0) ∧ t.ctl = [] ∧
  ((t.pc = 5 ∨ t.pc = 6 ∨ t.pc = 7) → t.reg 0 = 2) ∧
  ((t.pc ≠ 5 ∧ t.pc ≠ 6 ∧ t.pc ≠ 7 ∧ t.pc ≠ 8) → t.reg 0 = 0) ∧
  ((t.owed = none ∧ (t.pc = 4 ∨ t.pc = 5 ∨ t.pc = 6 ∨ t.pc = 7 ∨ t.pc = 8 ∨ t.pc = 9 ∨
      t.pc = 10)) ∨
   (∃ p, t.owed = some p ∧ p.ticked = false ∧
     ((p.ins = .const 0 2 ∧ t.pc = 5) ∨
      (p.ins = .send 0 0 0 0 false none ∧ (t.pc = 6 ∨ t.pc = 10)) ∨
      (p.ins = .spawn 0 0 ∧ t.pc = 7) ∨ (p.ins = .preempt 0 ∧ t.pc = 8) ∨
      (p.ins = .const 0 0 ∧ t.pc = 9))) ∨
   (∃ p, t.owed = some p ∧ p.ticked = true ∧
     ((p.ins = .const 0 2 ∧ t.pc = 5) ∨
      (p.ins = .send 0 0 0 0 false none ∧ (t.pc = 6 ∨ t.pc = 10)) ∨
      (p.ins = .spawn 0 0 ∧ t.pc = 7) ∨ (p.ins = .preempt 0 ∧ t.pc = 8) ∨
      (p.ins = .const 0 0 ∧ t.pc = 9))))

/-- An event of a context-`0`-shaped thread of `p_preempt`. -/
def PmAllowedB0Ev (c : Ctx) (e : Ev) : Prop :=
  e = .send c ⟨2, 0, 2⟩ 0 false none ∨ e = .send c ⟨0, 0, 0⟩ 0 false none ∨
  e = .spawn c 2 0 ∨ (∃ hs shp, e = .preempt c 2 hs shp) ∨ (∃ shp, e = .endCtx c shp) ∨
  (∃ d rd, e = .tick c d rd) ∨
  (∃ cell w, e = .touch c cell w) ∨
  (∃ m, e = .recv c m) ∨
  e = .crash ∨
  ∃ pc n cell w sc ds, e = .spec c pc n cell w sc ds ∧
    (pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10)

/-- The starting control of a context entering at `4` keeps `PmBInv0`. -/
theorem pmBInv0_init_gen {C : Code} {c : Ctx} (hentry : C.entry c = 4) :
    PmBInv0 (TCtl.init C c) := by
  have hpcinit : (TCtl.init C c).pc = 4 := hentry
  refine ⟨fun _ _ => rfl, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, rfl, ?_, fun _ => rfl, Or.inl ⟨rfl, Or.inl hpcinit⟩⟩
  · intro r'
    show (0 : Nat) = if r' = 0 ∧ (TCtl.init C c).pc = 8 then 1 <<< 64 else 0
    rw [if_neg (by intro hh; rw [hpcinit] at hh; cases hh.2)]
  · intro hh
    rw [hpcinit] at hh
    rcases hh with h | h | h <;> cases h

/-- At a `PmBInv0` control the open branches are empty after closing at the join. -/
theorem pmBInv0_atJoin_ctl {C : Code} {t : TCtl} (ht : PmBInv0 t) :
    (t.atJoin C.joinAt).ctl = [] := by
  obtain ⟨-, -, -, -, -, -, -, hctl, -, -, -⟩ := ht
  simp only [TCtl.atJoin, hctl, List.filter_nil]

/-- The label of the open control at a `PmBInv0` control after closing at the join
    is zero. -/
theorem pmBInv0_atJoin_ctlLab {C : Code} {t : TCtl} (ht : PmBInv0 t) :
    (t.atJoin C.joinAt).ctlLab = 0 := by
  simp only [TCtl.ctlLab, pmBInv0_atJoin_ctl ht, List.foldl_nil]

/-- Register `0` of a `PmBInv0` control at the send, spawn and preempt addresses
    holds `2`. -/
theorem pmBInv0_reg_two {t : TCtl} (ht : PmBInv0 t)
    (hpc : t.pc = 5 ∨ t.pc = 6 ∨ t.pc = 7) : t.reg 0 = 2 ∧ t.lab 0 = 0 := by
  obtain ⟨-, hlab, -, -, -, -, -, -, hreg2, -, -⟩ := ht
  refine ⟨hreg2 hpc, ?_⟩
  rw [hlab 0]
  exact if_neg (fun hh => by rcases hpc with h | h | h <;> rw [h] at hh <;> cases hh.2)

/-- Register `0` of a `PmBInv0` control away from the value-`2` addresses and the
    preempt result holds `0`, at label `0`. -/
theorem pmBInv0_reg_zero {t : TCtl} (ht : PmBInv0 t)
    (hpc : t.pc ≠ 5 ∧ t.pc ≠ 6 ∧ t.pc ≠ 7 ∧ t.pc ≠ 8) : t.reg 0 = 0 ∧ t.lab 0 = 0 := by
  obtain ⟨-, hlab, -, -, -, -, -, -, -, hreg0, -⟩ := ht
  refine ⟨hreg0 hpc, ?_⟩
  rw [hlab 0]
  exact if_neg (fun hh => hpc.2.2.2 hh.2)

/-- Thread classification for the context-`0` shape of `p_preempt` (`pm_thread0_class`). -/
theorem pm_thread0_class {C : Code} (hInstr : PmInstrTable C)
    (hentry : ∀ c, c ≠ 2 → C.entry c = 4) {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    {c : Ctx} (hc2 : c ≠ 2) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw c t evs → PmBInv0 t →
      ∀ p ∈ evs, PmAllowedB0Ev c p.2 := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ q hq
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht q hq
    obtain ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2, hreg0, howed⟩ := ht
    rcases howed with ⟨-, hpcNone⟩ | ⟨qd, h0, -, -⟩ | ⟨qd, h0, -, -⟩
    · have htInv : PmBInv0 t := ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2,
        hreg0, Or.inl ⟨hown, hpcNone⟩⟩
      rcases hInstr t.pc ins hins with ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ |
        ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩
      · rw [rins] at hs
        cases hs with
        | const r v =>
          have hpc' : ((t.atJoin C.joinAt).put 0 2 (t.atJoin C.joinAt).ctlLab).next.pc = 5 := by
            show t.pc + 1 = 5
            rw [hpc]
          refine ih ⟨?_, ?_, ?_, hcap, hcapLab, hmsg, hmsgLab, pmBInv0_atJoin_ctl htInv, ?_, ?_,
            Or.inr (Or.inl ⟨_, rfl, rfl, Or.inl ⟨rins, hpc'⟩⟩)⟩ q hq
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
          refine ih ⟨?_, ?_, ?_, hcap, hcapLab, hmsg, hmsgLab, pmBInv0_atJoin_ctl htInv, ?_, ?_,
            Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rins, hpc'⟩)))⟩)⟩ q hq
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
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht q hq
    obtain ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2, hreg0c, howed⟩ := ht
    rcases howed with ⟨-, hpcNone⟩ | ⟨qd, h0, -, -⟩ | ⟨qd, h0, -, -⟩
    · have htInv : PmBInv0 t := ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2,
        hreg0c, Or.inl ⟨hown, hpcNone⟩⟩
      rcases hInstr t.pc ins hins with ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ |
        ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        have hreg01 := pmBInv0_reg_two htInv (Or.inl hpc)
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 2 := hreg01.1
        have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := hreg01.2
        have hrel0 : (t.atJoin C.joinAt).rel 0 = false := hrel 0
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = 6 := by
          show t.pc + 1 = 6
          rw [hpc]
        cases hem with
        | send q0 ppay lb ch0 rel auth ai hA =>
          have hai : ai = none := hA
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [PmAllowedB0Ev, hreg0, hlab0, hrel0, pmBInv0_atJoin_ctlLab htInv, hai,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte, joinLabel, Nat.or_zero, hreg01.1]
            exact Or.inl True.intro
          · refine ih ⟨?_, ?_, hrel, hcap, hcapLab, hmsg, hmsgLab, pmBInv0_atJoin_ctl htInv, ?_,
              ?_, Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inl ⟨rins, Or.inl hpc1⟩)⟩)⟩ q hq
            · intro r' hr'
              show t.reg r' = 0
              exact hregne r' hr'
            · intro r'
              show t.lab r' =
                if r' = 0 ∧ (t.atJoin C.joinAt).pc + 1 = 8 then 1 <<< 64 else 0
              rw [hlab r', if_neg (fun hh => by rw [hpc] at hh; cases hh.2),
                if_neg (fun hh => by rw [hpc1] at hh; cases hh.2)]
            · intro _
              show t.reg 0 = 2
              exact hreg01.1
            · intro hh
              exact absurd hpc1 hh.2.1
      · rw [rins] at hem
        have hreg01 := pmBInv0_reg_two htInv (Or.inr (Or.inl hpc))
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 2 := hreg01.1
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = 7 := by
          show t.pc + 1 = 7
          rw [hpc]
        cases hem with
        | spawn r d =>
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [PmAllowedB0Ev, hreg0]
            exact Or.inr (Or.inr (Or.inl True.intro))
          · refine ih ⟨?_, ?_, hrel, hcap, hcapLab, hmsg, hmsgLab, pmBInv0_atJoin_ctl htInv, ?_,
              ?_, Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rins, hpc1⟩))⟩)⟩ q hq
            · intro r' hr'
              show t.reg r' = 0
              exact hregne r' hr'
            · intro r'
              show t.lab r' =
                if r' = 0 ∧ (t.atJoin C.joinAt).pc + 1 = 8 then 1 <<< 64 else 0
              rw [hlab r', if_neg (fun hh => by rw [hpc] at hh; cases hh.2),
                if_neg (fun hh => by rw [hpc1] at hh; cases hh.2)]
            · intro _
              show t.reg 0 = 2
              exact hreg01.1
            · intro hh
              exact absurd hpc1 hh.2.2.1
      · rw [rins] at hem
        have hreg01 := pmBInv0_reg_two htInv (Or.inr (Or.inr hpc))
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 2 := hreg01.1
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = 8 := by
          show t.pc + 1 = 8
          rw [hpc]
        cases hem with
        | preempt r hne hsp hfound hlocks =>
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · rw [hreg0]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
          · refine ih ⟨?_, ?_, ?_, hcap, hcapLab, hmsg, hmsgLab, pmBInv0_atJoin_ctl htInv, ?_, ?_,
              Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rins, hpc1⟩)))⟩)⟩ q hq
            · intro r' hr'
              show (if r' = 0 then
                (distinct (x.heldList (t.reg 0) i)).length % 2 ^ 64
                else t.reg r') = 0
              rw [if_neg hr']
              exact hregne r' hr'
            · intro r'
              show (if r' = 0 then joinLabel (1 <<< 64) (t.atJoin C.joinAt).ctlLab
                else t.lab r') =
                if r' = 0 ∧ (t.atJoin C.joinAt).pc + 1 = 8 then 1 <<< 64 else 0
              by_cases hr' : r' = 0
              · subst hr'
                rw [if_pos rfl, pmBInv0_atJoin_ctlLab htInv, if_pos ⟨rfl, hpc1⟩]
                simp only [joinLabel, Nat.or_zero]
              · rw [if_neg hr', hlab r', if_neg (fun hh => hr' hh.1),
                  if_neg (fun hh => hr' hh.1)]
            · intro r'
              show (if r' = 0 then false else t.rel r') = false
              by_cases hr' : r' = 0
              · subst hr'
                rw [if_pos rfl]
              · rw [if_neg hr']
                exact hrel r'
            · show ((t.atJoin C.joinAt).pc + 1 = 5 ∨ (t.atJoin C.joinAt).pc + 1 = 6 ∨
                (t.atJoin C.joinAt).pc + 1 = 7) → _
              intro hh
              rw [hpc1] at hh
              rcases hh with h | h | h <;> cases h
            · intro hh
              exact absurd hpc1 hh.2.2.2
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        have hpcne : t.pc ≠ 5 ∧ t.pc ≠ 6 ∧ t.pc ≠ 7 ∧ t.pc ≠ 8 := by omega
        have hreg01 := pmBInv0_reg_zero htInv hpcne
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 0 := hreg01.1
        have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := hreg01.2
        have hrel0 : (t.atJoin C.joinAt).rel 0 = false := hrel 0
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = 10 := by
          show t.pc + 1 = 10
          rw [hpc]
        cases hem with
        | send q0 ppay lb ch0 rel auth ai hA =>
          have hai : ai = none := hA
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [PmAllowedB0Ev, hreg0, hlab0, hrel0, pmBInv0_atJoin_ctlLab htInv, hai,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte, joinLabel, Nat.or_zero]
            exact Or.inr (Or.inl True.intro)
          · refine ih ⟨?_, ?_, hrel, hcap, hcapLab, hmsg, hmsgLab, pmBInv0_atJoin_ctl htInv, ?_,
              ?_, Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inl ⟨rins, Or.inr hpc1⟩)⟩)⟩ q hq
            · intro r' hr'
              show t.reg r' = 0
              exact hregne r' hr'
            · intro r'
              show t.lab r' =
                if r' = 0 ∧ (t.atJoin C.joinAt).pc + 1 = 8 then 1 <<< 64 else 0
              rw [hlab r', if_neg (fun hh => by rw [hpc] at hh; cases hh.2),
                if_neg (fun hh => by rw [hpc1] at hh; cases hh.2)]
            · show ((t.atJoin C.joinAt).pc + 1 = 5 ∨ (t.atJoin C.joinAt).pc + 1 = 6 ∨
                (t.atJoin C.joinAt).pc + 1 = 7) → _
              intro hh
              rw [hpc1] at hh
              rcases hh with h | h | h <;> cases h
            · intro _
              show t.reg 0 = 0
              exact hreg01.1
      · rw [rins] at hem
        cases hem
      · exfalso
        rw [hpc] at hpcNone
        rcases hpcNone with h | h | h | h | h | h | h <;> cases h
      · rw [rins] at hem
        cases hem
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @tick t pd i evs hown htk hu _ ih =>
    intro ht q hq
    obtain ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2, hreg0, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, hdisj⟩ | ⟨qd, h0, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : PmBInv0 { t with owed := some { qd with ticked := true } } :=
        ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2, hreg0,
          Or.inr (Or.inr ⟨_, rfl, rfl, hdisj⟩)⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view,
          qd.ins.readsArrival, rfl⟩)))))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t pd i evs hown htk _ ih =>
    intro ht q hq
    obtain ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2, hreg0, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, htk0, -⟩ | ⟨qd, h0, -, hdisj⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : PmBInv0 { t with owed := none } := by
        refine ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2, hreg0,
          Or.inl ⟨rfl, ?_⟩⟩
        show t.pc = 4 ∨ t.pc = 5 ∨ t.pc = 6 ∨ t.pc = 7 ∨ t.pc = 8 ∨ t.pc = 9 ∨ t.pc = 10
        rcases hdisj with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ <;> omega
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩))))))
      · exact ih hsucc q hq
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht q hq
    have ht' := ht
    obtain ⟨-, -, -, -, -, -, -, -, -, -, howed⟩ := ht'
    rcases howed with ⟨-, hpc⟩ | ⟨qd, h0, -, -⟩ | ⟨qd, h0, -, -⟩
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, n,
          hw.timingCell dm, w, sc, ds, rfl, ?_⟩))))))))
        rw [hpcEq]
        exact hpc
      · exact ih ht q hq
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @stop t i evs dm hown hins hdom htail =>
    intro _ q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))
    · rcases htail.1 q hq with ⟨m, hm⟩ | hm | hm
      · rw [hm]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))))))
      · rw [hm]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, false, rfl⟩)))))
      · rw [hm]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro ht q hq
    simp only [List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))
    · rcases htail.1 q hq with ⟨m, hm⟩ | hm | hm
      · rw [hm]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))))))
      · rw [hm]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, false, rfl⟩)))))
      · rw [hm]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))))))
    · exact ih (pmBInv0_init_gen (hentry c hc2)) q hq
  | @answer t i m evs _ ih =>
    intro ht q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))))))
    · exact ih ht q hq
  | @crash t i evs _ ih =>
    intro ht q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))))))
    · exact ih (pmBInv0_init_gen (hentry c hc2)) q hq
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ q _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1
