module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.RunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-B thread classification at `p_spawnjoin` (assignment K3-W6), by induction on the
  `Thread` derivations, building on the control invariant `SjBInv0` of `Spawn2/RunsB.lean`:
  a context other than `1` starts at address `1` and runs the context-`0` shape
  (`const 1; send; spawn 1; send; join 1; send; jump` into its sending tail), and context `1`
  starts at its `stop` at address `8` and only ends (with the tick and touch its stop owes,
  answers, transient runs and crashes). The instruction table is a hypothesis on the code, so
  the classification is over any code with the `p_spawnjoin` shape.
-/

/-- The instruction table of the `p_spawnjoin` shape, as a hypothesis on a code. -/
def SjInstrTable (C : Code) : Prop :=
  ∀ pc i, C.instr pc = some i →
    (pc = 4 ∧ i = .const 0 1) ∨ (pc = 5 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 6 ∧ i = .spawn 0 0) ∨ (pc = 7 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 8 ∧ i = .join 0) ∨ (pc = 9 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 10 ∧ i = .jump 12) ∨ (pc = 11 ∧ i = .stop) ∨
    (pc = 12 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 13 ∧ i = .jump 12)

/-- The starting control of a context entering at `4` keeps `SjBInv0`. -/
theorem sjBInv0_init_gen {C : Code} {c : Ctx} (hentry : C.entry c = 4) :
    SjBInv0 (TCtl.init C c) := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl, Or.inl ⟨rfl, Or.inl hentry⟩⟩
  intro r'
  show (0 : Nat) = if r' = 0 ∧ ((TCtl.init C c).pc = 5 ∨ (TCtl.init C c).pc = 6 ∨
      (TCtl.init C c).pc = 7 ∨ (TCtl.init C c).pc = 8 ∨ (TCtl.init C c).pc = 9 ∨
      (TCtl.init C c).pc = 10 ∨ (TCtl.init C c).pc = 12 ∨ (TCtl.init C c).pc = 13) then 1 else 0
  rw [if_neg (by
    intro hh
    have hpc1 : (TCtl.init C c).pc = 4 := hentry
    rw [hpc1] at hh
    rcases hh.2 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega)]

/-- The control invariant of a context-`1`-shaped thread of `p_spawnjoin`: every register,
    label, flag, handle and message register is empty and zero, no open branch, the program
    counter stands at the `stop` at address `11`, and nothing is owed. -/
def SjBInv1 (t : TCtl) : Prop :=
  (∀ r, t.reg r = 0) ∧ (∀ r, t.lab r = 0) ∧ (∀ r, t.rel r = false) ∧
  (∀ r, t.cap r = noHandle) ∧ (∀ r, t.capLab r = 0) ∧
  (∀ r, t.msg r = none) ∧ (∀ r, t.msgLab r = 0) ∧ t.ctl = [] ∧ t.pc = 11 ∧ t.owed = none

/-- An event of a context-`1`-shaped thread of `p_spawnjoin`: its end, the tick and touch its
    stop owes, an answer, a crash, or a transient run at its stop. -/
def SjAllowedB1Ev (c : Ctx) (e : Ev) : Prop :=
  (∃ shp, e = .endCtx c shp) ∨ (∃ d rd, e = .tick c d rd) ∨ (∃ cell w, e = .touch c cell w) ∨
  (∃ m, e = .recv c m) ∨ e = .crash ∨
  ∃ pc n cell w sc ds, e = .spec c pc n cell w sc ds ∧ pc = 11

/-- The starting control of a context entering at `11` keeps `SjBInv1`. -/
theorem sjBInv1_init_gen {C : Code} {c : Ctx} (hentry : C.entry c = 11) :
    SjBInv1 (TCtl.init C c) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl, hentry, rfl⟩

/-- At a `SjBInv0` control the open branches are empty after closing at the join. -/
theorem sjBInv0_atJoin_ctl {C : Code} {t : TCtl} (ht : SjBInv0 t) :
    (t.atJoin C.joinAt).ctl = [] := by
  obtain ⟨-, -, -, -, -, -, -, hctl, -⟩ := ht
  simp only [TCtl.atJoin, hctl, List.filter_nil]

/-- The label of the open control at a `SjBInv0` control after closing at the join is zero. -/
theorem sjBInv0_atJoin_ctlLab {C : Code} {t : TCtl} (ht : SjBInv0 t) :
    (t.atJoin C.joinAt).ctlLab = 0 := by
  simp only [TCtl.ctlLab, sjBInv0_atJoin_ctl ht, List.foldl_nil]

/-- A `SjBInv0` control never stands at the `stop` of context `1`. -/
theorem sjBInv0_pc_ne11 {t : TCtl} (ht : SjBInv0 t) : t.pc ≠ 11 := by
  obtain ⟨-, -, -, -, -, -, -, -, howed⟩ := ht
  intro h8
  rcases howed with ⟨-, h⟩ | ⟨qd, -, -, h⟩ | ⟨qd, -, -, h⟩
  · omega
  · rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  · rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- The register file of a `SjBInv0` control standing at a value-`1` address: register `0`
    holds `1` and every other register is zero. -/
theorem sjBInv0_reg_one {t : TCtl} (ht : SjBInv0 t)
    (hpc : t.pc = 5 ∨ t.pc = 6 ∨ t.pc = 7 ∨ t.pc = 8 ∨ t.pc = 9 ∨ t.pc = 10 ∨ t.pc = 12 ∨
      t.pc = 13) :
    (∀ r, t.reg r = if r = 0 then 1 else 0) ∧ t.reg 0 = 1 ∧ t.lab 0 = 0 := by
  obtain ⟨hreg, hlab, -⟩ := ht
  refine ⟨?_, ?_, hlab 0⟩
  · intro r
    rw [hreg r]
    by_cases hr : r = 0
    · subst hr
      rw [if_pos ⟨rfl, hpc⟩, if_pos rfl]
    · rw [if_neg (fun hh => hr hh.1), if_neg hr]
  · rw [hreg 0, if_pos ⟨rfl, hpc⟩]

/-- Thread classification for the context-`0` shape of `p_spawnjoin` (`sj_thread0_class`):
    by induction on the thread derivation, every event of a context entering at `4` whose
    control keeps `SjBInv0` is allowed, under hardware whose registers do not fault. The
    `stop` at address `11` never stands at a `SjBInv0` control. -/
theorem sj_thread0_class {C : Code} (hInstr : SjInstrTable C)
    (hentry : ∀ c, c ≠ 1 → C.entry c = 4) {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    {c : Ctx} (hc1 : c ≠ 1) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw c t evs → SjBInv0 t →
      ∀ p ∈ evs, SjAllowedB0Ev c p.2 := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ q hq
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, hpcNone⟩ | ⟨qd, h0, -, -⟩ | ⟨qd, h0, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ |
        ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) :=
        hInstr t.pc ins hins
      · rw [rins] at hs
        cases hs with
        | const r v =>
          have hpc' : ((t.atJoin C.joinAt).put 0 1 (t.atJoin C.joinAt).ctlLab).next.pc = 5 := by
            show t.pc + 1 = 5
            rw [hpc]
          refine ih ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            Or.inr (Or.inl ⟨_, rfl, rfl, Or.inl ⟨rins, hpc'⟩⟩)⟩ q hq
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
              exact sjBInv0_atJoin_ctlLab ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
                Or.inl ⟨hown, Or.inl hpc⟩⟩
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
          have hreg1 := (sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
            Or.inl ⟨hown, hpcNone⟩⟩ (by rw [hpc]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl rfl))))))).1
          refine ih ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
            sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
              Or.inl ⟨hown, hpcNone⟩⟩,
            Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rins, rfl⟩)))⟩)⟩ q hq
          · intro r'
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
          have hreg1 := (sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
            Or.inl ⟨hown, hpcNone⟩⟩ (by rw [hpc]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr rfl)))))))).1
          refine ih ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
            sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
              Or.inl ⟨hown, hpcNone⟩⟩,
            Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rins, rfl⟩)))⟩)⟩ q hq
          · intro r'
            show t.reg r' = _
            rw [hreg1 r']
            by_cases hr' : r' = 0
            · subst hr'
              rw [if_pos rfl, if_pos ⟨rfl,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩]
            · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht q hq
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
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 1 := hreg1.2.1
        have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := hreg1.2.2
        have hrel0 : (t.atJoin C.joinAt).rel 0 = false := hrel 0
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = 6 := by
          show t.pc + 1 = 6
          rw [hpc]
        cases hem with
        | send q0 ppay lb ch0 rel auth ai hA =>
          have hai : ai = none := hA
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [SjAllowedB0Ev, hreg0, hlab0, hrel0,
              sjBInv0_atJoin_ctlLab ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
                Or.inl ⟨hown, hpcNone⟩⟩, hai, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              joinLabel, Nat.or_zero]
            exact Or.inl True.intro
          · refine ih ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
              sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
                Or.inl ⟨hown, hpcNone⟩⟩,
              Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inl ⟨rins, Or.inl hpc1⟩)⟩)⟩ q hq
            · intro r'
              show t.reg r' = _
              rw [hreg1.1 r']
              by_cases hr' : r' = 0
              · subst hr'
                rw [if_pos rfl, if_pos ⟨rfl, by simp only [TCtl.next, TCtl.atJoin]; omega⟩]
              · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
      · rw [rins] at hem
        have hreg1 := sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨hown, hpcNone⟩⟩ (Or.inr (Or.inl hpc))
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 1 := hreg1.2.1
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = 7 := by
          show t.pc + 1 = 7
          rw [hpc]
        cases hem with
        | spawn r d =>
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [SjAllowedB0Ev, hreg0]
            exact Or.inr (Or.inl True.intro)
          · refine ih ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
              sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
                Or.inl ⟨hown, hpcNone⟩⟩,
              Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rins, hpc1⟩))⟩)⟩ q hq
            · intro r'
              show t.reg r' = _
              rw [hreg1.1 r']
              by_cases hr' : r' = 0
              · subst hr'
                rw [if_pos rfl, if_pos ⟨rfl, by simp only [TCtl.next, TCtl.atJoin]; omega⟩]
              · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
      · rw [rins] at hem
        have hreg1 := sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨hown, hpcNone⟩⟩ (Or.inr (Or.inr (Or.inl hpc)))
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 1 := hreg1.2.1
        have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := hreg1.2.2
        have hrel0 : (t.atJoin C.joinAt).rel 0 = false := hrel 0
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = 8 := by
          show t.pc + 1 = 8
          rw [hpc]
        cases hem with
        | send q0 ppay lb ch0 rel auth ai hA =>
          have hai : ai = none := hA
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [SjAllowedB0Ev, hreg0, hlab0, hrel0,
              sjBInv0_atJoin_ctlLab ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
                Or.inl ⟨hown, hpcNone⟩⟩, hai, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              joinLabel, Nat.or_zero]
            exact Or.inl True.intro
          · refine ih ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
              sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
                Or.inl ⟨hown, hpcNone⟩⟩,
              Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inl ⟨rins, Or.inr (Or.inl hpc1)⟩)⟩)⟩ q hq
            · intro r'
              show t.reg r' = _
              rw [hreg1.1 r']
              by_cases hr' : r' = 0
              · subst hr'
                rw [if_pos rfl, if_pos ⟨rfl, by simp only [TCtl.next, TCtl.atJoin]; omega⟩]
              · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
      · rw [rins] at hem
        have hreg1 := sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨hown, hpcNone⟩⟩ (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 1 := hreg1.2.1
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = 9 := by
          show t.pc + 1 = 9
          rw [hpc]
        cases hem with
        | join r =>
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [SjAllowedB0Ev, hreg0]
            exact Or.inr (Or.inr (Or.inl True.intro))
          · refine ih ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
              sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
                Or.inl ⟨hown, hpcNone⟩⟩,
              Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rins, hpc1⟩)))⟩)⟩ q hq
            · intro r'
              show t.reg r' = _
              rw [hreg1.1 r']
              by_cases hr' : r' = 0
              · subst hr'
                rw [if_pos rfl, if_pos ⟨rfl, by simp only [TCtl.next, TCtl.atJoin]; omega⟩]
              · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
      · rw [rins] at hem
        have hreg1 := sjBInv0_reg_one ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨hown, hpcNone⟩⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 1 := hreg1.2.1
        have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := hreg1.2.2
        have hrel0 : (t.atJoin C.joinAt).rel 0 = false := hrel 0
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = 10 := by
          show t.pc + 1 = 10
          rw [hpc]
        cases hem with
        | send q0 ppay lb ch0 rel auth ai hA =>
          have hai : ai = none := hA
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [SjAllowedB0Ev, hreg0, hlab0, hrel0,
              sjBInv0_atJoin_ctlLab ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
                Or.inl ⟨hown, hpcNone⟩⟩, hai, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              joinLabel, Nat.or_zero]
            exact Or.inl True.intro
          · refine ih ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
              sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
                Or.inl ⟨hown, hpcNone⟩⟩,
              Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inl ⟨rins,
                Or.inr (Or.inr (Or.inl hpc1))⟩)⟩)⟩ q hq
            · intro r'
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
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 1 := hreg1.2.1
        have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := hreg1.2.2
        have hrel0 : (t.atJoin C.joinAt).rel 0 = false := hrel 0
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = 13 := by
          show t.pc + 1 = 13
          rw [hpc]
        cases hem with
        | send q0 ppay lb ch0 rel auth ai hA =>
          have hai : ai = none := hA
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [SjAllowedB0Ev, hreg0, hlab0, hrel0,
              sjBInv0_atJoin_ctlLab ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
                Or.inl ⟨hown, hpcNone⟩⟩, hai, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              joinLabel, Nat.or_zero]
            exact Or.inl True.intro
          · refine ih ⟨?_, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab,
              sjBInv0_atJoin_ctl ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
                Or.inl ⟨hown, hpcNone⟩⟩,
              Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inl ⟨rins,
                Or.inr (Or.inr (Or.inr hpc1))⟩)⟩)⟩ q hq
            · intro r'
              show t.reg r' = _
              rw [hreg1.1 r']
              by_cases hr' : r' = 0
              · subst hr'
                rw [if_pos rfl, if_pos ⟨rfl, by simp only [TCtl.next, TCtl.atJoin]; omega⟩]
              · rw [if_neg hr', if_neg (fun hh => hr' hh.1)]
      · rw [rins] at hem
        cases hem
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @tick t pd i evs hown htk hu _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, hdisj⟩ | ⟨qd, h0, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SjBInv0 { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr ⟨_, rfl, rfl, hdisj⟩)⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view,
          qd.ins.readsArrival, rfl⟩)))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t pd i evs hown htk _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, htk0, -⟩ | ⟨qd, h0, -, hdisj⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : SjBInv0 { t with owed := none } := by
        refine ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, Or.inl ⟨rfl, ?_⟩⟩
        show t.pc = 4 ∨ t.pc = 5 ∨ t.pc = 6 ∨ t.pc = 7 ∨ t.pc = 8 ∨ t.pc = 9 ∨ t.pc = 10 ∨
          t.pc = 12 ∨ t.pc = 13
        rcases hdisj with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ <;> omega
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩))))
      · exact ih hsucc q hq
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, hpc⟩ | ⟨qd, h0, -, -⟩ | ⟨qd, h0, -, -⟩
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, n,
          hw.timingCell dm, w, sc, ds, rfl, ?_⟩))))))
        rw [hpcEq]
        exact hpc
      · exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨hown, hpc⟩⟩ q hq
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @stop t i evs dm hown hins hdom htail =>
    intro ht q _
    have hpc8 : t.pc = 11 := by
      rcases hInstr t.pc .stop hins with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
        ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> first | exact h | cases h
    exact (sjBInv0_pc_ne11 ht hpc8).elim
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro ht q _
    have hpc8 : t.pc = 11 := by
      rcases hInstr t.pc .stop hins with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
        ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> first | exact h | cases h
    exact (sjBInv0_pc_ne11 ht hpc8).elim
  | @answer t i m evs _ ih =>
    intro ht q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))))
    · exact ih ht q hq
  | @crash t i evs _ ih =>
    intro ht q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact ih (sjBInv0_init_gen (hentry c hc1)) q hq
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ q _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1
