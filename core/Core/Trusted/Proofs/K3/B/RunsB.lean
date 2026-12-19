module

public import Core.Trusted.Proofs.K3.RunsA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-B classification for `p0` (assignment K3-B, part 1): in every execution of `p0` under
  hardware satisfying the selected rows, context `0` runs the write/send/jump loop (its send
  event, and the tick and touch each instruction owes, transient runs standing at `3`, `4` or
  `5`, and answers arriving at label `0` with a word payload; the hardware adds noise,
  write-backs and crashes) and every other context does nothing but crash (a context acts only
  after a spawn, and no spawn occurs). Faults and glitches occur on no such execution: the rows
  of `p0` switch both off. The classification is by induction on the `Thread` derivations, over
  a control invariant that the write, the send and the jump preserve.
-/

/-- The control invariant of a context thread at `p0`: every register, label, flag, handle and
    message register empty and zero, no open branch, and the program counter and the owed tick
    and touch are those of the write at `3`, the send at `4` or the jump at `5`, before or
    after the tick. -/
def BInv (t : TCtl) : Prop :=
  (∀ r, t.reg r = 0) ∧ (∀ r, t.lab r = 0) ∧ (∀ r, t.rel r = false) ∧
  (∀ r, t.cap r = noHandle) ∧ (∀ r, t.capLab r = 0) ∧
  (∀ r, t.msg r = none) ∧ (∀ r, t.msgLab r = 0) ∧ t.ctl = [] ∧
  ((t.owed = none ∧ (t.pc = 3 ∨ t.pc = 4 ∨ t.pc = 5)) ∨
   (∃ p, t.owed = some p ∧ p.ins = .send 0 0 0 0 false none ∧ p.ticked = false ∧ t.pc = 5) ∨
   (∃ p, t.owed = some p ∧ p.ins = .send 0 0 0 0 false none ∧ p.ticked = true ∧ t.pc = 5) ∨
   (∃ p, t.owed = some p ∧ p.ins = .jump 3 ∧ p.ticked = false ∧ t.pc = 3) ∨
   (∃ p, t.owed = some p ∧ p.ins = .jump 3 ∧ p.ticked = true ∧ t.pc = 3) ∨
   (∃ p, t.owed = some p ∧ p.ins = .const 0 0 ∧ p.ticked = false ∧ t.pc = 4) ∨
   ∃ p, t.owed = some p ∧ p.ins = .const 0 0 ∧ p.ticked = true ∧ t.pc = 4)

/-- An event of a thread at `p0`: the send of its context, a tick or a touch of that context, an
    answer to it, a crash, or a transient run of it standing at `0` or `1`. -/
def AllowedBEv (c : Ctx) (e : Ev) : Prop :=
  e = .send c ⟨0, 0, 0⟩ 0 false none ∨
  (∃ d _rd, e = .tick c d _rd) ∨
  (∃ cell w, e = .touch c cell w) ∨
  (∃ m, e = .recv c m) ∨
  e = .crash ∨
  ∃ pc n cell w sc ds, e = .spec c pc n cell w sc ds ∧ (pc = 3 ∨ pc = 4 ∨ pc = 5)

/-- An event of an execution of `p0`: the send of context `0`, a tick or touch of it, an answer
    to it at label `0` with a word payload, a transient run of it standing at `0` or `1`, a
    crash, or a hardware noise or write-back. -/
def BEventForm (e : Ev) : Prop :=
  e = .send 0 ⟨0, 0, 0⟩ 0 false none ∨
  (∃ d _rd, e = .tick 0 d _rd) ∨
  (∃ cell w, e = .touch 0 cell w) ∨
  (∃ m, e = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  e = .crash ∨
  (∃ pc n cell w sc ds, e = .spec 0 pc n cell w sc ds ∧ (pc = 3 ∨ pc = 4 ∨ pc = 5)) ∨
  (∃ cell w, e = .noise cell w) ∨
  (∃ l, e = .writeBack l) ∨
  (∃ l, e = .drainDev l)

/-- The starting control of every context at `p0` keeps the invariant: it stands at the entry
    `0` with nothing owed. -/
theorem bInv_init (c : Ctx) : BInv (TCtl.init (M0.code p0) c) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl, Or.inl ⟨rfl, Or.inl ?_⟩⟩
  exact p0_code_entry c

/-- Closing the branches that join at a point changes no field of a control with no branch
    open, so the invariant passes to it. -/
theorem bInv_atJoin {t : TCtl} (ht : BInv t) (j : Nat → Option Nat) : BInv (t.atJoin j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ht
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9⟩
  simp only [TCtl.atJoin, h8, List.filter_nil]

/-- The address of an invariant control is `0` or `1`. -/
theorem bInv_pc {t : TCtl} (ht : BInv t) : t.pc = 3 ∨ t.pc = 4 ∨ t.pc = 5 := by
  obtain ⟨-, -, -, -, -, -, -, -, howed⟩ := ht
  rcases howed with ⟨-, hpc⟩ | ⟨p, -, -, -, hpc⟩ | ⟨p, -, -, -, hpc⟩ | ⟨p, -, -, -, hpc⟩ |
    ⟨p, -, -, -, hpc⟩ | ⟨p, -, -, -, hpc⟩ | ⟨p, -, -, -, hpc⟩
  · exact hpc
  · exact Or.inr (Or.inr hpc)
  · exact Or.inr (Or.inr hpc)
  · exact Or.inl hpc
  · exact Or.inl hpc
  · exact Or.inr (Or.inl hpc)
  · exact Or.inr (Or.inl hpc)

/-- Thread classification at `p0` (`thread_p0_class`): by induction on the thread derivation,
    every event of a context starting from an invariant control (every context starts at `0`)
    is allowed, under hardware whose registers do not fault. The send is the only emitting
    instruction and the write and jump the silent ones; a stop never stands at `3`, `4` or `5`. -/
theorem thread_p0_class {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M0.code p0) hw c t evs → BInv t →
      ∀ p ∈ evs, AllowedBEv c p.2 := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ q hq
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ |
      ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hs
        cases hs with
        | const r v =>
          have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
            simp only [TCtl.atJoin, hctl, List.filter_nil]
          have hctlLab : (t.atJoin (M0.code p0).joinAt).ctlLab = 0 := by
            simp only [TCtl.ctlLab, hctl', List.foldl_nil]
          have hreg' : ∀ x, (((t.atJoin (M0.code p0).joinAt).put 0 0
                ((t.atJoin (M0.code p0).joinAt).ctlLab)).next).reg x = 0 := by
            intro x
            by_cases hx : x = 0
            · subst hx
              show (if (0 : Reg) = 0 then (0 : Nat) % 2 ^ 64 else
                (t.atJoin (M0.code p0).joinAt).reg 0) = 0
              simp only [↓reduceIte]
            · show (if x = 0 then (0 : Nat) % 2 ^ 64 else
                  (t.atJoin (M0.code p0).joinAt).reg x) = 0
              rw [if_neg hx]
              exact hreg x
          have hlab' : ∀ x, (((t.atJoin (M0.code p0).joinAt).put 0 0
                ((t.atJoin (M0.code p0).joinAt).ctlLab)).next).lab x = 0 := by
            intro x
            by_cases hx : x = 0
            · subst hx
              show (if (0 : Reg) = 0 then (t.atJoin (M0.code p0).joinAt).ctlLab else
                (t.atJoin (M0.code p0).joinAt).lab 0) = 0
              simp only [↓reduceIte, hctlLab]
            · show (if x = 0 then (t.atJoin (M0.code p0).joinAt).ctlLab else
                  (t.atJoin (M0.code p0).joinAt).lab x) = 0
              rw [if_neg hx]
              exact hlab x
          have hrel' : ∀ x, (((t.atJoin (M0.code p0).joinAt).put 0 0
                ((t.atJoin (M0.code p0).joinAt).ctlLab)).next).rel x = false := by
            intro x
            by_cases hx : x = 0
            · subst hx
              show (if (0 : Reg) = 0 then false else
                (t.atJoin (M0.code p0).joinAt).rel 0) = false
              simp only [↓reduceIte]
            · show (if x = 0 then false else
                  (t.atJoin (M0.code p0).joinAt).rel x) = false
              rw [if_neg hx]
              exact hrel x
          have hpc' : (((t.atJoin (M0.code p0).joinAt).put 0 0
                ((t.atJoin (M0.code p0).joinAt).ctlLab)).next).pc = 4 := by
            show t.pc + 1 = 4
            rw [hpc]
          exact ih ⟨hreg', hlab', hrel', hcap, hcapLab, hmsg, hmsgLab, hctl',
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, hpc'⟩)))))⟩ q hq
      · rw [rins] at hs
        cases hs
      · rw [rins] at hs
        have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        cases hs with
        | jump k =>
          exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
            Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, rfl⟩)))⟩ q hq
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ |
      ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        have hreg0 : (t.atJoin (M0.code p0).joinAt).reg 0 = 0 := hreg 0
        have hlab0 : (t.atJoin (M0.code p0).joinAt).lab 0 = 0 := hlab 0
        have hrel0 : (t.atJoin (M0.code p0).joinAt).rel 0 = false := hrel 0
        have hctlLab : (t.atJoin (M0.code p0).joinAt).ctlLab = 0 := by
          simp only [TCtl.ctlLab, hctl', List.foldl_nil]
        have hpc1 : (t.atJoin (M0.code p0).joinAt).pc + 1 = 5 := by
          show t.pc + 1 = 5
          rw [hpc]
        cases hem with
        | send q0 p0 lb ch rel auth ai hA =>
          have hai : ai = none := hA
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [AllowedBEv, hreg0, hlab0, hrel0, hctlLab, hai, Bool.false_and,
              ↓reduceIte, joinLabel, Nat.or_zero]
            exact Or.inl rfl
          · exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inl ⟨_, rfl, rins, rfl, hpc1⟩)⟩ q hq
      · rw [rins] at hem
        cases hem
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @tick t p i evs hown htk hu _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨p0, h0, hins, -, hpc⟩ | ⟨p0, h0, -, htk0, -⟩ |
      ⟨p0, h0, hins, -, hpc⟩ | ⟨p0, h0, -, htk0, -⟩ | ⟨p0, h0, hins, -, hpc⟩ |
      ⟨p0, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : BInv { t with owed := some { p0 with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inl ⟨hw.dur p0.ins p0.w p0.view, p0.ins.readsArrival, rfl⟩)
      · exact ih hsucc q hq
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : BInv { t with owed := some { p0 with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inl ⟨hw.dur p0.ins p0.w p0.view, p0.ins.readsArrival, rfl⟩)
      · exact ih hsucc q hq
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : BInv { t with owed := some { p0 with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpc⟩)))))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inl ⟨hw.dur p0.ins p0.w p0.view, p0.ins.readsArrival, rfl⟩)
      · exact ih hsucc q hq
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t p i evs hown htk _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨p0, h0, -, htk0, -⟩ | ⟨p0, h0, -, -, hpc⟩ |
      ⟨p0, h0, -, htk0, -⟩ | ⟨p0, h0, -, -, hpc⟩ | ⟨p0, h0, -, htk0, -⟩ |
      ⟨p0, h0, -, -, hpc⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hsucc : BInv { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inr (Or.inr hpc)⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨p.cell,
          hw.touch (x.uarchAt i p.cell) p.ins p.touch, rfl⟩))
      · exact ih hsucc q hq
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hsucc : BInv { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inl hpc⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨p.cell,
          hw.touch (x.uarchAt i p.cell) p.ins p.touch, rfl⟩))
      · exact ih hsucc q hq
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hsucc : BInv { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨p.cell,
          hw.touch (x.uarchAt i p.cell) p.ins p.touch, rfl⟩))
      · exact ih hsucc q hq
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht q hq
    have ht' := ht
    obtain ⟨-, -, -, -, -, -, -, -, howed⟩ := ht'
    rcases howed with ⟨-, hpc⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ |
      ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, n, hw.timingCell dm, w, sc, ds, rfl, ?_⟩))))
        rw [hpcEq]
        exact hpc
      · exact ih ht q hq
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @stop t i evs dm hown hins hdom htail =>
    intro _ q _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ q _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @answer t i m evs _ ih =>
    intro ht q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))
    · exact ih ht q hq
  | @crash t i evs _ ih =>
    intro _ q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact ih (bInv_init c) q hq
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ q _
    rw [hc] at hg
    cases hg

/-- Execution classification at `p0` (`b_class`): every event of every execution of `p0` under
    hardware satisfying its rows has the classified form. A hardware event is a crash, a noise
    or a write-back (a fault is excluded by the rows); an event of a context other than `0`
    would need a spawn of it since the last crash, and no spawn occurs. -/
theorem b_class {h : Hw} (hrows : M0.rowsHold p0 h) {x : Execution}
    (hx : M0.execsB p0 h x) : ∀ i e, x.event i = some e → BEventForm e := by
  obtain ⟨hfaults, hcpu⟩ := p0_rowsHold_faultfree hrows
  obtain ⟨hexec, -, hrecv, -, -, -⟩ := hx
  obtain ⟨-, -, -, hfaultExec, -, -, -, -, -, -, hctxs, -⟩ := hexec
  have hout : ∀ c, (M0.decl p0).outside c = false := p0_declAt.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlabel⟩ :=
    p0_decl
  have hspawn : ∀ (s : Nat) (c₀ c' d : Nat), x.event s ≠ some (.spawn c₀ c' d) := by
    intro s c₀ c' d hs
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs c₀
    have hmem : (s, .spawn c₀ c' d) ∈ evs :=
      hevOf.1 s (.spawn c₀ c' d) hs (Or.inl ⟨rfl, rfl⟩)
    have hform := thread_p0_class hcpu (hcInfo.1 (hout c₀)).1 (bInv_init c₀)
      (s, .spawn c₀ c' d) hmem
    rcases hform with hh | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | hh |
      ⟨pc, n, cell, w, sc, ds, hh, -⟩ <;> cases hh
  intro i e hi
  by_cases hof : e.ofHw = true
  · cases e <;> simp only [Ev.ofHw, Bool.false_eq_true, reduceCtorEq] at hof
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd (hfaultExec i _ _ hi) (by rw [hfaults]; exact Bool.false_ne_true)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))))))
  · have hofF : e.ofHw = false := by
      cases h2 : e.ofHw with
      | false => rfl
      | true => exact absurd h2 hof
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs e.ctx
    have hmem : (i, e) ∈ evs := hevOf.1 i e hi (Or.inl ⟨rfl, hofF⟩)
    have hform := thread_p0_class hcpu (hcInfo.1 (hout e.ctx)).1 (bInv_init e.ctx)
      (i, e) hmem
    by_cases hc0 : e.ctx = 0
    · rcases hform with hh | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | hh |
        ⟨pc, n, cell, w, sc, ds, hh, hpc⟩
      · have hh' : e = .send e.ctx ⟨0, 0, 0⟩ 0 false none := hh
        rw [hh', hc0]
        exact Or.inl rfl
      · have hh' : e = .tick e.ctx dd _rd := hh
        rw [hh', hc0]
        exact Or.inr (Or.inl ⟨dd, _rd, rfl⟩)
      · have hh' : e = .touch e.ctx cell w := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
      · have hh' : e = .recv e.ctx m := hh
        have hlab := (hrecv i e.ctx m (by rw [← hh']; exact hi)).1
        rw [hh', hc0]
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, ?_, ?_⟩)))
        · rw [hlab, hlabel]
        · exact (hrecv i e.ctx m (by rw [← hh']; exact hi)).2
      · have hh' : e = .crash := hh
        rw [hh']
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have hh' : e = .spec e.ctx pc n cell w sc ds := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl,
          hpc⟩)))))
    · by_cases hcr : e = .crash
      · rw [hcr]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · obtain ⟨s, c₀, d, hs, -, -⟩ :=
          (hcInfo.1 (hout e.ctx)).2.1 hc0 (i, e) hmem (fun hcontra => hcr hcontra)
        exact absurd hs (hspawn s c₀ e.ctx d)

end Gabbro.Core.Goal
