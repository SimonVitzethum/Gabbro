module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.RunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-B thread classification of context `2` of `p_preempt` (`pm_thread2_class`):
  by induction on the `Thread` derivations, every event of a context entering at `8`
  whose control keeps `PmBInv2` is allowed, under hardware whose registers do not
  fault. Context `2` runs its sending loop (`send; jump` at addresses `8` and `9`,
  carrying `⟨0, 0, 0⟩`); on the executions of the program the preempt of context `0`
  ends it, which the execution classification reads off the thread list. The
  instruction table is a hypothesis on the code, so the classification is over any
  code with the `p_preempt` shape.
-/

/-- The instruction table of the `p_preempt` shape, as a hypothesis on a code. -/
def PmInstrTable (C : Code) : Prop :=
  ∀ pc i, C.instr pc = some i →
    (pc = 4 ∧ i = .const 0 2) ∨ (pc = 5 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 6 ∧ i = .spawn 0 0) ∨ (pc = 7 ∧ i = .preempt 0) ∨
    (pc = 8 ∧ i = .const 0 0) ∨ (pc = 9 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 10 ∧ i = .stop) ∨ (pc = 11 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 12 ∧ i = .jump 11)

/-- The control invariant of a context-`2`-shaped thread of `p_preempt`: every
    register, label, flag, handle and message register empty and zero, no open
    branch, and the program counter and the owed tick and touch are those of the
    send at `11` or the jump at `12`, before or after the tick. -/
def PmBInv2 (t : TCtl) : Prop :=
  (∀ r, t.reg r = 0) ∧ (∀ r, t.lab r = 0) ∧ (∀ r, t.rel r = false) ∧
  (∀ r, t.cap r = noHandle) ∧ (∀ r, t.capLab r = 0) ∧
  (∀ r, t.msg r = none) ∧ (∀ r, t.msgLab r = 0) ∧ t.ctl = [] ∧
  ((t.owed = none ∧ (t.pc = 11 ∨ t.pc = 12)) ∨
   (∃ p, t.owed = some p ∧ p.ins = .send 0 0 0 0 false none ∧ p.ticked = false ∧ t.pc = 12) ∨
   (∃ p, t.owed = some p ∧ p.ins = .send 0 0 0 0 false none ∧ p.ticked = true ∧ t.pc = 12) ∨
   (∃ p, t.owed = some p ∧ p.ins = .jump 11 ∧ p.ticked = false ∧ t.pc = 11) ∨
   ∃ p, t.owed = some p ∧ p.ins = .jump 11 ∧ p.ticked = true ∧ t.pc = 11)

/-- An event of a context-`2`-shaped thread of `p_preempt`: the send of its context,
    the tick and touch each instruction owes, an answer, a crash, or a transient run
    at its sending loop. -/
def PmAllowedB2Ev (c : Ctx) (e : Ev) : Prop :=
  e = .send c ⟨0, 0, 0⟩ 0 false none ∨
  (∃ d rd, e = .tick c d rd) ∨
  (∃ cell w, e = .touch c cell w) ∨
  (∃ m, e = .recv c m) ∨
  e = .crash ∨
  ∃ pc n cell w sc ds, e = .spec c pc n cell w sc ds ∧ (pc = 11 ∨ pc = 12)

/-- The starting control of a context entering at `11` keeps `PmBInv2`. -/
theorem pmBInv2_init_gen {C : Code} {c : Ctx} (hentry : C.entry c = 11) :
    PmBInv2 (TCtl.init C c) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl, Or.inl ⟨rfl, Or.inl hentry⟩⟩

/-- Thread classification for the context-`2` shape of `p_preempt` (`pm_thread2_class`). -/
theorem pm_thread2_class {C : Code} (hInstr : PmInstrTable C) {x : Execution} {hw : Hw}
    (hc : hw.cpuFaults = false) {c : Ctx} (hentry : C.entry c = 11) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw c t evs → PmBInv2 t →
      ∀ p ∈ evs, PmAllowedB2Ev c p.2 := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ q hq
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, hpc89⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩
    · have hctl' : (t.atJoin C.joinAt).ctl = [] := by
        simp only [TCtl.atJoin, hctl, List.filter_nil]
      rcases hInstr t.pc ins hins with ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ |
        ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [rins] at hs
        cases hs
      · rw [rins] at hs
        cases hs with
        | jump k =>
          exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
            Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, rfl⟩)))⟩ q hq
    · rw [h0] at hown
      cases hown
    · rw [hown] at h0
      cases h0
    · rw [hown] at h0
      cases h0
    · rw [hown] at h0
      cases h0
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, hpc89⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩
    · have hctl' : (t.atJoin C.joinAt).ctl = [] := by
        simp only [TCtl.atJoin, hctl, List.filter_nil]
      rcases hInstr t.pc ins hins with ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ |
        ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
      · rw [rins] at hem
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 0 := hreg 0
        have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := hlab 0
        have hrel0 : (t.atJoin C.joinAt).rel 0 = false := hrel 0
        have hctlLab : (t.atJoin C.joinAt).ctlLab = 0 := by
          simp only [TCtl.ctlLab, hctl', List.foldl_nil]
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = 12 := by
          show t.pc + 1 = 12
          rw [hpc]
        cases hem with
        | send q0 p0 lb ch rel auth ai hA =>
          have hai : ai = none := hA
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [PmAllowedB2Ev, hreg0, hlab0, hrel0, hctlLab, hai, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, joinLabel, Nat.or_zero]
            exact Or.inl True.intro
          · exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inl ⟨_, rfl, rins, rfl, hpc1⟩)⟩ q hq
      · rw [rins] at hem
        cases hem
    · rw [h0] at hown
      cases hown
    · rw [hown] at h0
      cases h0
    · rw [hown] at h0
      cases h0
    · rw [hown] at h0
      cases h0
  | @tick t pd i evs hown htk hu _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : PmBInv2 { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival, rfl⟩)
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : PmBInv2 { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpc⟩)))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival, rfl⟩)
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t pd i evs hown htk _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : PmBInv2 { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inr hpc⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : PmBInv2 { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inl hpc⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨qd.cell,
          hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch, rfl⟩))
      · exact ih hsucc q hq
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht q hq
    have ht' := ht
    obtain ⟨-, -, -, -, -, -, -, -, howed⟩ := ht'
    rcases howed with ⟨-, hpc⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, n, hw.timingCell dm, w, sc, ds, rfl,
          ?_⟩))))
        rw [hpcEq]
        exact hpc
      · exact ih ht q hq
    · rw [h0] at hown
      cases hown
    · rw [hown] at h0
      cases h0
    · rw [hown] at h0
      cases h0
    · rw [hown] at h0
      cases h0
  | @stop t i evs dm hown hins hdom htail =>
    intro ht q _
    obtain ⟨-, -, -, -, -, -, -, -, howed⟩ := ht
    rcases howed with ⟨-, hpc89⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩
    · rcases hInstr t.pc .stop hins with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ |
        ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ <;> first | omega | cases h2
    · rw [h0] at hown
      cases hown
    · rw [hown] at h0
      cases h0
    · rw [hown] at h0
      cases h0
    · rw [hown] at h0
      cases h0
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro ht q _
    obtain ⟨-, -, -, -, -, -, -, -, howed⟩ := ht
    rcases howed with ⟨-, hpc89⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩
    · rcases hInstr t.pc .stop hins with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ |
        ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ <;> first | omega | cases h2
    · rw [h0] at hown
      cases hown
    · rw [hown] at h0
      cases h0
    · rw [hown] at h0
      cases h0
    · rw [hown] at h0
      cases h0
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
    · exact ih (pmBInv2_init_gen hentry) q hq
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ q _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1
