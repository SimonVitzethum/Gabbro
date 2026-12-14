module

public import Core.Trusted.Proofs.K3.M1.RefNamed2.Deterministic286States
public import Core.Trusted.Proofs.K3.RunsA
public import Core.Trusted.Proofs.K3.A.StepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The invariant of the fault-free runs of the determinism program (NV:312): in every
  reached state without a fault step, context `0` has started, stands at one of its five
  addresses, register `2` and every handle are untouched, the loaded word is `0` before
  the store and `1` from the load on, and the durable word is `0`.
-/

/-- The invariant of fault-free reached states of `r286`. -/
def Inv312 (u : CSys) : Prop :=
  (∀ c, u.ref.started c = true → c = 0) ∧ u.ref.started 0 = true ∧
    (∀ c, c ≠ 0 → (u.ctl c).pc = 2) ∧ (u.ctl 0).ctl = [] ∧
    (∀ r, (u.ctl 0).cap r = noCap) ∧ (u.ctl 0).reg 2 = 0 ∧
    (u.ref.word 0 = 0 ∨ u.ref.word 0 = 1) ∧ u.ref.durable 0 = 0 ∧
    ((u.ctl 0).pc = 2 → (u.ctl 0).reg 0 = 0 ∧ (u.ctl 0).reg 1 = 0 ∧
      (u.ref.word 0 = 0 ∨ u.ref.word 0 = 1)) ∧
    ((u.ctl 0).pc = 3 → (u.ctl 0).reg 0 = 1 ∧ (u.ctl 0).reg 1 = 0) ∧
    ((u.ctl 0).pc = 4 → (u.ctl 0).reg 0 = 1 ∧ (u.ctl 0).reg 1 = 0 ∧ u.ref.word 0 = 1) ∧
    ((u.ctl 0).pc = 5 → (u.ctl 0).reg 0 = 1 ∧ (u.ctl 0).reg 1 = 1 ∧ u.ref.word 0 = 1) ∧
    ((u.ctl 0).pc = 6 → (u.ctl 0).reg 0 = 1 ∧ (u.ctl 0).reg 1 = 1 ∧ u.ref.word 0 = 1) ∧
    ((u.ctl 0).pc = 2 ∨ (u.ctl 0).pc = 3 ∨ (u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨
      (u.ctl 0).pc = 6)

/-- The initial state of `r286` satisfies the invariant. -/
theorem inv312_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    Inv312 (M.init r286) := by
  refine ⟨?_, rfl, ?_, rfl, fun r => rfl, rfl, Or.inl rfl, rfl, fun _ => ⟨rfl, rfl, Or.inl rfl⟩,
    fun h => absurd h (by simp only [r286_pc_init hE]; omega),
    fun h => absurd h (by simp only [r286_pc_init hE]; omega),
    fun h => absurd h (by simp only [r286_pc_init hE]; omega),
    fun h => absurd h (by simp only [r286_pc_init hE]; omega), Or.inl (r286_pc_init hE)⟩
  · intro c hc
    have h2 : decide (c = 0) = true := hc
    simp only [decide_eq_true_eq] at h2
    exact h2
  · intro c _
    show (Ctl.init (M.code r286) c).pc = 2
    simp only [Ctl.init, r286_entry_all hE c]

/-- One step without a fault or a register fault from an invariant state stays invariant:
    the only instructions are the five body forms, a crash restarts at the entry with the
    durable word restored, and every other outside step leaves the state components. -/
theorem inv312_step {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hcpu : h.cpuFaults = false) (hcrash : h.crashes = false) {s t : CSys} {e : Option CEv}
    (hs : Inv312 s) (he : ∀ l v, e ≠ some (.env (.fault l v)))
    (hstep : M.step r286 h s e t) : Inv312 t := by
  obtain ⟨hstartedAll, hstarted0, hpcOther, hctl0, hcap0, hreg2, hword0, hdur0,
    hpc2, hpc3, hpc4, hpc5, hpc6, hpcdisj⟩ := hs
  have haj := ctl_atJoin_fields hctl0 (M.code r286)
  simp only [CodeModel.step] at hstep
  cases hstep with
  | act _ _ hstarted _ hinstr hexec =>
    rename_i c _ _ _ _ _ _
    have hc : c = 0 := hstartedAll c hstarted
    subst hc
    rcases hpcdisj with hpc | hpc | hpc | hpc | hpc
    · -- at the constant, address `2`
      rw [hpc] at hinstr
      obtain (⟨-, h1⟩ | ⟨hpeq, -⟩ | ⟨hpeq, -⟩ | ⟨hpeq, -⟩ | ⟨hpeq, -⟩) := r286_code_cases hE hinstr
      · subst h1
        cases hexec with
        | const r v =>
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro c hc
            exact hstartedAll c hc
          · exact hstarted0
          · intro c hc
            simp only [upd, hc, ↓reduceIte]
            exact hpcOther c hc
          · simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.2.2.2.2.2.2]
          · intro r
            simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.2.2.2.2.1]
            exact hcap0 r
          · simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.2.1]
            simp only [show ¬ ((2 : Nat) = 0) by omega, ↓reduceIte]
            exact hreg2
          · exact hword0
          · exact hdur0
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro _
            refine ⟨?_, ?_⟩
            · simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.2.1]
            · simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.2.1]
              exact (hpc2 hpc).2.1
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · refine Or.inr (Or.inl ?_)
            simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.1, hpc]
      · exact absurd hpeq (by omega)
      · exact absurd hpeq (by omega)
      · exact absurd hpeq (by omega)
      · exact absurd hpeq (by omega)
    · -- at the store, address `3`
      rw [hpc] at hinstr
      obtain (⟨hpeq, -⟩ | ⟨-, h1⟩ | ⟨hpeq, -⟩ | ⟨hpeq, -⟩ | ⟨hpeq, -⟩) := r286_code_cases hE hinstr
      · exact absurd hpeq (by omega)
      · subst h1
        cases hexec with
        | store k off v order ty width auth =>
          have haddr : (((s.ctl 0).atJoin (M.code r286)).addr 0 2) = 0 := by
            simp only [Ctl.addr, haj.2.2.2.2.1, hcap0, haj.2.1, hreg2, noCap]
            rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro c hc
            exact hstartedAll c hc
          · exact hstarted0
          · intro c hc
            simp only [upd, hc, ↓reduceIte]
            exact hpcOther c hc
          · simp only [upd, ↓reduceIte, Ctl.next, haj.2.2.2.2.2.2]
          · intro r
            simp only [upd, ↓reduceIte, Ctl.next, haj.2.2.2.2.1]
            exact hcap0 r
          · simp only [upd, ↓reduceIte, Ctl.next, haj.2.1]
            exact hreg2
          · refine Or.inr ?_
            simp only [applyOpt, Step.apply, State.charge, AccessKind.writes, ↓reduceIte,
              haddr, haj.2.1, (hpc3 hpc).1]
            simp only [upd, ↓reduceIte]
          · exact hdur0
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro _
            refine ⟨?_, ?_, ?_⟩
            · simp only [upd, ↓reduceIte, Ctl.next, haj.2.1]
              exact (hpc3 hpc).1
            · simp only [upd, ↓reduceIte, Ctl.next, haj.2.1]
              exact (hpc3 hpc).2
            · simp only [applyOpt, Step.apply, State.charge, AccessKind.writes, ↓reduceIte,
                haddr, haj.2.1, (hpc3 hpc).1]
              simp only [upd, ↓reduceIte]
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · refine Or.inr (Or.inr (Or.inl ?_))
            simp only [upd, ↓reduceIte, Ctl.next, haj.1, hpc]
      · exact absurd hpeq (by omega)
      · exact absurd hpeq (by omega)
      · exact absurd hpeq (by omega)
    · -- at the load, address `4`
      rw [hpc] at hinstr
      obtain (⟨hpeq, -⟩ | ⟨hpeq, -⟩ | ⟨-, h1⟩ | ⟨hpeq, -⟩ | ⟨hpeq, -⟩) := r286_code_cases hE hinstr
      · exact absurd hpeq (by omega)
      · exact absurd hpeq (by omega)
      · subst h1
        cases hexec with
        | load r k off order ty width =>
          have haddr : (((s.ctl 0).atJoin (M.code r286)).addr 0 2) = 0 := by
            simp only [Ctl.addr, haj.2.2.2.2.1, hcap0, haj.2.1, hreg2, noCap]
            rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro c hc
            exact hstartedAll c hc
          · exact hstarted0
          · intro c hc
            simp only [upd, hc, ↓reduceIte]
            exact hpcOther c hc
          · simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.2.2.2.2.2.2]
          · intro r
            simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.2.2.2.2.1]
            exact hcap0 r
          · simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.2.1]
            simp only [show ¬ ((2 : Nat) = 1) by omega, ↓reduceIte]
            exact hreg2
          · exact Or.inr (hpc4 hpc).2.2
          · exact hdur0
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro _
            refine ⟨?_, ?_, ?_⟩
            · simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.2.1]
              exact (hpc4 hpc).1
            · simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.2.1]
              rw [haddr, (hpc4 hpc).2.2]
            · exact (hpc4 hpc).2.2
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
            simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, haj.1, hpc]
      · exact absurd hpeq (by omega)
      · exact absurd hpeq (by omega)
    · -- at the send, address `5`
      rw [hpc] at hinstr
      obtain (⟨hpeq, -⟩ | ⟨hpeq, -⟩ | ⟨hpeq, -⟩ | ⟨-, h1⟩ | ⟨hpeq, -⟩) := r286_code_cases hE hinstr
      · exact absurd hpeq (by omega)
      · exact absurd hpeq (by omega)
      · exact absurd hpeq (by omega)
      · subst h1
        cases hexec with
        | send qid payload label channel released auth =>
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro c hc
            exact hstartedAll c hc
          · exact hstarted0
          · intro c hc
            simp only [upd, hc, ↓reduceIte]
            exact hpcOther c hc
          · simp only [upd, ↓reduceIte, Ctl.next, haj.2.2.2.2.2.2]
          · intro r
            simp only [upd, ↓reduceIte, Ctl.next, haj.2.2.2.2.1]
            exact hcap0 r
          · simp only [upd, ↓reduceIte, Ctl.next, haj.2.1]
            exact hreg2
          · exact Or.inr (hpc5 hpc).2.2
          · exact hdur0
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro hpc'
            simp only [upd, ↓reduceIte, Ctl.next, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro _
            refine ⟨?_, ?_, ?_⟩
            · simp only [upd, ↓reduceIte, Ctl.next, haj.2.1]
              exact (hpc5 hpc).1
            · simp only [upd, ↓reduceIte, Ctl.next, haj.2.1]
              exact (hpc5 hpc).2.1
            · exact (hpc5 hpc).2.2
          · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
            simp only [upd, ↓reduceIte, Ctl.next, haj.1, hpc]
      · exact absurd hpeq (by omega)
    · -- at the stop, address `6`
      rw [hpc] at hinstr
      obtain (⟨hpeq, -⟩ | ⟨hpeq, -⟩ | ⟨hpeq, -⟩ | ⟨hpeq, -⟩ | ⟨-, h1⟩) :=
        r286_code_cases hE hinstr
      · exact absurd hpeq (by omega)
      · exact absurd hpeq (by omega)
      · exact absurd hpeq (by omega)
      · exact absurd hpeq (by omega)
      · subst h1
        cases hexec with
        | stop =>
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro c hc
            simp only [applyOpt, Step.apply, State.charge] at hc
            exact hstartedAll c hc
          · simp only [applyOpt, Step.apply, State.charge]
            exact hstarted0
          · intro c hc
            simp only [upd, hc, ↓reduceIte]
            exact hpcOther c hc
          · simp only [upd, ↓reduceIte, haj.2.2.2.2.2.2]
          · intro r
            simp only [upd, ↓reduceIte, haj.2.2.2.2.1]
            exact hcap0 r
          · simp only [upd, ↓reduceIte, haj.2.1]
            exact hreg2
          · exact Or.inr (hpc6 hpc).2.2
          · exact hdur0
          · intro hpc'
            simp only [upd, ↓reduceIte, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro hpc'
            simp only [upd, ↓reduceIte, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro hpc'
            simp only [upd, ↓reduceIte, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro hpc'
            simp only [upd, ↓reduceIte, haj.1, hpc] at hpc'
            exact absurd hpc' (by omega)
          · intro _
            refine ⟨?_, ?_, ?_⟩
            · simp only [upd, ↓reduceIte, haj.2.1]
              exact (hpc6 hpc).1
            · simp only [upd, ↓reduceIte, haj.2.1]
              exact (hpc6 hpc).2.1
            · exact (hpc6 hpc).2.2
          · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
            simp only [upd, ↓reduceIte, haj.1, hpc]
  | env hOR houtstep =>
    rename_i r
    have hrneF : ∀ l v, r ≠ .fault l v := fun l v hh => he l v (by rw [hh])
    have hctlEq : ∀ r' : Step, r' ≠ .crash → afterOutside (M.code r286) r' s.ctl = s.ctl := by
      intro r' hr'
      cases r' <;> simp only [afterOutside] <;> exact absurd rfl hr'
    have hwordEq : ∀ r' : Step, r' ≠ .crash → (∀ l v, r' ≠ .fault l v) →
        OutsideStep (M.decl r286) h h.confined h.faults h.crashes s.ref r' →
        (r'.apply s.ref).word 0 = s.ref.word 0 ∧ (r'.apply s.ref).durable 0 = s.ref.durable 0 ∧
          (∀ c, (r'.apply s.ref).started c = s.ref.started c) := by
      intro r' hr'c hr'f hout
      cases r' <;> simp only [OutsideStep, r286_outside, Bool.false_eq_true, hcrash] at hout <;>
        first
          | exact ⟨rfl, rfl, fun c => rfl⟩
          | exact absurd rfl hr'c
          | exact absurd rfl (hr'f _ _)
          | exact absurd hout.1 False.elim
          | exact False.elim hout
    by_cases hcrashr : r = .crash
    · subst hcrashr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc
        simp only [Step.apply] at hc
        have h2 : decide (c = 0) = true := hc
        simp only [decide_eq_true_eq] at h2
        exact h2
      · show decide ((0 : Nat) = 0) = true
        exact rfl
      · intro c _
        show (Ctl.init (M.code r286) c).pc = 2
        simp only [Ctl.init, r286_entry_all hE c]
      · simp only [afterOutside, Ctl.init]
      · intro rr
        show ((Ctl.init (M.code r286) 0).cap rr) = noCap
        rfl
      · show (Ctl.init (M.code r286) 0).reg 2 = 0
        rfl
      · refine Or.inl ?_
        show (Step.apply s.ref .crash).word 0 = 0
        simp only [Step.apply]
        exact hdur0
      · exact hdur0
      · intro _
        refine ⟨rfl, rfl, Or.inl ?_⟩
        show (Step.apply s.ref .crash).word 0 = 0
        simp only [Step.apply]
        exact hdur0
      · intro hpc'
        simp only [afterOutside, Ctl.init, r286_entry hE] at hpc'
        exact absurd hpc' (by omega)
      · intro hpc'
        simp only [afterOutside, Ctl.init, r286_entry hE] at hpc'
        exact absurd hpc' (by omega)
      · intro hpc'
        simp only [afterOutside, Ctl.init, r286_entry hE] at hpc'
        exact absurd hpc' (by omega)
      · intro hpc'
        simp only [afterOutside, Ctl.init, r286_entry hE] at hpc'
        exact absurd hpc' (by omega)
      · refine Or.inl ?_
        show (Ctl.init (M.code r286) 0).pc = 2
        simp only [Ctl.init, r286_entry hE]
    · have hword := hwordEq r hcrashr hrneF houtstep
      have hctl : afterOutside (M.code r286) r s.ctl = s.ctl := hctlEq r hcrashr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc
        exact hstartedAll c (hword.2.2 c ▸ hc)
      · exact hword.2.2 0 ▸ hstarted0
      · intro c hc
        show ((afterOutside (M.code r286) r s.ctl) c).pc = 2
        rw [hctl]
        exact hpcOther c hc
      · show ((afterOutside (M.code r286) r s.ctl) 0).ctl = []
        rw [hctl]
        exact hctl0
      · intro rr
        show ((afterOutside (M.code r286) r s.ctl) 0).cap rr = noCap
        rw [hctl]
        exact hcap0 rr
      · show ((afterOutside (M.code r286) r s.ctl) 0).reg 2 = 0
        rw [hctl]
        exact hreg2
      · rw [hword.1]
        exact hword0
      · rw [hword.2.1]
        exact hdur0
      · intro hpc'
        have hpc'' : (s.ctl 0).pc = 2 := by
          have := hpc'
          rw [hctl] at this
          exact this
        obtain ⟨h1, h2, h3⟩ := hpc2 hpc''
        refine ⟨?_, ?_, ?_⟩
        · show ((afterOutside (M.code r286) r s.ctl) 0).reg 0 = 0
          rw [hctl]
          exact h1
        · show ((afterOutside (M.code r286) r s.ctl) 0).reg 1 = 0
          rw [hctl]
          exact h2
        · rw [hword.1]
          exact h3
      · intro hpc'
        have hpc'' : (s.ctl 0).pc = 3 := by
          have := hpc'
          rw [hctl] at this
          exact this
        obtain ⟨h1, h2⟩ := hpc3 hpc''
        refine ⟨?_, ?_⟩
        · show ((afterOutside (M.code r286) r s.ctl) 0).reg 0 = 1
          rw [hctl]
          exact h1
        · show ((afterOutside (M.code r286) r s.ctl) 0).reg 1 = 0
          rw [hctl]
          exact h2
      · intro hpc'
        have hpc'' : (s.ctl 0).pc = 4 := by
          have := hpc'
          rw [hctl] at this
          exact this
        obtain ⟨h1, h2, h3⟩ := hpc4 hpc''
        refine ⟨?_, ?_, ?_⟩
        · show ((afterOutside (M.code r286) r s.ctl) 0).reg 0 = 1
          rw [hctl]
          exact h1
        · show ((afterOutside (M.code r286) r s.ctl) 0).reg 1 = 0
          rw [hctl]
          exact h2
        · rw [hword.1]
          exact h3
      · intro hpc'
        have hpc'' : (s.ctl 0).pc = 5 := by
          have := hpc'
          rw [hctl] at this
          exact this
        obtain ⟨h1, h2, h3⟩ := hpc5 hpc''
        refine ⟨?_, ?_, ?_⟩
        · show ((afterOutside (M.code r286) r s.ctl) 0).reg 0 = 1
          rw [hctl]
          exact h1
        · show ((afterOutside (M.code r286) r s.ctl) 0).reg 1 = 1
          rw [hctl]
          exact h2
        · rw [hword.1]
          exact h3
      · intro hpc'
        have hpc'' : (s.ctl 0).pc = 6 := by
          have := hpc'
          rw [hctl] at this
          exact this
        obtain ⟨h1, h2, h3⟩ := hpc6 hpc''
        refine ⟨?_, ?_, ?_⟩
        · show ((afterOutside (M.code r286) r s.ctl) 0).reg 0 = 1
          rw [hctl]
          exact h1
        · show ((afterOutside (M.code r286) r s.ctl) 0).reg 1 = 1
          rw [hctl]
          exact h2
        · rw [hword.1]
          exact h3
      · rcases hpcdisj with h1 | h1 | h1 | h1 | h1
        · refine Or.inl ?_
          show ((afterOutside (M.code r286) r s.ctl) 0).pc = 2
          rw [hctl]
          exact h1
        · refine Or.inr (Or.inl ?_)
          show ((afterOutside (M.code r286) r s.ctl) 0).pc = 3
          rw [hctl]
          exact h1
        · refine Or.inr (Or.inr (Or.inl ?_))
          show ((afterOutside (M.code r286) r s.ctl) 0).pc = 4
          rw [hctl]
          exact h1
        · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          show ((afterOutside (M.code r286) r s.ctl) 0).pc = 5
          rw [hctl]
          exact h1
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          show ((afterOutside (M.code r286) r s.ctl) 0).pc = 6
          rw [hctl]
          exact h1
  | spec _ _ _ _ _ _ _ =>
    refine ⟨fun c hc => hstartedAll c hc, hstarted0, hpcOther, hctl0, hcap0, hreg2,
      hword0, hdur0, hpc2, hpc3, hpc4, hpc5, hpc6, hpcdisj⟩
  | noise _ _ =>
    refine ⟨fun c hc => hstartedAll c hc, hstarted0, hpcOther, hctl0, hcap0, hreg2,
      hword0, hdur0, hpc2, hpc3, hpc4, hpc5, hpc6, hpcdisj⟩
  | glitch _ hcpuf _ _ _ =>
    rw [hcpu] at hcpuf
    cases hcpuf

/-- The invariant and the step at index `k` of a fault-free trace. -/
theorem inv312_trace_step {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hcpu : h.cpuFaults = false) (hcrash : h.crashes = false) :
    ∀ {u0 : CSys} {tr : List (Option CEv × CSys)},
      Inv312 u0 → Trace (M.step r286 h) u0 tr →
      (∀ p ∈ tr, ∀ l v, p.1 ≠ some (.env (.fault l v))) → ∀ k e v, tr[k]? = some (e, v) →
        M.step r286 h (preState u0 tr k) e v ∧ Inv312 (preState u0 tr k) ∧ Inv312 v := by
  intro u0 tr hu0 htr
  induction htr with
  | nil s =>
    intro _ k e v hk
    simp only [List.getElem?_nil] at hk
    cases hk
  | cons hstep _ ih =>
    rename_i s0 v0 e0 tr' htr'
    intro hexcl k e v hk
    have hv0 : Inv312 v0 := inv312_step hE hcpu hcrash hu0
      (fun l v => hexcl (e0, v0) List.mem_cons_self l v) hstep
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨hstep, hu0, hv0⟩
    | succ j =>
      rw [List.getElem?_cons_succ] at hk
      have hpre : preState s0 ((e0, v0) :: tr') (j + 1) = preState v0 tr' j :=
        preState_cons_succ s0 e0 v0 tr' j
      obtain ⟨hstep', hpreInv, hv⟩ := ih hv0
        (fun p hp l v => hexcl p (List.mem_cons_of_mem _ hp) l v) j e v hk
      rw [hpre]
      exact ⟨hstep', hpreInv, hv⟩

end Gabbro.Core.Goal.M1.RefNamed
