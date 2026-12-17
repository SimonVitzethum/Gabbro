module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Progress277Text
@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic


/-- The `n`-th state of the constant/jump loop of `r277`, defined by the very successor
    operation its steps take: the reference state ticks by one unit, context `0` executes
    its constant (at address `0`) or its jump back (at address `1`), the timing cell is
    touched by `0`, and the timeline gains one unit entry. -/
noncomputable def r277State {M : CodeModel} : Nat → CSys
  | 0 => M.init r277
  | (k + 1) =>
    { ref := Step.apply (applyOpt (r277State (M := M) k).ref none) (.tick 0 1 false),
      ctl := upd (r277State (M := M) k).ctl 0
        (if ((r277State (M := M) k).ctl 0).pc = 0 then
          ((((r277State (M := M) k).ctl 0).atJoin (M.code r277)).set 0 7
            (((r277State (M := M) k).ctl 0).atJoin (M.code r277)).ctlLab).next
        else { ((r277State (M := M) k).ctl 0).atJoin (M.code r277) with pc := 0 }),
      uarch := upd (r277State (M := M) k).uarch 0 0,
      timeline := (r277State (M := M) k).timeline ++
        [(0, (applyOpt (r277State (M := M) k).ref none).dom 0, 1)] }

theorem r277State_succ {M : CodeModel} (k : Nat) :
    r277State (M := M) (k + 1) =
      { ref := Step.apply (applyOpt (r277State (M := M) k).ref none) (.tick 0 1 false),
        ctl := upd (r277State (M := M) k).ctl 0
          (if ((r277State (M := M) k).ctl 0).pc = 0 then
            ((((r277State (M := M) k).ctl 0).atJoin (M.code r277)).set 0 7
              (((r277State (M := M) k).ctl 0).atJoin (M.code r277)).ctlLab).next
          else { ((r277State (M := M) k).ctl 0).atJoin (M.code r277) with pc := 0 }),
        uarch := upd (r277State (M := M) k).uarch 0 0,
        timeline := (r277State (M := M) k).timeline ++
          [(0, (applyOpt (r277State (M := M) k).ref none).dom 0, 1)] } :=
  rfl

/-- Every label of the loop run is the same non-synchronising act of context `0`. -/
def r277Label : Nat → Option CEv := fun _ => some (.act 0 none false 1 0 0 false)

/-- NV:277: a refused well-formed text breaking progress over A on its fair loop run. -/
theorem k3m1_nv277 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r277 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧
      ∃ state label, IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧
        FairRun (M.code p) (M.decl p) h state label ∧
        ¬ M.Progresses p state label := by
  obtain ⟨h, hplat, -, hcpuF, -, hblindH, -, -, -, -, -, -, hdurEq, htouchEq, -, htcellEq,
    hholds⟩ := refHwExists
  have hrows : M.rowsHold r277 h := by
    refine ⟨?_, hplat, ?_⟩
    · intro i hi
      rw [r277_rowsOf hE] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · have hmem7 : (7 : Nat) ∈ [3, 5, 7, 10, 12, 15] :=
          List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 List.mem_cons_self)
        exact hholds 7 hmem7
      · have hmem3 : (3 : Nat) ∈ [3, 5, 7, 10, 12, 15] := List.mem_cons_self
        exact hholds 3 hmem3
    · have hos : osOfText r277 = 0 := by
        show osOfText (printTextOf [] r277S) = 0
        rw [osOfText_printTextOf r277_declPrintable r277_textOk r277_ne]
        rfl
      rw [hblindH, hos]
      rfl
  have hdomInit : (M.init r277).ref.dom 0 = 0 := by
    show domainsOfText r277 0 = 0
    show domainsOfText (printTextOf [] r277S) 0 = 0
    rw [domainsOfText_printTextOf r277_declPrintable r277_textOk r277_ne]
    rfl
  have hout0 : (M.decl r277).outside 0 = false := by
    show (Decl.ofText (printTextOf [] r277S)).outside 0 = false
    rw [decl_outside_printTextOf r277_declPrintable r277_textOk r277_ne]
    rfl
  have hdev0 : deviceCtx r277 0 = false := by
    simp only [deviceCtx, r277_devices, List.any_nil]
  have hcode0 : (M.code r277).instr 0 = some (.const 0 7) := by
    rw [r277_code hE]
    simp only [↓reduceIte]
  have hcode1 : (M.code r277).instr 1 = some (.jump 0) := by
    rw [r277_code hE]
    simp only [show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte]
  have hpc : ∀ n, ((r277State (M := M) n).ctl 0).pc = n % 2 := by
    intro n
    induction n with
    | zero =>
      show ((M.init r277).ctl 0).pc = 0 % 2
      simp only [CodeModel.init, codeInit, Ctl.init, r277_entry hE]
    | succ k ih =>
      rw [r277State_succ]
      rcases Nat.mod_two_eq_zero_or_one k with hm | hm
      · have hpc0 : ((r277State (M := M) k).ctl 0).pc = 0 := ih.trans hm
        have hmod : (k + 1) % 2 = 1 := by rw [Nat.add_mod, hm]
        rw [hmod]
        simp only [upd, hpc0, ↓reduceIte, Ctl.next, Ctl.set, Ctl.atJoin, hpc0]
      · have hpc1 : ((r277State (M := M) k).ctl 0).pc = 1 := ih.trans hm
        have hpcne : ((r277State (M := M) k).ctl 0).pc ≠ 0 := by
          rw [hpc1]; exact one_ne_zero
        have hmod : (k + 1) % 2 = 0 := by rw [Nat.add_mod, hm]
        rw [hmod]
        simp only [upd, hpcne, ↓reduceIte, Ctl.atJoin]
  have hctl : ∀ n, ((r277State (M := M) n).ctl 0).ctl = [] := by
    intro n
    induction n with
    | zero =>
      show ((M.init r277).ctl 0).ctl = []
      simp only [CodeModel.init, codeInit, Ctl.init]
    | succ k ih =>
      rw [r277State_succ]
      by_cases hpc0 : ((r277State (M := M) k).ctl 0).pc = 0 <;>
        simp only [upd, hpc0, ↓reduceIte, Ctl.next, Ctl.set, Ctl.atJoin, ih,
          List.filter_nil]
  have hstarted : ∀ n, (r277State (M := M) n).ref.started 0 = true := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => rw [r277State_succ]; exact ih
  have hstartedAll : ∀ (n : Nat) (c : Ctx),
      (r277State (M := M) n).ref.started c = decide (c = 0) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ k ih =>
      intro c
      rw [r277State_succ]
      exact ih c
  have hended : ∀ n, (r277State (M := M) n).ref.ended 0 = false := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => rw [r277State_succ]; exact ih
  have hdom : ∀ n, (r277State (M := M) n).ref.dom 0 = 0 := by
    intro n
    induction n with
    | zero => exact hdomInit
    | succ k ih => rw [r277State_succ]; exact ih
  have hctlOther : ∀ (n : Nat) (c : Ctx), c ≠ 0 →
      (r277State (M := M) n).ctl c = Ctl.init (M.code r277) c := by
    intro n
    induction n with
    | zero =>
      intro c _
      rfl
    | succ k ih =>
      intro c hc
      rw [r277State_succ]
      simp only [upd, hc, ↓reduceIte]
      exact ih c hc
  have hstep : ∀ n, CStep (M.code r277) (M.decl r277) h (r277State (M := M) n)
      (r277Label n) (r277State (M := M) (n + 1)) := by
    intro n
    have hnotfinal : ¬ CodeFinal (M.decl r277) (r277State (M := M) n) := by
      intro hfin
      have hcont2 := hfin 0 (hstarted n) hout0
      rw [hended n] at hcont2
      cases hcont2
    cases n with
    | zero =>
      have hinstr : (M.code r277).instr ((r277State (M := M) 0).ctl 0).pc =
          some (.const 0 7) := by
        rw [hpc 0]
        exact hcode0
      obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h (r277State (M := M) 0).ref 0
          (((r277State (M := M) 0).ctl 0).atJoin (M.code r277))
          (h.dur (.const 0 7) ((r277State (M := M) 0).uarch
            (h.timingCell ((r277State (M := M) 0).ref.dom 0)))
            (ctlView ((r277State (M := M) 0).ctl 0) (.const 0 7)))
          (r277State (M := M) 0).wallTimeline (.const 0 7) r l :=
        ⟨_, _, Exec.const 0 7⟩
      have hstep0 := CStep.act hnotfinal hout0 (hstarted 0) (hended 0) hinstr hexec
      cases hexec with
      | const r v =>
        have hpc00 : ((r277State (M := M) 0).ctl 0).pc = 0 := hpc 0
        simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
        rw [r277State_succ 0]
        simp only [r277Label, hpc00, ↓reduceIte]
        exact hstep0
    | succ k =>
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with hm | hm
      · -- const act from `state (k+1)` at address `0`
        have hinstr : (M.code r277).instr ((r277State (M := M) (k + 1)).ctl 0).pc =
            some (.const 0 7) := by
          rw [hpc (k + 1), hm]
          exact hcode0
        obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h (r277State (M := M) (k + 1)).ref 0
            (((r277State (M := M) (k + 1)).ctl 0).atJoin (M.code r277))
            (h.dur (.const 0 7) ((r277State (M := M) (k + 1)).uarch
              (h.timingCell ((r277State (M := M) (k + 1)).ref.dom 0)))
              (ctlView ((r277State (M := M) (k + 1)).ctl 0) (.const 0 7)))
            (r277State (M := M) (k + 1)).wallTimeline (.const 0 7) r l :=
          ⟨_, _, Exec.const 0 7⟩
        have hstep0 := CStep.act hnotfinal hout0 (hstarted (k + 1)) (hended (k + 1))
          hinstr hexec
        cases hexec with
        | const r v =>
          have hpc0 : ((r277State (M := M) (k + 1)).ctl 0).pc = 0 :=
            (hpc (k + 1)).trans hm
          simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
          rw [r277State_succ (k + 1)]
          simp only [r277Label, hpc0, ↓reduceIte]
          exact hstep0
      · -- jump act from `state (k+1)` at address `1`
        have hinstr : (M.code r277).instr ((r277State (M := M) (k + 1)).ctl 0).pc =
            some (.jump 0) := by
          rw [hpc (k + 1), hm]
          exact hcode1
        obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h (r277State (M := M) (k + 1)).ref 0
            (((r277State (M := M) (k + 1)).ctl 0).atJoin (M.code r277))
            (h.dur (.jump 0) ((r277State (M := M) (k + 1)).uarch
              (h.timingCell ((r277State (M := M) (k + 1)).ref.dom 0)))
              (ctlView ((r277State (M := M) (k + 1)).ctl 0) (.jump 0)))
            (r277State (M := M) (k + 1)).wallTimeline (.jump 0) r l :=
          ⟨_, _, Exec.jump 0⟩
        have hstep0 := CStep.act hnotfinal hout0 (hstarted (k + 1)) (hended (k + 1))
          hinstr hexec
        cases hexec with
        | jump tg =>
          have hpc1 : ((r277State (M := M) (k + 1)).ctl 0).pc = 1 :=
            (hpc (k + 1)).trans hm
          have hpcne : ((r277State (M := M) (k + 1)).ctl 0).pc ≠ 0 := by
            rw [hpc1]; exact one_ne_zero
          simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
          rw [r277State_succ (k + 1)]
          simp only [r277Label, hpcne, ↓reduceIte]
          exact hstep0
  refine ⟨r277, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r277_wellFormed, hrows, hcpuF, r277State, r277Label, ⟨rfl, fun n => Or.inl (hstep n)⟩,
    ?_, ?_⟩
  · -- fairness: context `0` acts at every step; no other context is ever enabled
    intro c henabled n
    by_cases hc : c = 0
    · subst hc
      exact ⟨n, Nat.le_refl n, none, false, 1, 0, 0, false, rfl⟩
    · exfalso
      obtain ⟨m, -, hm⟩ := henabled 0
      obtain ⟨r', v', d', cell', w', rd', t', hstep'⟩ := hm
      cases hstep' with
      | act _ _ hstarted' _ _ _ =>
        have hc0 : c = 0 := by
          have h2 : decide (c = 0) = true := by
            rw [← hstartedAll m c]
            exact hstarted'
          simp only [decide_eq_true_eq] at h2
          exact h2
        exact hc hc0
  · -- no progress: no step synchronises, and the context never waits or ends
    intro hprog
    have htail : ∃ N, ∀ m, N ≤ m →
        (∀ l v, r277Label m ≠ some (.env (.fault l v))) ∧
        (∀ c pc r v cap, r277Label m ≠ some (.glitch c pc r v cap)) ∧
        r277Label m ≠ some (.env .crash) := by
      refine ⟨0, fun m _ => ⟨?_, ?_, ?_⟩⟩
      · intro l v h
        simp only [r277Label, Option.some.injEq, reduceCtorEq] at h
      · intro c pc r v cap h
        simp only [r277Label, Option.some.injEq, reduceCtorEq] at h
      · intro h
        simp only [r277Label, Option.some.injEq, reduceCtorEq] at h
    obtain ⟨m, -, hm⟩ := hprog htail 0 0 (hstarted 0) hout0 hdev0 (hended 0)
    have hentryAll : ∀ c, (M.code r277).entry c = 0 := by
      intro c
      have hcode : (M.code r277) = elaborateText (printTextOf [] r277S) :=
        code_eq_elaborate hE r277_devices
      rw [hcode]
      have h := entry_printTextOf_default (ds := ([] : List DeclLine))
        r277_declPrintable r277_textOk r277_ne c (by rfl)
      simpa only [List.length_nil] using h
    have hpcases : ∀ c', ((r277State (M := M) m).ctl c').pc = 0 ∨
        ((r277State (M := M) m).ctl c').pc = 1 ∨
        ((r277State (M := M) m).ctl c').pc = 2 := by
      intro c'
      cases m with
      | zero =>
        have hpcAll0 : ∀ c', ((M.init r277).ctl c').pc = 0 := by
          intro c''
          show (Ctl.init (M.code r277) c'').pc = 0
          simp only [Ctl.init, hentryAll c'']
        exact Or.inl (hpcAll0 c')
      | succ k =>
        by_cases hc' : c' = 0
        · subst hc'
          have h1 : ((r277State (M := M) (k + 1)).ctl 0).pc = (k + 1) % 2 := hpc (k + 1)
          rcases Nat.mod_two_eq_zero_or_one (k + 1) with hm | hm
          · exact Or.inl (h1.trans hm)
          · exact Or.inr (Or.inl (h1.trans hm))
        · have h2 : ((r277State (M := M) (k + 1)).ctl c').pc = 0 := by
            rw [hctlOther (k + 1) c' hc']
            show (Ctl.init (M.code r277) c').pc = 0
            simp only [Ctl.init, hentryAll c']
          exact Or.inl h2
    rcases hm with hadv | hendedm | ⟨t, -, -, hcrash⟩
    · rcases hadv with ⟨⟨st, v, d, cell, w, rd, hlab, -, -⟩⟩ | hw
      · simp only [r277Label, Option.some.injEq, CEv.act.injEq] at hlab
        obtain ⟨-, hb, -⟩ := hlab
        cases hb
      · cases hw with
        | answer _ hinstr _ _ _ =>
          obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r277_code_cases hE hinstr
          · cases h1
          · cases h1
        | lock _ hinstr _ _ =>
          obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r277_code_cases hE hinstr
          · cases h1
          · cases h1
        | join _ hinstr _ _ =>
          obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r277_code_cases hE hinstr
          · cases h1
          · cases h1
        | poll _ hinstr _ _ _ _ _ _ _ _ _ =>
          obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r277_code_cases hE hinstr
          · cases h1
          · cases h1
        | pollAsked _ hinstr _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r277_code_cases hE hinstr
          · cases h1
          · cases h1
        | preempt _ hinstr _ _ =>
          obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r277_code_cases hE hinstr
          · cases h1
          · cases h1
    · rw [hended m] at hendedm
      cases hendedm
    · simp only [r277Label, Option.some.injEq, reduceCtorEq] at hcrash

end Gabbro.Core.Goal.M1.RefNamed
