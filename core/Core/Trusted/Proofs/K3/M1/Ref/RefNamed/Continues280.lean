module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
public import Core.Trusted.Proofs.K3.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The continues refuter over A (NV:280): after its first step the context stands at a
  `join` on itself, which can neither be taken (the target has not ended) nor wait
  (waiting for itself is a cycle), and no outside, transient or noise step changes
  that, so `Continues` fails at that reached state.
-/

/-- The body of the continues refuter: set register `0` to `0`, then join context `0`. -/
def r280S : List Stmt := [.const (.num 0) 0, .join (.num 0), .stop]

/-- The continues refuter text (no header). -/
def r280 : String := printTextOf [] r280S

theorem r280_ne : ([] : List DeclLine).length + r280S.length ≠ 0 := by
  simp only [r280S, List.length_cons, List.length_nil]; omega

theorem r280_declPrintable : ∀ d ∈ ([] : List DeclLine), DeclPrintable d :=
  fun d hd => by cases hd

theorem r280_textOk : ∀ s ∈ r280S, StmtTextOk s := by
  intro s hs
  simp only [r280S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_join
  · exact stmtTextOk_stop

theorem r280_h54 : ∀ s ∈ r280S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r280S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_const, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_join, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_stop, printStmt]; rfl

/-- The declarations of `r280` are well formed (there are none). -/
theorem r280_decls : DeclsWellFormed r280 := by
  refine declsWellFormed_printTextOf (ds := []) (ss := r280S)
    r280_declPrintable r280_textOk r280_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r280_h54 <;>
    ((repeat intro) <;> simp_all only [r280S, List.mem_cons, List.not_mem_nil, or_false, false_or,
      reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq, DeclLine.entry.injEq,
      DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and, and_false, not_false_eq_true,
      List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some, List.append_nil, List.nodup_cons,
      List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [List.filterMap_nil, List.nodup_nil])

/-- `r280` is a well-formed text. -/
theorem r280_wellFormed : WellFormedText r280 := by
  refine wellFormedText_printTextOf (ds := []) r280_declPrintable r280_textOk
    r280_ne r280_decls rfl ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r280S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.const.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.join.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;> simp only [reduceCtorEq] at h
  · intro c l hl
    cases hl

/-- No devices are declared in `r280`. -/
theorem r280_devices : devicesOfText r280 = [] := by
  show devicesOfText (printTextOf [] r280S) = []
  rw [devicesOfText_printTextOf r280_declPrintable r280_textOk r280_ne]
  rfl

/-- The two instructions of `r280`. -/
theorem r280_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r280).instr pc =
      if pc = 0 then some (.const 0 0)
      else if pc = 1 then some (.join 0)
      else if pc = 2 then some .stop else none := by
  intro pc
  have hcode : (M.code r280) = elaborateText (printTextOf [] r280S) :=
    code_eq_elaborate hE r280_devices
  rw [hcode]
  by_cases h0 : pc = 0
  · subst h0
    have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
      r280_textOk r280_ne (i := 0) (s := .const (.num 0) 0) (by rfl)
    simp only [↓reduceIte]
    exact h
  · by_cases h1 : pc = 1
    · subst h1
      have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
        r280_textOk r280_ne (i := 1) (s := .join (.num 0)) (by rfl)
      simp only [h0, ↓reduceIte]
      exact h
    · by_cases h2 : pc = 2
      · subst h2
        have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
          r280_textOk r280_ne (i := 2) (s := .stop) (by rfl)
        simp only [h0, h1, ↓reduceIte]
        exact h
      · have hnone := elaborateText_instr_none_ge (ds := ([] : List DeclLine))
          r280_textOk r280_ne (pc := pc) (by simp only [List.length_nil, r280S,
          List.length_cons, List.length_nil]; omega)
        simp only [h0, h1, h2, ↓reduceIte]
        exact hnone

/-- Every instruction of `r280` is the const or the join form. -/
theorem r280_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r280).instr pc = some i) :
    (pc = 0 ∧ i = .const 0 0) ∨ (pc = 1 ∧ i = .join 0) ∨ (pc = 2 ∧ i = .stop) := by
  rw [r280_code hE] at hi
  by_cases h0 : pc = 0
  · subst h0
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h1 : pc = 1
    · subst h1
      simp only [h0, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr (Or.inl ⟨rfl, hi.symm⟩)
    · by_cases h2 : pc = 2
      · subst h2
        simp only [h0, h1, ↓reduceIte, Option.some.injEq] at hi
        exact Or.inr (Or.inr ⟨rfl, hi.symm⟩)
      · simp only [h0, h1, h2, ↓reduceIte] at hi
        cases hi

/-- `r280` selects rows `7` and `3`. -/
theorem r280_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r280 = [] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r280).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r280).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r280).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r280).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r280).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r280_code_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code r280).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r280_code_cases hE hpc <;> cases hcontra
  have hblindgetd : ((S.osCatalogue (osOfText r280)).map
      fun c => c.io.blind).getD false = false := by
    have hos : osOfText r280 = 0 := by
      show osOfText (printTextOf [] r280S) = 0
      rw [osOfText_printTextOf r280_declPrintable r280_textOk r280_ne]
      rfl
    rw [hos]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r280)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r280 = [] := by
    show rowsOfText (printTextOf [] r280S) = []
    rw [rowsOfText_printTextOf r280_declPrintable r280_textOk r280_ne]
    rfl
  have hf : (M.decl r280).faults = none := by
    show (Decl.ofText (printTextOf [] r280S)).faults = none
    rw [decl_faults_printTextOf r280_declPrintable r280_textOk r280_ne]
    rfl
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf, List.append_nil, List.cons_append, List.nil_append]

/-- A hardware choice satisfying the rows of `r280`. -/
theorem r280_rowsHold {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold r280 h ∧ h.cpuFaults = false := by
  obtain ⟨h, hplat, -, hcpu, -, hblindH, -, -, -, -, -, -, -, -, -, -, hholds⟩ :=
    refHwExists
  refine ⟨h, ⟨?_, hplat, ?_⟩, hcpu⟩
  · intro i hi
    rw [r280_rowsOf hE] at hi
    cases hi
  · have hos : osOfText r280 = 0 := by
      show osOfText (printTextOf [] r280S) = 0
      rw [osOfText_printTextOf r280_declPrintable r280_textOk r280_ne]
      rfl
    rw [hblindH, hos]
    rfl

/-- Context `0` of `r280` starts at address `0`. -/
theorem r280_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r280).entry 0 = 0 := by
  have hcode : (M.code r280) = elaborateText (printTextOf [] r280S) :=
    code_eq_elaborate hE r280_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := ([] : List DeclLine))
    r280_declPrintable r280_textOk r280_ne 0 (by rfl)
  simpa only [List.length_nil] using h

/-- Every context of `r280` starts at address `0`. -/
theorem r280_entry_all {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code r280).entry c = 0 := by
  intro c
  have hcode : (M.code r280) = elaborateText (printTextOf [] r280S) :=
    code_eq_elaborate hE r280_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := ([] : List DeclLine))
    r280_declPrintable r280_textOk r280_ne c (by rfl)
  simpa only [List.length_nil] using h

/-- The invariant of the reached states of `r280` after its first step: only context
    `0` has started and not ended, it stands at its `join` with register `0` holding
    `0`, and every other context stands at address `0`. -/
def Inv280 (h : Hw) (u : CSys) : Prop :=
  (∀ c, u.ref.started c = true → c = 0) ∧ u.ref.started 0 = true ∧
    u.ref.ended 0 = false ∧ (u.ctl 0).pc = 1 ∧ (u.ctl 0).reg 0 = 0 ∧
    (∀ c, c ≠ 0 → (u.ctl c).pc = 0) ∧ (u.ctl 0).ctl = []

/-- No step from an `Inv280` state that is not a crash, a fault or a register fault
    leaves the invariant, and no context acts there: the only instruction reachable
    is the join on the unended context `0`. -/
theorem inv280_step {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hcpu : h.cpuFaults = false) {s t : CSys} {e : Option CEv}
    (hs : Inv280 h s) (he : e ≠ some (.env .crash) ∧
      (∀ l v, e ≠ some (.env (.fault l v))) ∧
      ∀ c pc r v cap, e ≠ some (.glitch c pc r v cap))
    (hstep : M.step r280 h s e t) : Inv280 h t := by
  obtain ⟨hstartedAll, hstarted0, hended0, hpc0, hreg0, hpcOther, hctl0⟩ := hs
  simp only [CodeModel.step] at hstep
  cases hstep with
  | act _ _ hstarted _ hinstr hexec =>
    exfalso
    rename_i c _ _ _ _ _ _
    have hc : c = 0 := hstartedAll c hstarted
    subst hc
    rw [hpc0] at hinstr
    obtain (⟨h1eq, -⟩ | ⟨-, hcontra⟩ | ⟨h2eq, -⟩) := r280_code_cases hE hinstr
    · omega
    · subst hcontra
      cases hexec with
      | join reg hend =>
        have hregAJ : (((s.ctl 0).atJoin (M.code r280))).reg 0 = 0 := by
          rw [(ctl_atJoin_fields hctl0 (M.code r280)).2.1 0]
          exact hreg0
        rw [hregAJ, hended0] at hend
        cases hend
    · omega
  | env houtstep =>
    rename_i r
    have hrne : r ≠ .crash := fun hh => he.1 (by rw [hh])
    have hout280 : ∀ c, (M.decl r280).outside c = false := by
      intro c
      show (Decl.ofText (printTextOf [] r280S)).outside c = false
      rw [decl_outside_printTextOf r280_declPrintable r280_textOk r280_ne]
      rfl
    have hctlEq : afterOutside (M.code r280) r s.ctl = s.ctl := by
      cases r <;> simp only [afterOutside] <;> first | rfl | exact (hrne rfl).elim | (rw [hout280] at houtstep; cases houtstep.1)
    have hstartedeq : ∀ c, (r.apply s.ref).started c = s.ref.started c := by
      revert houtstep
      cases r <;> intro houtstep c <;> simp only [Step.apply, OutsideStep] at houtstep ⊢ <;>
        first | rfl | exact (hrne rfl).elim | (rw [hout280] at houtstep; cases houtstep.1)
    have hendedeq : (r.apply s.ref).ended 0 = s.ref.ended 0 := by
      revert houtstep
      cases r <;> intro houtstep <;> simp only [Step.apply, OutsideStep] at houtstep ⊢ <;>
        first | rfl | exact (hrne rfl).elim | (rw [hout280] at houtstep; cases houtstep.1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      exact hstartedAll c (hstartedeq c ▸ hc)
    · exact hstartedeq 0 ▸ hstarted0
    · exact hendedeq ▸ hended0
    · show ((afterOutside (M.code r280) r s.ctl) 0).pc = 1
      rw [hctlEq]
      exact hpc0
    · show ((afterOutside (M.code r280) r s.ctl) 0).reg 0 = 0
      rw [hctlEq]
      exact hreg0
    · intro c hc
      show ((afterOutside (M.code r280) r s.ctl) c).pc = 0
      rw [hctlEq]
      exact hpcOther c hc
    · show ((afterOutside (M.code r280) r s.ctl) 0).ctl = []
      rw [hctlEq]
      exact hctl0
  | spec =>
    refine ⟨fun c hc => hstartedAll c hc, hstarted0, hended0, hpc0, hreg0,
      hpcOther, hctl0⟩
  | noise =>
    exact ⟨hstartedAll, hstarted0, hended0, hpc0, hreg0, hpcOther, hctl0⟩
  | glitch _ hcpuf _ _ _ =>
    rw [hcpu] at hcpuf
    cases hcpuf

/-- Every state reachable from an `Inv280` state without crash, fault or register
    fault keeps the invariant. -/
theorem inv280_reach {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hcpu : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, Inv280 h s →
      ReachesBy (M.step r280 h) s es u →
      (∀ e ∈ es, e ≠ some (.env .crash) ∧ (∀ l v, e ≠ some (.env (.fault l v))) ∧
        ∀ c pc r v cap, e ≠ some (.glitch c pc r v cap)) → Inv280 h u := by
  intro s es u hs hr hexcl
  induction es generalizing s u with
  | nil =>
    cases hr with
    | refl => exact hs
  | cons e es ih =>
    cases hr with
    | cons e' hstep hr' =>
      exact ih (inv280_step hE hcpu hs (hexcl e List.mem_cons_self) hstep) hr'
        (fun e'' he'' => hexcl e'' (List.mem_cons_of_mem _ he''))

/-- No context waits in an `Inv280` state: every waiting clause needs a take, lock,
    load or preempt instruction, except the join clause, which waits on a context
    waiting in the same state -- excluded by induction on the waiting derivation. -/
theorem inv280_notWaiting {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} {u : CSys} (hu : Inv280 h u) {c : Ctx} :
    ¬ Waiting (M.code r280) (deviceCtx r280) u c := by
  obtain ⟨hstartedAll, hstarted0, hended0, hpc0, hreg0, hpcOther, -⟩ := hu
  have hcode0 : (M.code r280).instr 0 = some (.const 0 0) := by
    rw [r280_code hE]; simp only [↓reduceIte]
  have hcode1 : (M.code r280).instr 1 = some (.join 0) := by
    rw [r280_code hE]
    simp only [show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte]
  have hpcases : ∀ c', (u.ctl c').pc = 0 ∨ (u.ctl c').pc = 1 := by
    intro c'
    by_cases hc' : c' = 0
    · subst hc'
      exact Or.inr hpc0
    · exact Or.inl (hpcOther c' hc')
  intro hw
  induction hw with
  | answer _ hinstr _ _ _ =>
    rename_i c _ _ _ _ _ _
    by_cases hc : c = 0
    · subst hc
      rw [hpc0, hcode1] at hinstr
      cases hinstr
    · rw [hpcOther c hc, hcode0] at hinstr
      cases hinstr
  | lock _ _ _ _ ih => exact ih
  | join _ _ _ _ ih => exact ih
  | poll _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | pollAsked _ hinstr _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rcases hpcases _ with hpc | hpc
    · rw [hpc, hcode0] at hinstr
      cases hinstr
    · rw [hpc, hcode1] at hinstr
      cases hinstr
  | preempt _ _ _ _ ih => exact ih

/-- NV:280: a refused well-formed text breaking continuation over A. -/
theorem k3m1_nv280 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r280 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧
      ¬ M.Continues p h := by
  obtain ⟨h, hrows, hcpu⟩ := r280_rowsHold hE
  refine ⟨r280, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r280_wellFormed, hrows, hcpu, ?_⟩
  intro hcont
  have hpcInit : ((M.init r280).ctl 0).pc = 0 := by
    show (Ctl.init (M.code r280) 0).pc = 0
    simp only [Ctl.init, r280_entry hE]
  have hinstrInit : (M.code r280).instr ((M.init r280).ctl 0).pc =
      some (.const 0 0) := by
    rw [hpcInit, r280_code hE]
    simp only [↓reduceIte]
  have hstartedInit : (M.init r280).ref.started 0 = true := rfl
  have hendedInit : (M.init r280).ref.ended 0 = false := rfl
  have houtInit : (M.decl r280).outside 0 = false := by
    show (Decl.ofText (printTextOf [] r280S)).outside 0 = false
    rw [decl_outside_printTextOf r280_declPrintable r280_textOk r280_ne]
    rfl
  have hnotfinalInit : ¬ CodeFinal (M.decl r280) (M.init r280) := by
    intro hfin
    have hcont2 := hfin 0 hstartedInit houtInit
    rw [hendedInit] at hcont2
    cases hcont2
  have hexec : ∃ r l, Exec h (M.init r280).ref 0
      (((M.init r280).ctl 0).atJoin (M.code r280))
      (h.dur (.const 0 0) ((M.init r280).uarch (h.timingCell ((M.init r280).ref.dom 0)))
        (ctlView ((M.init r280).ctl 0) (.const 0 0)))
      (M.init r280).wallTimeline (.const 0 0) r l :=
    ⟨_, _, Exec.const 0 0⟩
  obtain ⟨r0, l0, hexec⟩ := hexec
  have hstep0 := CStep.act hnotfinalInit houtInit hstartedInit hendedInit
    hinstrInit hexec
  obtain ⟨e1, u1, hstep1, r1, v1, d1, cell1, w1, rd1, hev1⟩ :
      ∃ e u1, M.step r280 h (M.init r280) e u1 ∧
        ∃ r v d cell w rd, e = some (.act 0 r v d cell w rd) :=
    ⟨_, _, hstep0, _, _, _, _, _, _, rfl⟩
  have hinv1 : Inv280 h u1 := by
    rw [hev1] at hstep1
    simp only [CodeModel.step] at hstep1
    cases hstep1 with
    | act _ _ hstarted _ hinstrf hexecf =>
      rw [hpcInit] at hinstrf
      obtain (⟨-, hi⟩ | ⟨h1eq, -⟩ | ⟨h2eq, -⟩) := r280_code_cases hE hinstrf
      · rw [hi] at hexecf
        cases hexecf with
        | const r n =>
          have hpcAJ : (((M.init r280).ctl 0).atJoin (M.code r280)).pc = 0 := hpcInit
          have hctlAJ : (((M.init r280).ctl 0).atJoin (M.code r280)).ctl = [] := by
            simp only [CodeModel.init, codeInit, Ctl.atJoin, Ctl.init, List.filter_nil]
          refine ⟨?_, hstartedInit, hendedInit, ?_, ?_, ?_, ?_⟩
          · intro c hc
            have hdec : decide (c = 0) = true := hc
            simp only [decide_eq_true_eq] at hdec
            exact hdec
          · simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, hpcAJ]
          · simp only [upd, ↓reduceIte, Ctl.next, Ctl.set]
          · intro c hc0
            simp only [upd, hc0, ↓reduceIte]
            show (Ctl.init (M.code r280) c).pc = 0
            simp only [Ctl.init, r280_entry_all hE c]
          · simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, hctlAJ]
      · omega
      · omega
  have hreach1 : ReachesBy (M.step r280 h) (M.init r280) [e1] u1 :=
    ReachesBy.cons _ hstep1 (ReachesBy.refl _)
  have hdev0 : deviceCtx r280 0 = false := by
    simp only [deviceCtx, r280_devices, List.any_nil]
  obtain hcont1 := hcont [e1] u1 0 hreach1 hinv1.2.1 houtInit hdev0 hinv1.2.2.1
  rcases hcont1 with hw | ⟨es', u', r, v, d, cell, w, rd, t, hreach', hcrash',
    hfault', hglitch', hstepf, -, -⟩
  · exact inv280_notWaiting hE hinv1 hw
  · have hinv' : Inv280 h u' := by
      refine inv280_reach hE hcpu hinv1 hreach' ?_
      intro e he
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        exact hcrash' (heq ▸ he)
      · intro l v heq
        exact hfault' l v (heq ▸ he)
      · intro c pc r v cap heq
        exact hglitch' c pc r v cap (heq ▸ he)
    simp only [CodeModel.step] at hstepf
    obtain ⟨hstartedAll, -, hended0, hpc0, hreg0, -, hctl0⟩ := hinv'
    cases hstepf with
    | act _ _ _ _ hinstrf hexecf =>
      rw [hpc0] at hinstrf
      obtain (⟨h1eq, -⟩ | ⟨-, hcontra⟩ | ⟨h2eq, -⟩) := r280_code_cases hE hinstrf
      · omega
      · subst hcontra
        cases hexecf with
        | join reg hend =>
          have hregAJ : (((u'.ctl 0).atJoin (M.code r280))).reg 0 = 0 := by
            rw [(ctl_atJoin_fields hctl0 (M.code r280)).2.1 0]
            exact hreg0
          rw [hregAJ, hended0] at hend
          cases hend
      · omega

end Gabbro.Core.Goal.M1.RefNamed
