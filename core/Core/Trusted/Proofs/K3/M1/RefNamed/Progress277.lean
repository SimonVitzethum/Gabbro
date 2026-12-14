module

public import Core.Trusted.Proofs.K3.M1.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The progresses refuter over A (NV:277): a constant/jump loop. It has a fair infinite
  run in which context `0` acts at every step, but no step is synchronising and the
  context never waits, ends or crashes, so `Progresses` fails on that run.
-/

/-- The body of the progresses refuter: set register `0` to `7`, then back to it. -/
def r277S : List Stmt := [.const (.num 0) 7, .jump 0]

/-- The progresses refuter text (no header). -/
def r277 : String := printTextOf [] r277S

theorem r277_ne : ([] : List DeclLine).length + r277S.length ≠ 0 := by
  simp only [r277S, List.length_cons, List.length_nil]; omega

theorem r277_declPrintable : ∀ d ∈ ([] : List DeclLine), DeclPrintable d :=
  fun d hd => by cases hd

theorem r277_textOk : ∀ s ∈ r277S, StmtTextOk s := by
  intro s hs
  simp only [r277S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_jump

theorem r277_h54 : ∀ s ∈ r277S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r277S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_const, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

/-- The declarations of `r277` are well formed (there are none). -/
theorem r277_decls : DeclsWellFormed r277 := by
  refine declsWellFormed_printTextOf (ds := []) (ss := r277S)
    r277_declPrintable r277_textOk r277_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r277_h54 <;>
    ((repeat intro) <;> simp_all only [r277S, List.mem_cons, List.not_mem_nil, or_false, false_or,
      reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq, DeclLine.entry.injEq,
      DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and, and_false,
      not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [List.filterMap_nil, List.nodup_nil])

/-- `r277` is a well-formed text. -/
theorem r277_wellFormed : WellFormedText r277 := by
  refine wellFormedText_printTextOf (ds := []) r277_declPrintable r277_textOk
    r277_ne r277_decls ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r277S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.const.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact Or.inl ⟨by simp only [List.length_nil]; omega,
          by simp only [r277S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    cases hl

/-- No devices are declared in `r277`. -/
theorem r277_devices : devicesOfText r277 = [] := by
  show devicesOfText (printTextOf [] r277S) = []
  rw [devicesOfText_printTextOf r277_declPrintable r277_textOk r277_ne]
  rfl

/-- The two instructions of `r277`. -/
theorem r277_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r277).instr pc =
      if pc = 0 then some (.const 0 7)
      else if pc = 1 then some (.jump 0) else none := by
  intro pc
  have hcode : (M.code r277) = elaborateText (printTextOf [] r277S) :=
    code_eq_elaborate hE r277_devices
  rw [hcode]
  by_cases h0 : pc = 0
  · subst h0
    have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
      r277_textOk r277_ne (i := 0) (s := .const (.num 0) 7) (by rfl)
    simp only [↓reduceIte]
    exact h
  · by_cases h1 : pc = 1
    · subst h1
      have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
        r277_textOk r277_ne (i := 1) (s := .jump 0) (by rfl)
      simp only [h0, ↓reduceIte]
      exact h
    · have hnone := elaborateText_instr_none_ge (ds := ([] : List DeclLine))
        r277_textOk r277_ne (pc := pc) (by simp only [List.length_nil, r277S,
        List.length_cons, List.length_nil]; omega)
      simp only [h0, h1, ↓reduceIte]
      exact hnone

/-- Every instruction of `r277` is the const or the jump form. -/
theorem r277_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r277).instr pc = some i) :
    (pc = 0 ∧ i = .const 0 7) ∨ (pc = 1 ∧ i = .jump 0) := by
  rw [r277_code hE] at hi
  by_cases h0 : pc = 0
  · subst h0
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h1 : pc = 1
    · subst h1
      simp only [h0, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr ⟨rfl, hi.symm⟩
    · simp only [h0, h1, ↓reduceIte] at hi
      cases hi

/-- `r277` selects rows `7` and `3`. -/
theorem r277_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r277 = [7, 3] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r277).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r277).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r277).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r277).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r277).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r277_code_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code r277).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r277_code_cases hE hpc <;> cases hcontra
  have hblindgetd : ((S.osCatalogue (osOfText r277)).map
      fun c => c.io.blind).getD false = false := by
    have hos : osOfText r277 = 0 := by
      show osOfText (printTextOf [] r277S) = 0
      rw [osOfText_printTextOf r277_declPrintable r277_textOk r277_ne]
      rfl
    rw [hos]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r277)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r277 = [] := by
    show rowsOfText (printTextOf [] r277S) = []
    rw [rowsOfText_printTextOf r277_declPrintable r277_textOk r277_ne]
    rfl
  have hf : (M.decl r277).faults = none := by
    show (Decl.ofText (printTextOf [] r277S)).faults = none
    rw [decl_faults_printTextOf r277_declPrintable r277_textOk r277_ne]
    rfl
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf, List.append_nil, List.cons_append, List.nil_append]

/-- Context `0` of `r277` starts at address `0`. -/
theorem r277_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r277).entry 0 = 0 := by
  have hcode : (M.code r277) = elaborateText (printTextOf [] r277S) :=
    code_eq_elaborate hE r277_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := ([] : List DeclLine))
    r277_declPrintable r277_textOk r277_ne 0 (by rfl)
  simpa only [List.length_nil] using h

/-- The `n`-th state of the constant/jump loop of `r277`: context `0` alternates
    between its two addresses, its register `0` holds `7` from the first step on,
    elapsed time in domain `0` is `n`, and the timeline lists `n` unit ticks. -/
def r277State {M : CodeModel} : Nat → CSys
  | 0 => M.init r277
  | (k + 1) =>
    { ref := { (M.init r277).ref with elapsed := fun d => if d = 0 then k + 1 else 0 },
      ctl := fun c => if c = 0 then
        { (Ctl.init (M.code r277) 0) with pc := (k + 1) % 2, reg := fun r => if r = 0 then 7 else 0 }
        else Ctl.init (M.code r277) c,
      uarch := fun _ => 0,
      timeline := List.replicate (k + 1) (0, 0, 1) }

/-- Every label of the loop run is the same non-synchronising act of context `0`. -/
def r277Label : Nat → Option CEv := fun _ => some (.act 0 none false 1 0 0 false)

/-- NV:277: a refused well-formed text breaking progress over A on its fair loop run. -/
theorem k3m1_nv277 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r277 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
      ∃ state label, IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧
        FairRun (M.code p) (M.decl p) h state label ∧
        ¬ M.Progresses p state label := by
  obtain ⟨h, hplat, -, -, -, hblindH, -, -, -, -, -, -, hdurEq, htouchEq, -, htcellEq,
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
  have hmod7 : 7 % 2 ^ 64 = 7 := by omega
  have hpc : ∀ n, ((r277State (M := M) n).ctl 0).pc = n % 2 := by
    intro n
    cases n with
    | zero =>
      show ((M.init r277).ctl 0).pc = 0 % 2
      simp only [CodeModel.init, codeInit, Ctl.init, r277_entry hE]
    | succ k =>
      simp only [r277State, ↓reduceIte]
  have hctl : ∀ n, ((r277State (M := M) n).ctl 0).ctl = [] := by
    intro n
    cases n <;> simp only [r277State, CodeModel.init, codeInit, Ctl.init, ↓reduceIte]
  have hstarted : ∀ n, (r277State (M := M) n).ref.started 0 = true := by
    intro n
    cases n <;> rfl
  have hended : ∀ n, (r277State (M := M) n).ref.ended 0 = false := by
    intro n
    cases n <;> rfl
  have hdom : ∀ n, (r277State (M := M) n).ref.dom 0 = 0 := by
    intro n
    cases n with
    | zero => exact hdomInit
    | succ k => exact hdomInit
  have hstep : ∀ n, CStep (M.code r277) (M.decl r277) h (r277State (M := M) n)
      (r277Label n) (r277State (M := M) (n + 1)) := by
    intro n
    have hnotfinal : ¬ CodeFinal (M.decl r277) (r277State (M := M) n) := by
      intro hfin
      have hcont2 := hfin 0 (hstarted n) hout0
      rw [hended n] at hcont2
      cases hcont2
    have hsuccRef : ∀ (ins : Instr) (d : Nat),
        (Step.apply (applyOpt (r277State (M := M) n).ref none)
          (.tick 0 d false)).elapsed =
          (fun x => if x = 0 then (r277State (M := M) n).ref.elapsed 0 + d
            else (r277State (M := M) n).ref.elapsed x) := by
      intro ins d
      cases n with
      | zero =>
        funext x
        by_cases hx : x = 0 <;>
          simp only [applyOpt, Step.apply, State.charge, upd, hdomInit, hx, ↓reduceIte, hmod7]
      | succ k =>
        funext x
        by_cases hx : x = 0 <;>
          simp only [r277State, applyOpt, Step.apply, State.charge, upd, hdom (k + 1), hx, ↓reduceIte]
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
        convert hstep0 using 2
        · simp only [r277Label, hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival]
        · simp only [r277State, CSys.mk.injEq, State.mk.injEq, Ctl.mk.injEq, hdurEq,
            htcellEq, htouchEq, applyOpt, Step.apply, hdomInit, CodeModel.init,
            codeInit, State.empty]
          refine ⟨?_, ?_, rfl, ?_⟩
          · congr 1
            funext d
            by_cases hd : d = 0 <;> simp only [upd, hd, hdomInit]
          · funext c
            by_cases hc : c = 0
            · subst hc
              simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, Ctl.atJoin, hpc 0]
              refine ⟨?_, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
              · simp
              · funext r
                by_cases hr : r = 0 <;> simp only [upd, hr, hmod7]
              · funext r
                by_cases hr : r = 0 <;>
                  simp only [upd, hr, Ctl.atJoin, Ctl.ctlLab, hctl 0, joinLabel]
            · simp only [upd, hc, ↓reduceIte, r277State]
          · simp only [List.replicate_succ', hdomInit, hdurEq, CodeModel.init, codeInit]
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
          convert hstep0 using 2
          · simp only [r277Label, hdurEq, htcellEq, htouchEq, visibleTo,
              Instr.readsArrival]
          · have hmod : (k + 1 + 1) % 2 = 1 := by omega
            simp only [r277State, CSys.mk.injEq, State.mk.injEq, Ctl.mk.injEq, hdurEq,
              htcellEq, htouchEq, applyOpt, Step.apply, hdom (k + 1)]
            refine ⟨?_, ?_, rfl, ?_⟩
            · congr 1
              funext d
              by_cases hd : d = 0 <;> simp only [upd, hd, hdom (k + 1)]
            · funext c
              by_cases hc : c = 0
              · subst hc
                simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, Ctl.atJoin, hpc (k + 1),
                  hm, hmod, hmod7]
                refine ⟨rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
                · funext r
                  by_cases hr : r = 0 <;> simp only [upd, hr, hmod7]
                · funext r
                  by_cases hr : r = 0 <;>
                    simp only [upd, hr, Ctl.atJoin, Ctl.ctlLab, hctl (k + 1), joinLabel]
              · simp only [upd, hc, ↓reduceIte, r277State]
            · simp only [List.replicate_succ', hdom (k + 1), hdurEq]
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
          convert hstep0 using 2
          · simp only [r277Label, hdurEq, htcellEq, htouchEq, visibleTo,
              Instr.readsArrival]
          · have hmod : (k + 1 + 1) % 2 = 0 := by omega
            simp only [r277State, CSys.mk.injEq, State.mk.injEq, Ctl.mk.injEq, hdurEq,
              htcellEq, htouchEq, applyOpt, Step.apply, hdom (k + 1), hmod]
            refine ⟨?_, ?_, rfl, ?_⟩
            · congr 1
              funext d
              by_cases hd : d = 0 <;> simp only [upd, hd, hdom (k + 1)]
            · funext c
              by_cases hc : c = 0
              · subst hc
                simp only [upd, ↓reduceIte, Ctl.atJoin, hmod]
                refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              · simp only [upd, hc, ↓reduceIte, r277State]
            · simp only [List.replicate_succ', hdom (k + 1), hdurEq]
  refine ⟨r277, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r277_wellFormed, hrows, r277State, r277Label, ⟨rfl, fun n => Or.inl (hstep n)⟩,
    ?_, ?_⟩
  · -- fairness: context `0` acts at every step; no other context is ever enabled
    intro c henabled n
    by_cases hc : c = 0
    · subst hc
      exact ⟨n, Nat.le_refl n, none, false, 1, 0, 0, false, rfl⟩
    · exfalso
      obtain ⟨m, -, hm⟩ := henabled 0
      obtain ⟨r', v', d', cell', w', rd', t', hstep'⟩ := hm
      simp only [CodeModel.step] at hstep'
      cases hstep' with
      | act _ _ hstarted' _ _ _ =>
        have hc0 : c = 0 := by
          cases m with
          | zero =>
            have h2 : decide (c = 0) = true := hstarted'
            exact of_decide_eq_true h2
          | succ k =>
            have h2 : decide (c = 0) = true := hstarted'
            exact of_decide_eq_true h2
        exact hc hc0
  · -- no progress: no step synchronises, and the context never waits or ends
    intro hprog
    have htail : ∃ N, ∀ m, N ≤ m →
        (∀ l v, r277Label m ≠ some (.env (.fault l v))) ∧
        (∀ c pc r v cap, r277Label m ≠ some (.glitch c pc r v cap)) ∧
        r277Label m ≠ some (.env .crash) := by
      refine ⟨0, fun m _ => ⟨?_, ?_, ?_⟩⟩ <;>
        simp only [r277Label, reduceCtorEq, ne_eq, not_false_eq_true]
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
            simp only [r277State, hc', ↓reduceIte]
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
