module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA1

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  More list refuters over machine A (NV:228), each one instruction from the start:
  lock discipline (index 7, an `unlock` of a lock nobody holds), cryptographic
  hygiene (index 4, a `crypto` through the empty handle register), confinement and
  spawn-once (indices 6 and 23, a `spawn` of context `0`, which already runs).
-/

/-- The body of the lock refuter: release lock `0`, which nobody holds. -/
def r7S : List Stmt := [.unlock 0, .stop]

/-- The lock refuter text. -/
def r7 : String := printTextOf [] r7S

theorem r7_ne : ([] : List DeclLine).length + r7S.length ≠ 0 := by
  simp only [r7S, List.length_cons, List.length_nil]; omega

theorem r7_textOk : ∀ s ∈ r7S, StmtTextOk s := by
  intro s hs
  simp only [r7S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_unlock
  · exact stmtTextOk_stop

theorem r7_wellFormed : WellFormedText r7 :=
  wellFormed_printNil r7_textOk r7_ne rfl (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r7S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- NV:228 index `7` (`LockDiscipline`): releasing a lock nobody holds. -/
theorem k3m1_nv228_j7 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r7 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 7 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r7, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r7_wellFormed, rowsHold_printNil hE r7_textOk r7_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  have hcode : M.code r7 = elaborateText r7 :=
    code_eq_elaborate hE (devices_printNil r7_textOk r7_ne)
  have hpc0 : ((M.init r7).ctl 0).pc = 0 := by
    have h1 : ((M.init r7).ctl 0).pc = (M.code r7).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r7_textOk r7_ne 0 (by rfl)
  have hinstr : (M.code r7).instr ((M.init r7).ctl 0).pc = some (.unlock 0) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r7_textOk r7_ne (i := 0)
      (s := .unlock 0) (by simp only [r7S, List.getElem?_cons_zero])
    simpa only [r7, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hexec : Exec h (M.init r7).ref 0 (((M.init r7).ctl 0).atJoin (M.code r7))
      (h.dur (.unlock 0) ((M.init r7).uarch (h.timingCell ((M.init r7).ref.dom 0)))
        (ctlView ((M.init r7).ctl 0) (.unlock 0)))
      (M.init r7).wallTimeline (.unlock 0) (some (.lockRelease 0 0))
      ((((M.init r7).ctl 0).atJoin (M.code r7)).next) :=
    Exec.unlock 0
  obtain ⟨v, hstep, -, -, -⟩ := act_from (M := M) (p := r7) (h := h)
    (u := M.init r7) (c := 0) (instr := .unlock 0) (r := some (.lockRelease 0 0))
    (l := (((M.init r7).ctl 0).atJoin (M.code r7)).next)
    (not_codeFinal_of rfl rfl (outside_zero_printNil r7_textOk r7_ne))
    (outside_zero_printNil r7_textOk r7_ne) rfl rfl hinstr hexec
  refine ⟨_, v, ReachesBy.cons _ hstep (ReachesBy.refl v), ?_⟩
  intro hg
  have h7 : LockDiscipline (M.start r7) (emitted CEv.emit _) := hg
  have h0 : ∃ r, (M.start r7).locks 0 = some (0, r) :=
    h7 0 (.lockRelease 0 0) (by rfl)
  obtain ⟨r, hr⟩ := h0
  have hl : (M.start r7).locks 0 = none := rfl
  rw [hl] at hr
  cases hr

/-- The body of the crypto refuter: `crypto` through handle register `0`, initially
    the empty handle. -/
def r4S : List Stmt := [.crypto (.num 0) none 0 none, .stop]

/-- The crypto refuter text. -/
def r4 : String := printTextOf [] r4S

theorem r4_ne : ([] : List DeclLine).length + r4S.length ≠ 0 := by
  simp only [r4S, List.length_cons, List.length_nil]; omega

theorem r4_textOk : ∀ s ∈ r4S, StmtTextOk s := by
  intro s hs
  simp only [r4S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · refine ⟨⟨True.intro, True.intro, True.intro⟩, ?_⟩
    intro w hw
    simp only [printStmt, printOperand, printOptOperand, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact wordOk_crypto_word
    · exact wordOk_numWord 0
    · exact wordOk_none_word
    · exact wordOk_numWord 0
    · exact wordOk_none_word

  · exact stmtTextOk_stop
theorem r4_wellFormed : WellFormedText r4 :=
  wellFormed_printNil r4_textOk r4_ne rfl (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r4S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- NV:228 index `4` (`CryptoHygienic`): the key handle names no key cell. -/
theorem k3m1_nv228_j4 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r4 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 4 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r4, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r4_wellFormed, rowsHold_printNil hE r4_textOk r4_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  have hcode : M.code r4 = elaborateText r4 :=
    code_eq_elaborate hE (devices_printNil r4_textOk r4_ne)
  have hpc0 : ((M.init r4).ctl 0).pc = 0 := by
    have h1 : ((M.init r4).ctl 0).pc = (M.code r4).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r4_textOk r4_ne 0 (by rfl)
  have hinstr : (M.code r4).instr ((M.init r4).ctl 0).pc =
      some (.crypto 0 none 0 none) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r4_textOk r4_ne (i := 0)
      (s := .crypto (.num 0) none 0 none)
      (by simp only [r4S, List.getElem?_cons_zero])
    simpa only [r4, elaborateStmt, elaborateOperand, List.length_nil, Option.map_none]
      using h0
  have hexec : Exec h (M.init r4).ref 0 (((M.init r4).ctl 0).atJoin (M.code r4))
      (h.dur (.crypto 0 none 0 none)
        ((M.init r4).uarch (h.timingCell ((M.init r4).ref.dom 0)))
        (ctlView ((M.init r4).ctl 0) (.crypto 0 none 0 none)))
      (M.init r4).wallTimeline (.crypto 0 none 0 none)
      (some (.crypto 0 noCap none 0 none (h.dur (.crypto 0 none 0 none) ((M.init r4).uarch (h.timingCell ((M.init
        r4).ref.dom 0))) (ctlView ((M.init r4).ctl 0) (.crypto 0 none 0 none)))))
      ((((M.init r4).ctl 0).atJoin (M.code r4)).next) := by
    have h0 := Exec.crypto (hw := h) (s := (M.init r4).ref) (c := 0)
      (l := ((M.init r4).ctl 0).atJoin (M.code r4))
      (d := h.dur (.crypto 0 none 0 none)
        ((M.init r4).uarch (h.timingCell ((M.init r4).ref.dom 0)))
        (ctlView ((M.init r4).ctl 0) (.crypto 0 none 0 none)))
      (tl := (M.init r4).wallTimeline) 0 none 0 none
    simp only [(init_atJoin_fields (M := M) (p := r4) 0).2.2.1, authMsg,
      Option.map_none] at h0
    exact h0
  obtain ⟨v, hstep, -, -, -⟩ := act_from (M := M) (p := r4) (h := h)
    (u := M.init r4) (c := 0) (instr := .crypto 0 none 0 none)
    (r := some (.crypto 0 noCap none 0 none _))
    (l := (((M.init r4).ctl 0).atJoin (M.code r4)).next)
    (not_codeFinal_of rfl rfl (outside_zero_printNil r4_textOk r4_ne))
    (outside_zero_printNil r4_textOk r4_ne) rfl rfl hinstr hexec
  refine ⟨_, v, ReachesBy.cons _ hstep (ReachesBy.refl v), ?_⟩
  intro hg
  have h4 : CryptoHygienic (M.start r4) (emitted CEv.emit _) := hg
  have h0 : ∃ cell, (M.start r4).cells noCap.loc = some cell ∧ cell.kind = .key ∧
      cell.purpose = 0 ∧ 0 < cell.size :=
    (h4.1 0 (.crypto 0 noCap none 0 none _) (by rfl)).1
  obtain ⟨cell, hcell, -, -, -⟩ := h0
  have hc : (M.start r4).cells noCap.loc = none := rfl
  rw [hc] at hcell
  cases hcell

/-- The body of the spawn refuter: spawn context `0`, which already runs. -/
def r6S : List Stmt := [.spawn (.num 0) 0, .stop]

/-- The spawn refuter text. -/
def r6 : String := printTextOf [] r6S

theorem r6_ne : ([] : List DeclLine).length + r6S.length ≠ 0 := by
  simp only [r6S, List.length_cons, List.length_nil]; omega

theorem r6_textOk : ∀ s ∈ r6S, StmtTextOk s := by
  intro s hs
  simp only [r6S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_spawn
  · exact stmtTextOk_stop

theorem r6_wellFormed : WellFormedText r6 :=
  wellFormed_printNil r6_textOk r6_ne rfl (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r6S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- The spawn step from the start state of the spawn refuter text. -/
theorem r6_step {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw} :
    ∃ es u, ReachesBy (M.step r6 h) (M.init r6) es u ∧
      es = [some (.act 0 (some (.spawn 0 0 0))
        (visibleTo (M.init r6).ref (some (.spawn 0 0 0)))
        (h.dur (.spawn 0 0) ((M.init r6).uarch (h.timingCell ((M.init r6).ref.dom 0)))
          (ctlView ((M.init r6).ctl 0) (.spawn 0 0)))
        (h.timingCell ((M.init r6).ref.dom 0))
        (h.touch ((M.init r6).uarch (h.timingCell ((M.init r6).ref.dom 0))) (.spawn 0 0)
          (touchOf ((M.init r6).ctl 0) ((((M.init r6).ctl 0).atJoin (M.code r6)).next)
            (.spawn 0 0))) (Instr.spawn 0 0).readsArrival)] := by
  have hcode : M.code r6 = elaborateText r6 :=
    code_eq_elaborate hE (devices_printNil r6_textOk r6_ne)
  have hpc0 : ((M.init r6).ctl 0).pc = 0 := by
    have h1 : ((M.init r6).ctl 0).pc = (M.code r6).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r6_textOk r6_ne 0 (by rfl)
  have hinstr : (M.code r6).instr ((M.init r6).ctl 0).pc = some (.spawn 0 0) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r6_textOk r6_ne (i := 0)
      (s := .spawn (.num 0) 0) (by simp only [r6S, List.getElem?_cons_zero])
    simpa only [r6, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hexec : Exec h (M.init r6).ref 0 (((M.init r6).ctl 0).atJoin (M.code r6))
      (h.dur (.spawn 0 0) ((M.init r6).uarch (h.timingCell ((M.init r6).ref.dom 0)))
        (ctlView ((M.init r6).ctl 0) (.spawn 0 0)))
      (M.init r6).wallTimeline (.spawn 0 0) (some (.spawn 0 0 0))
      ((((M.init r6).ctl 0).atJoin (M.code r6)).next) := by
    have h0 : Exec h (M.init r6).ref 0 (((M.init r6).ctl 0).atJoin (M.code r6))
        (h.dur (.spawn 0 0) ((M.init r6).uarch (h.timingCell ((M.init r6).ref.dom 0)))
          (ctlView ((M.init r6).ctl 0) (.spawn 0 0)))
        (M.init r6).wallTimeline (.spawn 0 0)
        (some (.spawn 0 ((((M.init r6).ctl 0).atJoin (M.code r6)).reg 0) 0))
        ((((M.init r6).ctl 0).atJoin (M.code r6)).next) := Exec.spawn 0 0
    rw [(init_atJoin_fields (M := M) (p := r6) 0).2.1] at h0
    exact h0
  obtain ⟨v, hstep, -, -, -⟩ := act_from (M := M) (p := r6) (h := h)
    (u := M.init r6) (c := 0) (instr := .spawn 0 0) (r := some (.spawn 0 0 0))
    (l := (((M.init r6).ctl 0).atJoin (M.code r6)).next)
    (not_codeFinal_of rfl rfl (outside_zero_printNil r6_textOk r6_ne))
    (outside_zero_printNil r6_textOk r6_ne) rfl rfl hinstr hexec
  exact ⟨_, v, ReachesBy.cons _ hstep (ReachesBy.refl v), rfl⟩

/-- NV:228 index `6` (`Confinement`): spawning context `0`, which already runs. -/
theorem k3m1_nv228_j6 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r6 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 6 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r6, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r6_wellFormed, rowsHold_printNil hE r6_textOk r6_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  obtain ⟨es, u, hreach, rfl⟩ := r6_step hE (h := h)
  refine ⟨_, u, hreach, ?_⟩
  intro hg
  have h6 : Confinement (M.start r6) (emitted CEv.emit _) := hg
  have h0 : (M.start r6).started 0 = false :=
    h6 0 (.spawn 0 0 0) (by rfl)
  have hs : (M.start r6).started 0 = true := rfl
  rw [hs] at h0
  cases h0

/-- NV:228 index `23` (`SpawnOnceRun`): spawning context `0`, which already runs. -/
theorem k3m1_nv228_j23 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r6 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 23 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r6, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r6_wellFormed, rowsHold_printNil hE r6_textOk r6_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  obtain ⟨es, u, hreach, rfl⟩ := r6_step hE (h := h)
  refine ⟨_, u, hreach, ?_⟩
  intro hg
  have h23 : SpawnOnceRun (M.start r6) (emitted CEv.emit _) := hg
  have h0 : (M.start r6).started 0 = false :=
    h23 0 (.spawn 0 0 0) (by rfl)
  have hs : (M.start r6).started 0 = true := rfl
  rw [hs] at h0
  cases h0

end Gabbro.Core.Goal.M1.RefAB
