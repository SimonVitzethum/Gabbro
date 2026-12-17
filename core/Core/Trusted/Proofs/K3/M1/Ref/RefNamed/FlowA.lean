module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The flows refuter over A (NV:305): a sending loop whose only send carries label `1`
  on channel `0` while every channel sits at level `0`, so its first step already
  breaks `FlowsKept`.
-/

/-- The body of the flows refuter: a send of label `1` on channel `0`, then back. -/
def r305S : List Stmt := [.send (.num 0) (.num 0) 1 0 false none, .jump 0]

/-- The flows refuter text (no header). -/
def r305 : String := printTextOf [] r305S

theorem r305_ne : ([] : List DeclLine).length + r305S.length ≠ 0 := by
  simp only [r305S, List.length_cons, List.length_nil]; omega

theorem r305_textOk : ∀ s ∈ r305S, StmtTextOk s := by
  intro s hs
  simp only [r305S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

theorem r305_h54 : ∀ s ∈ r305S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r305S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_send_none, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

/-- The declarations of `r305` are well formed (there are none). -/
theorem r305_decls : DeclsWellFormed r305 := by
  refine declsWellFormed_printTextOf (ds := []) (ss := r305S)
    (fun d hd => by cases hd) r305_textOk r305_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r305_h54 <;>
    ((repeat intro) <;> simp_all only [r305S, List.mem_cons, List.not_mem_nil, or_false, false_or,
      reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq, DeclLine.entry.injEq,
      DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and, and_false, not_false_eq_true,
      List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some, List.append_nil, List.nodup_cons,
      List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [List.filterMap_nil, List.nodup_nil])

/-- `r305` is a well-formed text. -/
theorem r305_wellFormed : WellFormedText r305 := by
  refine wellFormedText_printTextOf (ds := []) (fun d hd => by cases hd) r305_textOk
    r305_ne r305_decls rfl ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r305S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact Or.inl ⟨by simp only [List.length_nil]; omega,
          by simp only [r305S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    cases hl

/-- No devices are declared in `r305`. -/
theorem r305_devices : devicesOfText r305 = [] := by
  show devicesOfText (printTextOf [] r305S) = []
  rw [devicesOfText_printTextOf (fun d hd => by cases hd) r305_textOk r305_ne]
  rfl

/-- The two instructions of `r305`. -/
theorem r305_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r305).instr pc =
      if pc = 0 then some (.send 0 0 1 0 false none)
      else if pc = 1 then some (.jump 0) else none := by
  intro pc
  have hcode : (M.code r305) = elaborateText (printTextOf [] r305S) :=
    code_eq_elaborate hE r305_devices
  rw [hcode]
  by_cases h0 : pc = 0
  · subst h0
    have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
      r305_textOk r305_ne (i := 0) (s := .send (.num 0) (.num 0) 1 0 false none) (by rfl)
    simp only [↓reduceIte]
    exact h
  · by_cases h1 : pc = 1
    · subst h1
      have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
        r305_textOk r305_ne (i := 1) (s := .jump 0) (by rfl)
      simp only [h0, ↓reduceIte]
      exact h
    · have hnone := elaborateText_instr_none_ge (ds := ([] : List DeclLine))
        r305_textOk r305_ne (pc := pc) (by simp only [List.length_nil, r305S,
        List.length_cons, List.length_nil]; omega)
      simp only [h0, h1, ↓reduceIte]
      exact hnone

/-- Every instruction of `r305` is the send or the jump form. -/
theorem r305_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r305).instr pc = some i) :
    (pc = 0 ∧ i = .send 0 0 1 0 false none) ∨ (pc = 1 ∧ i = .jump 0) := by
  rw [r305_code hE] at hi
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

/-- `r305` selects rows `7` and `3`. -/
theorem r305_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r305 = [7, 3] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r305).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r305).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r305).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r305).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r305).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r305_code_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code r305).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r305_code_cases hE hpc <;> cases hcontra
  have hblindgetd : ((S.osCatalogue (osOfText r305)).map
      fun c => c.io.blind).getD false = false := by
    have hos : osOfText r305 = 0 := by
      show osOfText (printTextOf [] r305S) = 0
      rw [osOfText_printTextOf (fun d hd => by cases hd) r305_textOk r305_ne]
      rfl
    rw [hos]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r305)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r305 = [] := by
    show rowsOfText (printTextOf [] r305S) = []
    rw [rowsOfText_printTextOf (fun d hd => by cases hd) r305_textOk r305_ne]
    rfl
  have hf : (M.decl r305).faults = none := by
    show (Decl.ofText (printTextOf [] r305S)).faults = none
    rw [decl_faults_printTextOf (fun d hd => by cases hd) r305_textOk r305_ne]
    rfl
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf, List.append_nil, List.cons_append, List.nil_append]

/-- A hardware choice satisfying the rows of `r305`. -/
theorem r305_rowsHold {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold r305 h := by
  obtain ⟨h, hplat, hfaults, -, -, hblindH, -, -, -, -, -, -, -, -, -, -, hholds⟩ :=
    refHwExists
  refine ⟨h, ⟨?_, hplat, ?_⟩⟩
  · intro i hi
    rw [r305_rowsOf hE] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · have hmem7 : (7 : Nat) ∈ [3, 5, 7, 10, 12, 15] :=
        List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 List.mem_cons_self)
      exact hholds 7 hmem7
    · have hmem3 : (3 : Nat) ∈ [3, 5, 7, 10, 12, 15] := List.mem_cons_self
      exact hholds 3 hmem3
  · have hos : osOfText r305 = 0 := by
      show osOfText (printTextOf [] r305S) = 0
      rw [osOfText_printTextOf (fun d hd => by cases hd) r305_textOk r305_ne]
      rfl
    rw [hblindH, hos]
    rfl

/-- Context `0` of `r305` starts at address `0`. -/
theorem r305_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r305).entry 0 = 0 := by
  have hcode : (M.code r305) = elaborateText (printTextOf [] r305S) :=
    code_eq_elaborate hE r305_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := ([] : List DeclLine))
    (fun d hd => by cases hd) r305_textOk r305_ne 0 (by rfl)
  simpa only [List.length_nil] using h

/-- NV:305: a refused well-formed text breaking the flow leg over A at its first step. -/
theorem k3m1_nv305 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r305 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ¬ FlowsKept (M.step p h) (M.code p) (M.decl p).level (M.init p) := by
  obtain ⟨h, hrows⟩ := r305_rowsHold hE
  refine ⟨r305, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r305_wellFormed, hrows,
    (hrows.1 3 (by rw [r305_rowsOf hE]; exact List.mem_cons_of_mem 7 (List.mem_singleton_self 3))),
    (hrows.1 7 (by rw [r305_rowsOf hE]; exact List.mem_cons_self)), ?_⟩
  intro hfk
  have hpc : ((M.init r305).ctl 0).pc = 0 := by
    show (Ctl.init (M.code r305) 0).pc = 0
    simp only [Ctl.init, r305_entry hE]
  have hinstr : (M.code r305).instr ((M.init r305).ctl 0).pc =
      some (.send 0 0 1 0 false none) := by
    rw [hpc, r305_code hE]
    simp only [↓reduceIte]
  have hstarted : (M.init r305).ref.started 0 = true := rfl
  have hended : (M.init r305).ref.ended 0 = false := rfl
  have hout : (M.decl r305).outside 0 = false := by
    show (Decl.ofText (printTextOf [] r305S)).outside 0 = false
    rw [decl_outside_printTextOf (fun d hd => by cases hd) r305_textOk r305_ne]
    rfl
  have hnotfinal : ¬ CodeFinal (M.decl r305) (M.init r305) := by
    intro hfin
    have hcont := hfin 0 hstarted hout
    rw [hended] at hcont
    cases hcont
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h (M.init r305).ref 0
      (((M.init r305).ctl 0).atJoin (M.code r305))
      (h.dur (.send 0 0 1 0 false none)
        ((M.init r305).uarch (h.timingCell ((M.init r305).ref.dom 0)))
        (ctlView ((M.init r305).ctl 0) (.send 0 0 1 0 false none)))
      (M.init r305).wallTimeline (.send 0 0 1 0 false none) r l :=
    ⟨_, _, Exec.send 0 0 1 0 false none⟩
  have hstep0 := CStep.act hnotfinal hout hstarted hended hinstr hexec
  obtain ⟨e, u1, hstep, r, v, d, cell, w, rd, he⟩ :
      ∃ e u1, M.step r305 h (M.init r305) e u1 ∧
        ∃ r v d cell w rd, e = some (.act 0 r v d cell w rd) :=
    ⟨_, _, hstep0, _, _, _, _, _, _, rfl⟩
  have htr : Trace (M.step r305 h) (M.init r305) [(e, u1)] :=
    Trace.cons hstep (Trace.nil _)
  have hkact : (([(e, u1)] : List (Option CEv × CSys))[0]?).map Prod.fst =
      some (some (.act 0 r v d cell w rd)) := by
    show some e = some (some (.act 0 r v d cell w rd))
    rw [he]
  have hins : (M.code r305).instr ((preState (M.init r305) [(e, u1)] 0).ctl 0).pc =
      some (.send 0 0 1 0 false none) := hinstr
  have hfl : Flows (((shadowOf (M.code r305) (M.init r305) [(e, u1)] 0 0).at
      ((M.init r305).ctl 0).pc).sendLab 0 0 1 false (((M.init r305).ctl 0).rel 0)) 0 :=
    hfk [(e, u1)] htr 0 0 r v d cell w rd (.send 0 0 1 0 false none) hkact hins
  have hrel0 : ((M.init r305).ctl 0).rel 0 = false := rfl
  have hsendlab : ((shadowOf (M.code r305) (M.init r305) [(e, u1)] 0 0).at
      ((M.init r305).ctl 0).pc).sendLab 0 0 1 false (((M.init r305).ctl 0).rel 0) = 1 := by
    have hsh : shadowOf (M.code r305) (M.init r305) [(e, u1)] 0 0 = Shadow.empty := rfl
    rw [hsh]
    simp only [Shadow.at, Shadow.sendLab, Shadow.ctlLab, Shadow.empty,
      List.filter_nil, List.foldl_nil, hrel0, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, ite_false,
      Nat.or_zero, Nat.zero_or]
  rw [hsendlab] at hfl
  exact absurd hfl (by decide)

end Gabbro.Core.Goal.M1.RefNamed
