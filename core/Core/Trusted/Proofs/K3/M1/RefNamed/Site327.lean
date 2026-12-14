module

public import Core.Trusted.Proofs.K3.M1.RefNamed.Common
public import Core.Trusted.Proofs.K3.M1.LineSites
public import Core.Trusted.Proofs.K3.A.StepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The site-reached refuter (NV:327): a jump over a send. The skipped send stands at
  site `0`; no run of A and no execution of B ever acts on it, since the jump at
  address `0` goes straight to the second send at address `2` and there is no
  fallthrough into address `1`.
-/

/-- The body of the refuter: jump to the tail send, a skipped send, the tail send,
    and back. -/
def r327S : List Stmt :=
  [.jump 2, .send (.num 0) (.num 0) 1 0 false none,
    .send (.num 0) (.num 0) 1 0 false none, .jump 2]

/-- The refuter text (no header). -/
def r327 : String := printTextOf [] r327S

theorem r327_ne : ([] : List DeclLine).length + r327S.length ≠ 0 := by
  simp only [r327S, List.length_cons, List.length_nil]; omega

theorem r327_declPrintable : ∀ d ∈ ([] : List DeclLine), DeclPrintable d :=
  fun d hd => by cases hd

theorem r327_textOk : ∀ s ∈ r327S, StmtTextOk s := by
  intro s hs
  simp only [r327S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact stmtTextOk_jump
  · exact stmtTextOk_send_none
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

theorem r327_h54 : ∀ s ∈ r327S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r327S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_send_none, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_send_none, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

/-- The declarations of `r327` are well formed (there are none). -/
theorem r327_decls : DeclsWellFormed r327 := by
  refine declsWellFormed_printTextOf (ds := []) (ss := r327S)
    r327_declPrintable r327_textOk r327_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r327_h54 <;>
    ((repeat intro) <;> simp_all only [r327S, List.mem_cons, List.not_mem_nil, or_false, false_or,
      reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq, DeclLine.entry.injEq,
      DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and, and_false, not_false_eq_true,
      List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some, List.append_nil, List.nodup_cons,
      List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [List.filterMap_nil, List.nodup_nil])

/-- `r327` is a well-formed text. -/
theorem r327_wellFormed : WellFormedText r327 := by
  refine wellFormedText_printTextOf (ds := []) r327_declPrintable r327_textOk
    r327_ne r327_decls ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r327S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact Or.inl ⟨by simp only [List.length_nil]; omega,
          by simp only [r327S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact Or.inl ⟨by simp only [List.length_nil]; omega,
          by simp only [r327S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    cases hl

/-- No devices are declared in `r327`. -/
theorem r327_devices : devicesOfText r327 = [] := by
  show devicesOfText (printTextOf [] r327S) = []
  rw [devicesOfText_printTextOf r327_declPrintable r327_textOk r327_ne]
  rfl

/-- The four instructions of `r327`. -/
theorem r327_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r327).instr pc =
      if pc = 0 then some (.jump 2)
      else if pc = 1 then some (.send 0 0 1 0 false none)
      else if pc = 2 then some (.send 0 0 1 0 false none)
      else if pc = 3 then some (.jump 2) else none := by
  intro pc
  have hcode : (M.code r327) = elaborateText (printTextOf [] r327S) :=
    code_eq_elaborate hE r327_devices
  rw [hcode]
  by_cases h0 : pc = 0
  · subst h0
    have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
      r327_textOk r327_ne (i := 0) (s := .jump 2) (by rfl)
    simp only [↓reduceIte]
    exact h
  · by_cases h1 : pc = 1
    · subst h1
      have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
        r327_textOk r327_ne (i := 1) (s := .send (.num 0) (.num 0) 1 0 false none) (by rfl)
      simp only [h0, ↓reduceIte]
      exact h
    · by_cases h2 : pc = 2
      · subst h2
        have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
          r327_textOk r327_ne (i := 2) (s := .send (.num 0) (.num 0) 1 0 false none) (by rfl)
        simp only [h0, h1, ↓reduceIte]
        exact h
      · by_cases h3 : pc = 3
        · subst h3
          have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
            r327_textOk r327_ne (i := 3) (s := .jump 2) (by rfl)
          simp only [h0, h1, h2, ↓reduceIte]
          exact h
        · have hnone := elaborateText_instr_none_ge (ds := ([] : List DeclLine))
            r327_textOk r327_ne (pc := pc) (by simp only [List.length_nil, r327S,
            List.length_cons, List.length_nil]; omega)
          simp only [h0, h1, h2, h3, ↓reduceIte]
          exact hnone

/-- Every instruction of `r327` is the jump or the send form. -/
theorem r327_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r327).instr pc = some i) :
    (pc = 0 ∧ i = .jump 2) ∨ (pc = 1 ∧ i = .send 0 0 1 0 false none) ∨
      (pc = 2 ∧ i = .send 0 0 1 0 false none) ∨ (pc = 3 ∧ i = .jump 2) := by
  rw [r327_code hE] at hi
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
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))
      · by_cases h3 : pc = 3
        · subst h3
          simp only [h0, h1, h2, ↓reduceIte, Option.some.injEq] at hi
          exact Or.inr (Or.inr (Or.inr ⟨rfl, hi.symm⟩))
        · simp only [h0, h1, h2, h3, ↓reduceIte] at hi
          cases hi

/-- `r327` selects rows `7` and `3`. -/
theorem r327_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r327 = [7, 3] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r327).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r327).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r327).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r327).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r327).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) :=
        r327_code_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code r327).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) :=
      r327_code_cases hE hpc <;> cases hcontra
  have hblindgetd : ((S.osCatalogue (osOfText r327)).map
      fun c => c.io.blind).getD false = false := by
    have hos : osOfText r327 = 0 := by
      show osOfText (printTextOf [] r327S) = 0
      rw [osOfText_printTextOf r327_declPrintable r327_textOk r327_ne]
      rfl
    rw [hos]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r327)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r327 = [] := by
    show rowsOfText (printTextOf [] r327S) = []
    rw [rowsOfText_printTextOf r327_declPrintable r327_textOk r327_ne]
    rfl
  have hf : (M.decl r327).faults = none := by
    show (Decl.ofText (printTextOf [] r327S)).faults = none
    rw [decl_faults_printTextOf r327_declPrintable r327_textOk r327_ne]
    rfl
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf, List.append_nil, List.cons_append, List.nil_append]

/-- A hardware choice satisfying the rows of `r327`. -/
theorem r327_rowsHold {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold r327 h := by
  obtain ⟨h, hplat, hfaults, -, -, hblindH, -, -, -, -, -, -, -, -, -, -, hholds⟩ :=
    refHwExists
  refine ⟨h, ⟨?_, hplat, ?_⟩⟩
  · intro i hi
    rw [r327_rowsOf hE] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · have hmem7 : (7 : Nat) ∈ [3, 5, 7, 10, 12, 15] :=
        List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 List.mem_cons_self)
      exact hholds 7 hmem7
    · have hmem3 : (3 : Nat) ∈ [3, 5, 7, 10, 12, 15] := List.mem_cons_self
      exact hholds 3 hmem3
  · have hos : osOfText r327 = 0 := by
      show osOfText (printTextOf [] r327S) = 0
      rw [osOfText_printTextOf r327_declPrintable r327_textOk r327_ne]
      rfl
    rw [hblindH, hos]
    rfl

/-- Every context of `r327` starts at address `0`. -/
theorem r327_entry_all {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code r327).entry c = 0 := by
  intro c
  have hcode : (M.code r327) = elaborateText (printTextOf [] r327S) :=
    code_eq_elaborate hE r327_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := ([] : List DeclLine))
    r327_declPrintable r327_textOk r327_ne c (by rfl)
  simpa only [List.length_nil] using h

/-- The two send sites of `r327`. -/
theorem r327_sitesOf : sitesOf r327 = [[Effect.send], [Effect.send]] := by
  show sitesOf (printTextOf [] r327S) = [[Effect.send], [Effect.send]]
  rw [sitesOf_printTextOf r327_textOk r327_ne]
  simp only [r327S, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, lineSites_printStmt_jump, lineSites_printStmt_send]

theorem r327_siteOfAddr {pc : Nat} (hpc : siteOfAddr r327 pc = some 0) : pc = 1 := by
  have hline : ∀ i, i < 4 → lineOfAddr r327 i = some i := by
    intro i hi
    show lineOfAddr (printTextOf [] r327S) i = some i
    have h := lineOfAddr_printTextOf_body (ds := ([] : List DeclLine)) (ss := r327S)
      r327_textOk r327_ne (i := i)
      (by simp only [r327S, List.length_cons, List.length_nil]; omega)
    simpa only [List.length_nil, Nat.zero_add] using h
  have hprog : progLinesOf r327 =
      [joinWords (printStmt (.jump 2)),
        joinWords (printStmt (.send (.num 0) (.num 0) 1 0 false none)),
        joinWords (printStmt (.send (.num 0) (.num 0) 1 0 false none)),
        joinWords (printStmt (.jump 2))] := by
    show progLinesOf (printTextOf [] r327S) = _
    rw [progLinesOf_printTextOf r327_textOk r327_ne]
    rfl
  have hraw : (rawLines r327).length = 4 := by
    show (rawLines (printTextOf [] r327S)).length = 4
    rw [rawLines_printTextOf r327_textOk r327_ne]
    simp only [r327S, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      List.length_append]
  have hdiff : (splitCharsAll (· == '\n') (stripText 0 r327.toList)).length -
      (progLinesOf r327).length = 0 := by
    show (rawLines r327).length - (progLinesOf r327).length = 0
    rw [hraw, hprog]
    simp only [List.length_cons, List.length_nil]
  have hdiff2 : (splitCharsAll (· == '\n') (stripText 0 r327.toList)).length -
      (0 + 1 + 1 + 1 + 1) = 0 := by
    have h4 : (splitCharsAll (· == '\n') (stripText 0 r327.toList)).length = 4 := hraw
    rw [h4]
  by_cases hlt : pc < 4
  · have hsite : siteOfText r327 pc =
        if pc = 1 then some 0 else if pc = 2 then some 1 else none := by
      by_cases h1 : pc = 1
      · subst h1
        simp only [siteOfText, hdiff, hdiff2, hprog, ↓reduceIte, List.getElem?_cons_succ,
          List.getElem?_cons_zero, lineSites_printStmt_send, lineSites_printStmt_jump,
          List.isEmpty_cons, List.isEmpty_nil, Bool.not_false, ite_true, Nat.sub_zero,
          List.take_succ_cons, List.take_zero, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_cons, List.length_nil]
        simp only [show ¬ ((1 : Nat) < 0) by omega, Bool.false_eq_true, ↓reduceIte]
      · by_cases h2 : pc = 2
        · subst h2
          simp only [siteOfText, hdiff, hdiff2, hprog, ↓reduceIte, h1,
            List.getElem?_cons_succ, List.getElem?_cons_zero,
            lineSites_printStmt_send, lineSites_printStmt_jump,
            List.isEmpty_cons, List.isEmpty_nil, Bool.not_false, ite_true,
            List.take_succ_cons, List.take_zero, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_cons, List.length_nil]
          simp only [show ¬ ((2 : Nat) < 0) by omega, Bool.false_eq_true, ↓reduceIte,
            List.nil_append, List.length_cons, List.length_nil]
        · have h03 : pc = 0 ∨ pc = 3 := by omega
          rcases h03 with rfl | rfl
          · simp only [siteOfText, hdiff, hdiff2, hprog, ↓reduceIte, h1, h2,
              List.getElem?_cons_zero, lineSites_printStmt_jump, List.isEmpty_nil,
              ite_true, Nat.sub_zero, List.length_cons, List.length_nil]
            simp only [show ¬ ((0 : Nat) < 0) by omega, Bool.false_eq_true, ite_false,
              ite_true, ↓reduceIte]
          · simp only [siteOfText, hdiff, hdiff2, hprog, ↓reduceIte, h1, h2,
              show ¬ ((3 : Nat) = 1) by omega, show ¬ ((3 : Nat) = 2) by omega,
              List.getElem?_cons_succ, List.getElem?_cons_zero, lineSites_printStmt_jump,
              List.isEmpty_nil, ite_true, Nat.sub_zero, List.length_cons, List.length_nil]
            simp only [show ¬ ((3 : Nat) < 0) by omega, Bool.false_eq_true, ite_false,
              ite_true, ↓reduceIte]
    rw [siteOfAddr, hline pc hlt, Option.bind_some, hsite] at hpc
    by_cases h1 : pc = 1
    · exact h1
    · by_cases h2 : pc = 2
      · subst h2
        simp only [h1, ↓reduceIte] at hpc
        cases hpc
      · simp only [h1, h2, ↓reduceIte] at hpc
        cases hpc
  · have hnone : lineOfAddr r327 pc = none := by
      have hlen : (placed r327).length = 4 :=
        placed_length_printTextOf r327_textOk r327_ne
      have hget : (placed r327)[pc]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [hlen]; omega)
      simp only [lineOfAddr, hget, Option.bind_none]
    rw [siteOfAddr, hnone] at hpc
    cases hpc

/-- The invariant of the reached states of `r327`: every context stands at the head
    jump, at the tail send, or at the tail jump. -/
def Inv327 (u : CSys) : Prop :=
  ∀ c, (u.ctl c).pc = 0 ∨ (u.ctl c).pc = 2 ∨ (u.ctl c).pc = 3

theorem inv327_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    Inv327 (M.init r327) := by
  intro c
  refine Or.inl ?_
  show (Ctl.init (M.code r327) c).pc = 0
  simp only [Ctl.init, r327_entry_all hE c]

/-- One step of `r327` keeps the jump-over-send invariant. -/
theorem inv327_step {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    {s t : CSys} {e : Option CEv} (hs : Inv327 s) (hstep : M.step r327 h s e t) :
    Inv327 t := by
  intro c'
  simp only [CodeModel.step] at hstep
  cases hstep with
  | @act c _ _ _ _ _ _ _ hinstr hexec =>
    by_cases hc' : c' = c
    · subst hc'
      simp only [upd, ↓reduceIte]
      obtain (hpc0 | hpc2 | hpc3) := hs c'
      · rw [hpc0] at hinstr
        obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
          r327_code_cases hE hinstr
        · subst hins
          cases hexec with
          | jump k => exact Or.inr (Or.inl rfl)
        · omega
        · omega
        · omega
      · rw [hpc2] at hinstr
        obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
          r327_code_cases hE hinstr
        · omega
        · omega
        · subst hins
          cases hexec with
          | send _ _ _ _ _ _ => exact Or.inr (Or.inr (by
              simp only [Ctl.next, Ctl.atJoin, hpc2]))
        · omega
      · rw [hpc3] at hinstr
        obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
          r327_code_cases hE hinstr
        · omega
        · omega
        · omega
        · subst hins
          cases hexec with
          | jump k => exact Or.inr (Or.inl rfl)
    · simp only [upd, hc', ↓reduceIte]
      exact hs c'
  | @env r _ _ =>
    by_cases hr : r = .crash
    · subst hr
      refine Or.inl ?_
      show ((afterOutside (M.code r327) .crash s.ctl) c').pc = 0
      simp only [afterOutside, Ctl.init, r327_entry_all hE c']
    · have heq : afterOutside (M.code r327) r s.ctl = s.ctl := by
        cases r <;> simp only [afterOutside] <;> exact absurd rfl hr
      rw [heq]
      exact hs c'
  | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hs c'
  | @noise _ _ _ _ => exact hs c'
  | @glitch c _ _ _ _ _ _ _ _ =>
    by_cases hc' : c' = c
    · subst hc'
      simp only [upd, ↓reduceIte, Ctl.set]
      exact hs c'
    · simp only [upd, hc', ↓reduceIte]
      exact hs c'

/-- The invariant holds before every step of a trace from an invariant state. -/
theorem inv327_preState {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw} :
    ∀ {u : CSys} {tr : List (Option CEv × CSys)}, Inv327 u →
      Trace (M.step r327 h) u tr → ∀ k, Inv327 (preState u tr k) := by
  intro u tr hu htr
  induction htr with
  | nil s =>
    intro k
    cases k with
    | zero => exact hu
    | succ j =>
      simp only [preState, List.getLast?_nil, List.getElem?_nil, Option.map_none,
        Option.getD_none]
      exact hu
  | cons hstep _ ih =>
    rename_i s0 v0 e0 tr' htr'
    intro k
    cases k with
    | zero => exact hu
    | succ j =>
      rw [preState_cons_succ]
      exact ih (inv327_step hE hu hstep) j

/-- Every control a context of `r327` comes to over B stands at the head jump, the
    tail send, or the tail jump. -/
theorem visits327_pc {M : CodeModel} (hE : M.elaborate = elaborateText) {x : Execution}
    {hw : Hw} {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)} {u : TCtl} {rest : List (Nat × Ev)},
      Visits x (M.code r327) hw c t evs u rest →
      (t.pc = 0 ∨ t.pc = 2 ∨ t.pc = 3) → (u.pc = 0 ∨ u.pc = 2 ∨ u.pc = 3) := by
  intro t evs u rest hv
  induction hv with
  | @here t evs _ =>
    intro hpc
    exact hpc
  | @silent t t' u ins evs rest dm w hown hinstr hsilent hdom _ ih =>
    intro hpc
    obtain (hpc0 | hpc2 | hpc3) := hpc
    · rw [hpc0] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr
      · subst hins
        cases hsilent with
        | jump k => exact ih (Or.inr (Or.inl (by simp only [])))
      · omega
      · omega
      · omega
    · rw [hpc2] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr
      · omega
      · subst hins
        cases hsilent
      · subst hins
        cases hsilent
      · omega
    · rw [hpc3] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr
      · omega
      · subst hins
        cases hsilent
      · subst hins
        cases hsilent
      · subst hins
        cases hsilent with
        | jump k => exact ih (Or.inr (Or.inl (by simp only [])))
  | @emit t t' u ins i e evs rest dm w hown hinstr hemits hdom _ ih =>
    intro hpc
    obtain (hpc0 | hpc2 | hpc3) := hpc
    · rw [hpc0] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr
      · subst hins
        cases hemits
      · omega
      · omega
      · omega
    · rw [hpc2] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr
      · omega
      · subst hins
        cases hemits with
        | send _ _ _ _ _ _ => exact ih (Or.inr (Or.inr (by
            simp only [TCtl.next, hpc2])))
      · subst hins
        cases hemits with
        | send _ _ _ _ _ _ => exact ih (Or.inr (Or.inr (by
            simp only [TCtl.next, hpc2])))
      · omega
    · rw [hpc3] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr
      · subst hins
        cases hemits
      · omega
      · omega
      · subst hins
        cases hemits
  | @tick t u p i evs rest hown htk hu _ ih =>
    intro hpc
    exact ih hpc
  | @touch t u p i evs rest hown htk _ ih =>
    intro hpc
    exact ih hpc
  | @spec t u i pc n w ds sc evs rest dm hown hdom hpcEq hn htr _ ih =>
    intro hpc
    exact ih hpc
  | @answer t u i m evs rest _ ih =>
    intro hpc
    exact ih hpc
  | @crash t u i evs rest _ ih =>
    intro _hpc
    exact ih (Or.inl (by simp only [TCtl.init, r327_entry_all hE c]))
  | @glitch t u i r v hh evs rest hg hown _ ih =>
    intro hpc
    exact ih hpc
  | @stopCrash t u i k evs rest rest' dm hown hinstr hdom htail _ ih =>
    intro hpc
    obtain (hpc0 | hpc2 | hpc3) := hpc
    · rw [hpc0] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr <;> cases hins
    · rw [hpc2] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr <;> cases hins
    · rw [hpc3] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr <;> cases hins

/-- NV:327: a refused well-formed text whose skipped send site is reached by no run. -/
theorem k3m1_nv327 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hSi : M.siteOf = siteOfAddr) (hacc : M.accepts r327 = false) :
    ∃ p s, ¬ M.accepts p ∧ WellFormedText p ∧ s < (sitesOf p).length ∧
      (∃ h, M.rowsHold p h) ∧ ∀ h, M.rowsHold p h →
      ¬ SiteReached (M.step p h) (M.init p) (M.siteOf p) (deviceCtx p) s ∧
      ¬ SiteReachedB (M.execsB p h) (M.code p) h (M.decl p).outside (M.siteOf p)
        (deviceCtx p) s := by
  refine ⟨r327, 0, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r327_wellFormed, ?_, r327_rowsHold hE, ?_⟩
  · rw [r327_sitesOf]
    simp only [List.length_cons, List.length_nil]
    omega
  · intro h _
    constructor
    · intro hSR
      obtain ⟨tr, k, c, -, -, -, -, -, -, htr, -, -, hsite⟩ := hSR
      have hpc1 : ((preState (M.init r327) tr k).ctl c).pc = 1 := by
        apply r327_siteOfAddr
        rw [← hSi]
        exact hsite
      have hinv := inv327_preState hE (inv327_init hE) htr k c
      omega
    · intro hSR
      obtain ⟨x, c, evsB, u, iB, eB, restB, -, -, -, -, -, -, -, -, hvisits, hsiteB, -, -, -⟩ := hSR
      have hpc1 : u.pc = 1 := by
        apply r327_siteOfAddr
        rw [← hSi]
        exact hsiteB
      have hinit : (TCtl.init (M.code r327) c).pc = 0 := by
        simp only [TCtl.init, r327_entry_all hE c]
      have hpcases := visits327_pc hE hvisits (Or.inl hinit)
      omega

end Gabbro.Core.Goal.M1.RefNamed
