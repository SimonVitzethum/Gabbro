module

public import Core.Trusted.Goal.Legs2
public import Core.Trusted.Proofs.K3.M1.ProgramsB
public import Core.Trusted.Proofs.K3.M1.DeclOf
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Decl

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Elaborated instructions, entries and selected rows of `p_spawnjoin` and `p_preempt`
  (assignment K3-W6). All statements are over the trusted elaboration; the model-parametric
  forms take `M.elaborate = elaborateText` as their only assumption. Addresses are relative
  to the header length, so the statements survive a change of the selected rows.
-/

/-- The elaborated instructions of `p_spawnjoin` at its body addresses: every header address
    and every address from the end of the body on hold nothing. -/
theorem pSpawnJoin_instr : ∀ pc, (elaborateText p_spawnjoin).instr pc =
    if pc = pSpawnJoinD.length then some (.const 0 1)
    else if pc = pSpawnJoinD.length + 1 then some (.send 0 0 0 0 false none)
    else if pc = pSpawnJoinD.length + 2 then some (.spawn 0 0)
    else if pc = pSpawnJoinD.length + 3 then some (.send 0 0 0 0 false none)
    else if pc = pSpawnJoinD.length + 4 then some (.join 0)
    else if pc = pSpawnJoinD.length + 5 then some (.send 0 0 0 0 false none)
    else if pc = pSpawnJoinD.length + 6 then some (.jump (pSpawnJoinD.length + 8))
    else if pc = pSpawnJoinD.length + 7 then some .stop
    else if pc = pSpawnJoinD.length + 8 then some (.send 0 0 0 0 false none)
    else if pc = pSpawnJoinD.length + 9 then some (.jump (pSpawnJoinD.length + 8))
    else none := by
  intro pc
  have hbody : ∀ i s, pSpawnJoinS[i]? = some s →
      (elaborateText p_spawnjoin).instr (pSpawnJoinD.length + i) =
        some (elaborateStmt (namedRegs p_spawnjoin) s) :=
    fun i s hs => elaborateText_printTextOf_instr pSpawnJoin_textOk pSpawnJoin_ne hs
  by_cases hlt : pc < pSpawnJoinD.length
  · simp only [show pc ≠ pSpawnJoinD.length by omega,
      show pc ≠ pSpawnJoinD.length + 1 by omega, show pc ≠ pSpawnJoinD.length + 2 by omega,
      show pc ≠ pSpawnJoinD.length + 3 by omega, show pc ≠ pSpawnJoinD.length + 4 by omega,
      show pc ≠ pSpawnJoinD.length + 5 by omega, show pc ≠ pSpawnJoinD.length + 6 by omega,
      show pc ≠ pSpawnJoinD.length + 7 by omega, show pc ≠ pSpawnJoinD.length + 8 by omega,
      show pc ≠ pSpawnJoinD.length + 9 by omega, ↓reduceIte]
    exact elaborateText_printTextOf_instr_header pSpawnJoin_textOk pSpawnJoin_ne hlt
  by_cases h0 : pc = pSpawnJoinD.length
  · subst h0
    simp only [↓reduceIte]
    have h := hbody 0 (.const (.num 0) 1) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h1 : pc = pSpawnJoinD.length + 1
  · subst h1
    simp only [h0, ↓reduceIte]
    have h := hbody 1 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h2 : pc = pSpawnJoinD.length + 2
  · subst h2
    simp only [h0, h1, ↓reduceIte]
    have h := hbody 2 (.spawn (.num 0) 0) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h3 : pc = pSpawnJoinD.length + 3
  · subst h3
    simp only [h0, h1, h2, ↓reduceIte]
    have h := hbody 3 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h4 : pc = pSpawnJoinD.length + 4
  · subst h4
    simp only [h0, h1, h2, h3, ↓reduceIte]
    have h := hbody 4 (.join (.num 0)) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h5 : pc = pSpawnJoinD.length + 5
  · subst h5
    simp only [h0, h1, h2, h3, h4, ↓reduceIte]
    have h := hbody 5 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h6 : pc = pSpawnJoinD.length + 6
  · subst h6
    simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
    have h := hbody 6 (.jump (pSpawnJoinD.length + 8)) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h7 : pc = pSpawnJoinD.length + 7
  · subst h7
    simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
    have h := hbody 7 .stop (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h8 : pc = pSpawnJoinD.length + 8
  · subst h8
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
    have h := hbody 8 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h9 : pc = pSpawnJoinD.length + 9
  · subst h9
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
    have h := hbody 9 (.jump (pSpawnJoinD.length + 8)) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  · have hlen : (placed p_spawnjoin).length ≤ pc := by
      have hlen9 : pSpawnJoinD.length = 9 := rfl
      have hge : pSpawnJoinD.length + 10 ≤ pc := by omega
      simp only [p_spawnjoin, placed_printTextOf pSpawnJoin_textOk pSpawnJoin_ne,
        List.length_map, List.length_range]
      simp only [pSpawnJoinD, pSpawnJoinS, m1RowDecls_eq, List.length_cons, List.length_nil,
        List.length_append]
      omega
    have hnone : (elaborateText p_spawnjoin).instr pc = none := by
      simp only [elaborateText]
      rw [List.getElem?_eq_none_iff.mpr hlen]
      rfl
    rw [hnone]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]

/-- The elaborated instructions of `p_preempt` at its body addresses. -/
theorem pPreempt_instr : ∀ pc, (elaborateText p_preempt).instr pc =
    if pc = pPreemptD.length then some (.const 0 2)
    else if pc = pPreemptD.length + 1 then some (.send 0 0 0 0 false none)
    else if pc = pPreemptD.length + 2 then some (.spawn 0 0)
    else if pc = pPreemptD.length + 3 then some (.preempt 0)
    else if pc = pPreemptD.length + 4 then some (.const 0 0)
    else if pc = pPreemptD.length + 5 then some (.send 0 0 0 0 false none)
    else if pc = pPreemptD.length + 6 then some .stop
    else if pc = pPreemptD.length + 7 then some (.send 0 0 0 0 false none)
    else if pc = pPreemptD.length + 8 then some (.jump (pPreemptD.length + 7))
    else none := by
  intro pc
  have hbody : ∀ i s, pPreemptS[i]? = some s →
      (elaborateText p_preempt).instr (pPreemptD.length + i) =
        some (elaborateStmt (namedRegs p_preempt) s) :=
    fun i s hs => elaborateText_printTextOf_instr pPreempt_textOk pPreempt_ne hs
  by_cases hlt : pc < pPreemptD.length
  · simp only [show pc ≠ pPreemptD.length by omega,
      show pc ≠ pPreemptD.length + 1 by omega, show pc ≠ pPreemptD.length + 2 by omega,
      show pc ≠ pPreemptD.length + 3 by omega, show pc ≠ pPreemptD.length + 4 by omega,
      show pc ≠ pPreemptD.length + 5 by omega, show pc ≠ pPreemptD.length + 6 by omega,
      show pc ≠ pPreemptD.length + 7 by omega, show pc ≠ pPreemptD.length + 8 by omega,
      ↓reduceIte]
    exact elaborateText_printTextOf_instr_header pPreempt_textOk pPreempt_ne hlt
  by_cases h0 : pc = pPreemptD.length
  · subst h0
    simp only [↓reduceIte]
    have h := hbody 0 (.const (.num 0) 2) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h1 : pc = pPreemptD.length + 1
  · subst h1
    simp only [h0, ↓reduceIte]
    have h := hbody 1 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h2 : pc = pPreemptD.length + 2
  · subst h2
    simp only [h0, h1, ↓reduceIte]
    have h := hbody 2 (.spawn (.num 0) 0) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h3 : pc = pPreemptD.length + 3
  · subst h3
    simp only [h0, h1, h2, ↓reduceIte]
    have h := hbody 3 (.preempt (.num 0)) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h4 : pc = pPreemptD.length + 4
  · subst h4
    simp only [h0, h1, h2, h3, ↓reduceIte]
    have h := hbody 4 (.const (.num 0) 0) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h5 : pc = pPreemptD.length + 5
  · subst h5
    simp only [h0, h1, h2, h3, h4, ↓reduceIte]
    have h := hbody 5 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h6 : pc = pPreemptD.length + 6
  · subst h6
    simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
    have h := hbody 6 .stop (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h7 : pc = pPreemptD.length + 7
  · subst h7
    simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
    have h := hbody 7 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  by_cases h8 : pc = pPreemptD.length + 8
  · subst h8
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
    have h := hbody 8 (.jump (pPreemptD.length + 7)) (by rfl)
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand, Option.map_none] using h
  · have hlen : (placed p_preempt).length ≤ pc := by
      have hlen9 : pPreemptD.length = 9 := rfl
      have hge : pPreemptD.length + 9 ≤ pc := by omega
      simp only [p_preempt, placed_printTextOf pPreempt_textOk pPreempt_ne,
        List.length_map, List.length_range]
      simp only [pPreemptD, pPreemptS, m1RowDecls_eq, List.length_cons, List.length_nil,
        List.length_append]
      omega
    have hnone : (elaborateText p_preempt).instr pc = none := by
      simp only [elaborateText]
      rw [List.getElem?_eq_none_iff.mpr hlen]
      rfl
    rw [hnone]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]

/-- Every instruction of `p_spawnjoin` is one of its ten body forms. -/
theorem pSpawnJoin_instr_cases : ∀ pc i, (elaborateText p_spawnjoin).instr pc = some i →
    (pc = pSpawnJoinD.length ∧ i = .const 0 1) ∨
    (pc = pSpawnJoinD.length + 1 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = pSpawnJoinD.length + 2 ∧ i = .spawn 0 0) ∨
    (pc = pSpawnJoinD.length + 3 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = pSpawnJoinD.length + 4 ∧ i = .join 0) ∨
    (pc = pSpawnJoinD.length + 5 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = pSpawnJoinD.length + 6 ∧ i = .jump (pSpawnJoinD.length + 8)) ∨
    (pc = pSpawnJoinD.length + 7 ∧ i = .stop) ∨
    (pc = pSpawnJoinD.length + 8 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = pSpawnJoinD.length + 9 ∧ i = .jump (pSpawnJoinD.length + 8)) := by
  intro pc i hi
  rw [pSpawnJoin_instr] at hi
  by_cases h0 : pc = pSpawnJoinD.length
  · subst h0
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  by_cases h1 : pc = pSpawnJoinD.length + 1
  · subst h1
    simp only [h0, ↓reduceIte, Option.some.injEq] at hi
    exact Or.inr (Or.inl ⟨rfl, hi.symm⟩)
  by_cases h2 : pc = pSpawnJoinD.length + 2
  · subst h2
    simp only [h0, h1, ↓reduceIte, Option.some.injEq] at hi
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))
  by_cases h3 : pc = pSpawnJoinD.length + 3
  · subst h3
    simp only [h0, h1, h2, ↓reduceIte, Option.some.injEq] at hi
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))
  by_cases h4 : pc = pSpawnJoinD.length + 4
  · subst h4
    simp only [h0, h1, h2, h3, ↓reduceIte, Option.some.injEq] at hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))
  by_cases h5 : pc = pSpawnJoinD.length + 5
  · subst h5
    simp only [h0, h1, h2, h3, h4, ↓reduceIte, Option.some.injEq] at hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))
  by_cases h6 : pc = pSpawnJoinD.length + 6
  · subst h6
    simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, Option.some.injEq] at hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))))
  by_cases h7 : pc = pSpawnJoinD.length + 7
  · subst h7
    simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte, Option.some.injEq] at hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))))
  by_cases h8 : pc = pSpawnJoinD.length + 8
  · subst h8
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Option.some.injEq] at hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))))))
  by_cases h9 : pc = pSpawnJoinD.length + 9
  · subst h9
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, Option.some.injEq] at hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hi.symm⟩))))))))
  · simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte] at hi
    cases hi

/-- The entries of the elaborated `p_spawnjoin`: context `1` at its stop, every other context
    at the first body address. -/
theorem pSpawnJoin_entry_all : ∀ c, (elaborateText p_spawnjoin).entry c =
    if c = 1 then pSpawnJoinD.length + 7 else pSpawnJoinD.length := by
  intro c
  by_cases hc : c = 1
  · subst hc
    simp only [↓reduceIte]
    exact pSpawnJoin_entry
  · have h := entry_printTextOf_default pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne c (by
        show List.find? (fun e : Ctx × Nat => e.1 == c) [(1, pSpawnJoinD.length + 7)] = none
        have hbeq : ¬ ((1 : Ctx) == c) = true := by
          simp only [beq_iff_eq]
          exact fun h => hc h.symm
        simp only [List.find?_cons, hbeq, ↓reduceIte, List.find?_nil])
    simp only [hc, ↓reduceIte]
    show (elaborateText (printTextOf pSpawnJoinD pSpawnJoinS)).entry c = pSpawnJoinD.length
    exact h

/-- Under an elaboration pinning, the code of `p_spawnjoin` is its elaboration (no devices). -/
theorem pSpawnJoin_code_of {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_spawnjoin = elaborateText p_spawnjoin := by
  simp only [CodeModel.code, hE, pSpawnJoin_devices, Gabbro.Core.LibAB.withDevices]

/-- The rows `p_spawnjoin` selects under an elaboration pinning: the forced rows `7` and `3`. -/
theorem pSpawnJoin_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_spawnjoin = [7, 3, 18, 19, 24, 25, 26, 27] := by
  simp only [CodeModel.rowsOf, pSpawnJoin_text.2.1]

/-- Row `7` and row `3` holding of hardware for `p_spawnjoin` makes it fault-free. -/
theorem pSpawnJoin_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_spawnjoin h) : h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (catalogue 7).holds h :=
    hr.1 7 (by rw [pSpawnJoin_rowsOf hE]; exact List.mem_cons_self)
  have h3 : (catalogue 3).holds h :=
    hr.1 3 (by rw [pSpawnJoin_rowsOf hE]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨h3, h7⟩
