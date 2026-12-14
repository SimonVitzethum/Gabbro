module

public import Core.Trusted.Goal.Legs2
public import Core.Trusted.Proofs.K3.M1.ProgramsB
public import Core.Trusted.Proofs.K3.M1.DeclOf
public import Core.Trusted.Proofs.K3.M1.Spawn.Decl

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Elaborated instructions, entries and selected rows of `p_spawnjoin` and `p_preempt`
  (assignment K3-W6). All statements are over the trusted elaboration; the model-parametric
  forms take `M.elaborate = elaborateText` as their only assumption.
-/

/-- The elaborated instructions of `p_spawnjoin` at its body addresses: the header address `0`
    and every address from `11` on hold nothing. -/
theorem pSpawnJoin_instr : ∀ pc, (elaborateText p_spawnjoin).instr pc =
    if pc = 1 then some (.const 0 1)
    else if pc = 2 then some (.send 0 0 0 0 false none)
    else if pc = 3 then some (.spawn 0 0)
    else if pc = 4 then some (.send 0 0 0 0 false none)
    else if pc = 5 then some (.join 0)
    else if pc = 6 then some (.send 0 0 0 0 false none)
    else if pc = 7 then some (.jump 9)
    else if pc = 8 then some .stop
    else if pc = 9 then some (.send 0 0 0 0 false none)
    else if pc = 10 then some (.jump 9) else none := by
  intro pc
  have hbody : ∀ i s, pSpawnJoinS[i]? = some s →
      (elaborateText p_spawnjoin).instr (pSpawnJoinD.length + i) =
        some (elaborateStmt (namedRegs p_spawnjoin) s) :=
    fun i s hs => elaborateText_printTextOf_instr pSpawnJoin_textOk pSpawnJoin_ne hs
  by_cases h11 : 11 ≤ pc
  · have hnone : (elaborateText p_spawnjoin).instr pc = none := by
      have hlen : (placed p_spawnjoin).length ≤ pc := by
        simp only [p_spawnjoin, placed_printTextOf pSpawnJoin_textOk pSpawnJoin_ne,
          List.length_map, List.length_range]
        simp only [pSpawnJoinD, pSpawnJoinS, List.length_cons, List.length_nil]
        omega
      simp only [elaborateText]
      rw [List.getElem?_eq_none_iff.mpr hlen]
      rfl
    rw [hnone]
    simp only [show pc ≠ 1 by omega, show pc ≠ 2 by omega, show pc ≠ 3 by omega,
      show pc ≠ 4 by omega, show pc ≠ 5 by omega, show pc ≠ 6 by omega, show pc ≠ 7 by omega,
      show pc ≠ 8 by omega, show pc ≠ 9 by omega, show pc ≠ 10 by omega, ↓reduceIte]
  · by_cases h1 : pc = 1
    · subst h1
      have h := hbody 0 (.const (.num 0) 1) (by rfl)
      simp only [pSpawnJoinD, List.length_cons, List.length_nil] at h
      rw [h]
      simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte]
    · by_cases h2 : pc = 2
      · subst h2
        have h := hbody 1 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
        simp only [pSpawnJoinD, List.length_cons, List.length_nil] at h
        rw [h]
        simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte, show ¬((2 : Nat) = 1) by omega]
      · by_cases h3 : pc = 3
        · subst h3
          have h := hbody 2 (.spawn (.num 0) 0) (by rfl)
          simp only [pSpawnJoinD, List.length_cons, List.length_nil] at h
          rw [h]
          simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte, show ¬((3 : Nat) = 1) by omega,
            show ¬((3 : Nat) = 2) by omega]
        · by_cases h4 : pc = 4
          · subst h4
            have h := hbody 3 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
            simp only [pSpawnJoinD, List.length_cons, List.length_nil] at h
            rw [h]
            simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte, show ¬((4 : Nat) = 1) by omega,
              show ¬((4 : Nat) = 2) by omega, show ¬((4 : Nat) = 3) by omega]
          · by_cases h5 : pc = 5
            · subst h5
              have h := hbody 4 (.join (.num 0)) (by rfl)
              simp only [pSpawnJoinD, List.length_cons, List.length_nil] at h
              rw [h]
              simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte,
                show ¬((5 : Nat) = 1) by omega, show ¬((5 : Nat) = 2) by omega,
                show ¬((5 : Nat) = 3) by omega, show ¬((5 : Nat) = 4) by omega]
            · by_cases h6 : pc = 6
              · subst h6
                have h := hbody 5 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
                simp only [pSpawnJoinD, List.length_cons, List.length_nil] at h
                rw [h]
                simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte,
                  show ¬((6 : Nat) = 1) by omega, show ¬((6 : Nat) = 2) by omega,
                  show ¬((6 : Nat) = 3) by omega, show ¬((6 : Nat) = 4) by omega,
                  show ¬((6 : Nat) = 5) by omega]
              · by_cases h7 : pc = 7
                · subst h7
                  have h := hbody 6 (.jump 9) (by rfl)
                  simp only [pSpawnJoinD, List.length_cons, List.length_nil] at h
                  rw [h]
                  simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte,
                    show ¬((7 : Nat) = 1) by omega, show ¬((7 : Nat) = 2) by omega,
                    show ¬((7 : Nat) = 3) by omega, show ¬((7 : Nat) = 4) by omega,
                    show ¬((7 : Nat) = 5) by omega, show ¬((7 : Nat) = 6) by omega]
                · by_cases h8 : pc = 8
                  · subst h8
                    have h := hbody 7 .stop (by rfl)
                    simp only [pSpawnJoinD, List.length_cons, List.length_nil] at h
                    rw [h]
                    simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte,
                      show ¬((8 : Nat) = 1) by omega, show ¬((8 : Nat) = 2) by omega,
                      show ¬((8 : Nat) = 3) by omega, show ¬((8 : Nat) = 4) by omega,
                      show ¬((8 : Nat) = 5) by omega, show ¬((8 : Nat) = 6) by omega,
                      show ¬((8 : Nat) = 7) by omega]
                  · by_cases h9 : pc = 9
                    · subst h9
                      have h := hbody 8 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
                      simp only [pSpawnJoinD, List.length_cons, List.length_nil] at h
                      rw [h]
                      simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte,
                        show ¬((9 : Nat) = 1) by omega, show ¬((9 : Nat) = 2) by omega,
                        show ¬((9 : Nat) = 3) by omega, show ¬((9 : Nat) = 4) by omega,
                        show ¬((9 : Nat) = 5) by omega, show ¬((9 : Nat) = 6) by omega,
                        show ¬((9 : Nat) = 7) by omega, show ¬((9 : Nat) = 8) by omega]
                    · by_cases h10 : pc = 10
                      · subst h10
                        have h := hbody 9 (.jump 9) (by rfl)
                        simp only [pSpawnJoinD, List.length_cons, List.length_nil] at h
                        rw [h]
                        simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte,
                          show ¬((10 : Nat) = 1) by omega, show ¬((10 : Nat) = 2) by omega,
                          show ¬((10 : Nat) = 3) by omega, show ¬((10 : Nat) = 4) by omega,
                          show ¬((10 : Nat) = 5) by omega, show ¬((10 : Nat) = 6) by omega,
                          show ¬((10 : Nat) = 7) by omega, show ¬((10 : Nat) = 8) by omega,
                          show ¬((10 : Nat) = 9) by omega]
                      · have h0 : pc = 0 := by omega
                        subst h0
                        have hhdr := elaborateText_printTextOf_instr_header pSpawnJoin_textOk
                          pSpawnJoin_ne (j := 0) (by simp only [pSpawnJoinD,
                            List.length_cons, List.length_nil]; omega)
                        rw [show (elaborateText p_spawnjoin).instr 0 = none from hhdr]
                        simp only [show ¬((0 : Nat) = 1) by omega, show ¬((0 : Nat) = 2) by omega,
                          show ¬((0 : Nat) = 3) by omega, show ¬((0 : Nat) = 4) by omega,
                          show ¬((0 : Nat) = 5) by omega, show ¬((0 : Nat) = 6) by omega,
                          show ¬((0 : Nat) = 7) by omega, show ¬((0 : Nat) = 8) by omega,
                          show ¬((0 : Nat) = 9) by omega, show ¬((0 : Nat) = 10) by omega,
                          ↓reduceIte]

/-- The elaborated instructions of `p_preempt` at its body addresses: the header address `0`
    and every address from `10` on hold nothing. -/
theorem pPreempt_instr : ∀ pc, (elaborateText p_preempt).instr pc =
    if pc = 1 then some (.const 0 2)
    else if pc = 2 then some (.send 0 0 0 0 false none)
    else if pc = 3 then some (.spawn 0 0)
    else if pc = 4 then some (.preempt 0)
    else if pc = 5 then some (.const 0 0)
    else if pc = 6 then some (.send 0 0 0 0 false none)
    else if pc = 7 then some .stop
    else if pc = 8 then some (.send 0 0 0 0 false none)
    else if pc = 9 then some (.jump 8) else none := by
  intro pc
  have hbody : ∀ i s, pPreemptS[i]? = some s →
      (elaborateText p_preempt).instr (pPreemptD.length + i) =
        some (elaborateStmt (namedRegs p_preempt) s) :=
    fun i s hs => elaborateText_printTextOf_instr pPreempt_textOk pPreempt_ne hs
  by_cases h10 : 10 ≤ pc
  · have hnone : (elaborateText p_preempt).instr pc = none := by
      have hlen : (placed p_preempt).length ≤ pc := by
        simp only [p_preempt, placed_printTextOf pPreempt_textOk pPreempt_ne,
          List.length_map, List.length_range]
        simp only [pPreemptD, pPreemptS, List.length_cons, List.length_nil]
        omega
      simp only [elaborateText]
      rw [List.getElem?_eq_none_iff.mpr hlen]
      rfl
    rw [hnone]
    simp only [show pc ≠ 1 by omega, show pc ≠ 2 by omega, show pc ≠ 3 by omega,
      show pc ≠ 4 by omega, show pc ≠ 5 by omega, show pc ≠ 6 by omega, show pc ≠ 7 by omega,
      show pc ≠ 8 by omega, show pc ≠ 9 by omega, ↓reduceIte]
  · by_cases h1 : pc = 1
    · subst h1
      have h := hbody 0 (.const (.num 0) 2) (by rfl)
      simp only [pPreemptD, List.length_cons, List.length_nil] at h
      rw [h]
      simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte]
    · by_cases h2 : pc = 2
      · subst h2
        have h := hbody 1 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
        simp only [pPreemptD, List.length_cons, List.length_nil] at h
        rw [h]
        simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte, show ¬((2 : Nat) = 1) by omega]
      · by_cases h3 : pc = 3
        · subst h3
          have h := hbody 2 (.spawn (.num 0) 0) (by rfl)
          simp only [pPreemptD, List.length_cons, List.length_nil] at h
          rw [h]
          simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte,
            show ¬((3 : Nat) = 1) by omega,
            show ¬((3 : Nat) = 2) by omega]
        · by_cases h4 : pc = 4
          · subst h4
            have h := hbody 3 (.preempt (.num 0)) (by rfl)
            simp only [pPreemptD, List.length_cons, List.length_nil] at h
            rw [h]
            simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte,
              show ¬((4 : Nat) = 1) by omega,
              show ¬((4 : Nat) = 2) by omega,
              show ¬((4 : Nat) = 3) by omega]
          · by_cases h5 : pc = 5
            · subst h5
              have h := hbody 4 (.const (.num 0) 0) (by rfl)
              simp only [pPreemptD, List.length_cons, List.length_nil] at h
              rw [h]
              simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte,
                show ¬((5 : Nat) = 1) by omega,
                show ¬((5 : Nat) = 2) by omega,
                show ¬((5 : Nat) = 3) by omega,
                show ¬((5 : Nat) = 4) by omega]
            · by_cases h6 : pc = 6
              · subst h6
                have h := hbody 5 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
                simp only [pPreemptD, List.length_cons, List.length_nil] at h
                rw [h]
                simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte,
                  show ¬((6 : Nat) = 1) by omega,
                  show ¬((6 : Nat) = 2) by omega,
                  show ¬((6 : Nat) = 3) by omega,
                  show ¬((6 : Nat) = 4) by omega,
                  show ¬((6 : Nat) = 5) by omega]
              · by_cases h7 : pc = 7
                · subst h7
                  have h := hbody 6 (.stop) (by rfl)
                  simp only [pPreemptD, List.length_cons, List.length_nil] at h
                  rw [h]
                  simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte,
                    show ¬((7 : Nat) = 1) by omega,
                    show ¬((7 : Nat) = 2) by omega,
                    show ¬((7 : Nat) = 3) by omega,
                    show ¬((7 : Nat) = 4) by omega,
                    show ¬((7 : Nat) = 5) by omega,
                    show ¬((7 : Nat) = 6) by omega]
                · by_cases h8 : pc = 8
                  · subst h8
                    have h := hbody 7 (.send (.num 0) (.num 0) 0 0 false none) (by rfl)
                    simp only [pPreemptD, List.length_cons, List.length_nil] at h
                    rw [h]
                    simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte,
                      show ¬((8 : Nat) = 1) by omega,
                      show ¬((8 : Nat) = 2) by omega,
                      show ¬((8 : Nat) = 3) by omega,
                      show ¬((8 : Nat) = 4) by omega,
                      show ¬((8 : Nat) = 5) by omega,
                      show ¬((8 : Nat) = 6) by omega,
                      show ¬((8 : Nat) = 7) by omega]
                  · by_cases h9 : pc = 9
                    · subst h9
                      have h := hbody 8 (.jump 8) (by rfl)
                      simp only [pPreemptD, List.length_cons, List.length_nil] at h
                      rw [h]
                      simp only [elaborateStmt, elaborateOperand, Option.map_none, ↓reduceIte,
                        show ¬((9 : Nat) = 1) by omega,
                        show ¬((9 : Nat) = 2) by omega,
                        show ¬((9 : Nat) = 3) by omega,
                        show ¬((9 : Nat) = 4) by omega,
                        show ¬((9 : Nat) = 5) by omega,
                        show ¬((9 : Nat) = 6) by omega,
                        show ¬((9 : Nat) = 7) by omega,
                        show ¬((9 : Nat) = 8) by omega]
                    · have h0 : pc = 0 := by omega
                      subst h0
                      have hhdr := elaborateText_printTextOf_instr_header pPreempt_textOk
                        pPreempt_ne (j := 0) (by simp only [pPreemptD, List.length_cons, List.length_nil]; omega)
                      rw [show (elaborateText p_preempt).instr 0 = none from hhdr]
                      simp only [show ¬((0 : Nat) = 1) by omega,
                        show ¬((0 : Nat) = 2) by omega,
                        show ¬((0 : Nat) = 3) by omega,
                        show ¬((0 : Nat) = 4) by omega,
                        show ¬((0 : Nat) = 5) by omega,
                        show ¬((0 : Nat) = 6) by omega,
                        show ¬((0 : Nat) = 7) by omega,
                        show ¬((0 : Nat) = 8) by omega,
                        show ¬((0 : Nat) = 9) by omega, ↓reduceIte]

/-- Every instruction of `p_spawnjoin` is one of its ten body forms. -/
theorem pSpawnJoin_instr_cases : ∀ pc i, (elaborateText p_spawnjoin).instr pc = some i →
    (pc = 1 ∧ i = .const 0 1) ∨ (pc = 2 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 3 ∧ i = .spawn 0 0) ∨ (pc = 4 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 5 ∧ i = .join 0) ∨ (pc = 6 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 7 ∧ i = .jump 9) ∨ (pc = 8 ∧ i = .stop) ∨
    (pc = 9 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 10 ∧ i = .jump 9) := by
  intro pc i hi
  rw [pSpawnJoin_instr] at hi
  by_cases h1 : pc = 1
  · subst h1
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h2 : pc = 2
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr (Or.inl ⟨rfl, hi.symm⟩)
    · by_cases h3 : pc = 3
      · subst h3
        simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hi
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))
      · by_cases h4 : pc = 4
        · subst h4
          simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at hi
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))
        · by_cases h5 : pc = 5
          · subst h5
            simp only [h1, h2, h3, h4, ↓reduceIte, Option.some.injEq] at hi
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))
          · by_cases h6 : pc = 6
            · subst h6
              simp only [h1, h2, h3, h4, h5, ↓reduceIte, Option.some.injEq] at hi
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))
            · by_cases h7 : pc = 7
              · subst h7
                simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, Option.some.injEq] at hi
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))))
              · by_cases h8 : pc = 8
                · subst h8
                  simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Option.some.injEq] at hi
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))))
                · by_cases h9 : pc = 9
                  · subst h9
                    simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, Option.some.injEq] at hi
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))))))
                  · by_cases h10 : pc = 10
                    · subst h10
                      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte,
                        Option.some.injEq] at hi
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr ⟨rfl, hi.symm⟩))))))))
                    · simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ↓reduceIte] at hi
                      cases hi

/-- Every instruction of `p_preempt` is one of its nine body forms. -/
theorem pPreempt_instr_cases : ∀ pc i, (elaborateText p_preempt).instr pc = some i →
    (pc = 1 ∧ i = .const 0 2) ∨ (pc = 2 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 3 ∧ i = .spawn 0 0) ∨ (pc = 4 ∧ i = .preempt 0) ∨
    (pc = 5 ∧ i = .const 0 0) ∨ (pc = 6 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 7 ∧ i = .stop) ∨ (pc = 8 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 9 ∧ i = .jump 8) := by
  intro pc i hi
  rw [pPreempt_instr] at hi
  by_cases h1 : pc = 1
  · subst h1
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h2 : pc = 2
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr (Or.inl ⟨rfl, hi.symm⟩)
    · by_cases h3 : pc = 3
      · subst h3
        simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hi
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))
      · by_cases h4 : pc = 4
        · subst h4
          simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at hi
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))
        · by_cases h5 : pc = 5
          · subst h5
            simp only [h1, h2, h3, h4, ↓reduceIte, Option.some.injEq] at hi
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))
          · by_cases h6 : pc = 6
            · subst h6
              simp only [h1, h2, h3, h4, h5, ↓reduceIte, Option.some.injEq] at hi
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))))
            · by_cases h7 : pc = 7
              · subst h7
                simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, Option.some.injEq] at hi
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))))
              · by_cases h8 : pc = 8
                · subst h8
                  simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Option.some.injEq] at hi
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))))
                · by_cases h9 : pc = 9
                  · subst h9
                    simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte,
                      Option.some.injEq] at hi
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      ⟨rfl, hi.symm⟩))))))))
                  · simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte] at hi
                    cases hi

/-- The entries of the elaborated `p_spawnjoin`: context `1` at `8`, every other context at the
    first body address `1`. -/
theorem pSpawnJoin_entry_all : ∀ c, (elaborateText p_spawnjoin).entry c =
    if c = 1 then 8 else 1 := by
  intro c
  by_cases hc : c = 1
  · subst hc
    simp only [↓reduceIte]
    exact pSpawnJoin_entry
  · have h := entry_printTextOf_default pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne c (by
        show List.find? (fun e : Ctx × Nat => e.1 == c) [(1, 8)] = none
        have hbeq : ¬ ((1 : Ctx) == c) = true := by
          simp only [beq_iff_eq]
          exact fun h => hc h.symm
        simp only [List.find?_cons, hbeq, ↓reduceIte, List.find?_nil])
    simp only [hc, ↓reduceIte]
    show (elaborateText (printTextOf pSpawnJoinD pSpawnJoinS)).entry c = 1
    exact h

/-- The entries of the elaborated `p_preempt`: context `2` at `8`, every other context at the
    first body address `1`. -/
theorem pPreempt_entry_all : ∀ c, (elaborateText p_preempt).entry c =
    if c = 2 then 8 else 1 := by
  intro c
  by_cases hc : c = 2
  · subst hc
    simp only [↓reduceIte]
    exact pPreempt_entry
  · have h := entry_printTextOf_default pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne c (by
        show List.find? (fun e : Ctx × Nat => e.1 == c) [(2, 8)] = none
        have hbeq : ¬ ((2 : Ctx) == c) = true := by
          simp only [beq_iff_eq]
          exact fun h => hc h.symm
        simp only [List.find?_cons, hbeq, ↓reduceIte, List.find?_nil])
    simp only [hc, ↓reduceIte]
    show (elaborateText (printTextOf pPreemptD pPreemptS)).entry c = 1
    exact h

/-- Under an elaboration pinning, the code of `p_spawnjoin` is its elaboration (no devices). -/
theorem pSpawnJoin_code_of {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_spawnjoin = elaborateText p_spawnjoin := by
  simp only [CodeModel.code, hE, pSpawnJoin_devices, Gabbro.Core.LibAB.withDevices]

/-- Under an elaboration pinning, the code of `p_preempt` is its elaboration (no devices). -/
theorem pPreempt_code_of {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_preempt = elaborateText p_preempt := by
  simp only [CodeModel.code, hE, pPreempt_devices, Gabbro.Core.LibAB.withDevices]

/-- The rows `p_spawnjoin` selects under an elaboration pinning: the forced rows `7` and `3`. -/
theorem pSpawnJoin_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_spawnjoin = [7, 3] := by
  have hcode : M.code p_spawnjoin = elaborateText p_spawnjoin := pSpawnJoin_code_of hE
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_spawnjoin).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_spawnjoin).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_spawnjoin).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_spawnjoin).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_spawnjoin).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      rw [hcode] at hpc <;>
      (obtain (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
        ⟨-, h⟩) := pSpawnJoin_instr_cases pc _ hpc <;> cases h)
  have hct : ¬ ∃ pc r a b, (M.code p_spawnjoin).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    rw [hcode] at hpc
    obtain (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
      ⟨-, h⟩) := pSpawnJoin_instr_cases pc _ hpc <;> cases h
  have hblind : ¬ ((S.osCatalogue (osOfText p_spawnjoin)).map fun c => c.io.blind).getD false =
      true := by
    rw [pSpawnJoin_text.2.2.1]
    simp only [S.osCatalogue, S.genericContract]
    exact Bool.false_ne_true
  have hf : (M.decl p_spawnjoin).faults = none := pSpawnJoin_declAt.2.2.2.2.2.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pSpawnJoin_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf, List.append_nil, List.cons_append, List.nil_append]

/-- The rows `p_preempt` selects under an elaboration pinning: the forced rows `7` and `3`. -/
theorem pPreempt_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_preempt = [7, 3] := by
  have hcode : M.code p_preempt = elaborateText p_preempt := pPreempt_code_of hE
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_preempt).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_preempt).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_preempt).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_preempt).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_preempt).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      rw [hcode] at hpc <;>
      (obtain (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
        ⟨-, h⟩) := pPreempt_instr_cases pc _ hpc <;> cases h)
  have hct : ¬ ∃ pc r a b, (M.code p_preempt).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    rw [hcode] at hpc
    obtain (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
      ⟨-, h⟩) := pPreempt_instr_cases pc _ hpc <;> cases h
  have hblind : ¬ ((S.osCatalogue (osOfText p_preempt)).map fun c => c.io.blind).getD false =
      true := by
    rw [pPreempt_text.2.2.1]
    simp only [S.osCatalogue, S.genericContract]
    exact Bool.false_ne_true
  have hf : (M.decl p_preempt).faults = none := pPreempt_declAt.2.2.2.2.2.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pPreempt_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf, List.append_nil, List.cons_append, List.nil_append]

/-- Row `7` and row `3` holding of hardware for `p_spawnjoin` makes it fault-free. -/
theorem pSpawnJoin_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_spawnjoin h) : h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (catalogue 7).holds h :=
    hr.1 7 (by rw [pSpawnJoin_rowsOf hE]; exact List.mem_cons_self)
  have h3 : (catalogue 3).holds h :=
    hr.1 3 (by rw [pSpawnJoin_rowsOf hE]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨h3, h7⟩

/-- Row `7` and row `3` holding of hardware for `p_preempt` makes it fault-free. -/
theorem pPreempt_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_preempt h) : h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (catalogue 7).holds h :=
    hr.1 7 (by rw [pPreempt_rowsOf hE]; exact List.mem_cons_self)
  have h3 : (catalogue 3).holds h :=
    hr.1 3 (by rw [pPreempt_rowsOf hE]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨h3, h7⟩

end Gabbro.Core.Goal.M1
