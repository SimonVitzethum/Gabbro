module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Guess.GuessInstr

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Declaration facts of `p_guess` and its reachable-state invariant:
  context `0` walks its eighteen addresses in order, registers `0` and
  `1` staying `0`, the dedicated question registers `7` and `8` holding
  `0` and `1` until they are cleared before the send, register `2`
  holding the payload of the first taken answer, register `3` that of
  the second, register `6` first their sum and then the `land` with
  register `8` (the parity), and from body index `5` on the frozen
  combination `GuessCombo` of the two answer payloads, which the
  clearing `const`s before the send do not disturb. The message
  register holds an answer that arrived (or none).
-/

/-- No context is outside in `p_guess`. -/
theorem guess_decl_outside : ∀ c, (Decl.ofText p_guess).outside c = false := by
  intro c
  simp only [p_guess, decl_outside_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
  simp only [pGuessD]
  rfl

/-- Every answer to `p_guess` carries label `0`. -/
theorem guess_decl_qlabel : ∀ q, (Decl.ofText p_guess).qlabel q = 0 := by
  intro q
  simp only [p_guess, decl_qlabel_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
  simp only [pGuessD]
  rfl

/-- The send payload combination of `p_guess` from the two answer
    payloads `a` (question `0`) and `b` (question `1`): the `land`
    with `1` of their sum, with the machine's `% 2 ^ 64` at each step. -/
def GuessCombo (a b : Nat) : Nat :=
  (Nat.land (((a % 2 ^ 64) + (b % 2 ^ 64)) % 2 ^ 64) 1) % 2 ^ 64

/-- Register `6` of `p_guess` holds the frozen combination of the two
    answer payloads. -/
def Reg6FrozenG (u : CSys) : Prop :=
  ∃ a b, (u.ctl 0).reg 6 = GuessCombo a b ∧ FrozenPayload 0 a u ∧
    FrozenPayload 1 b u

/-- The reachable-state invariant of `p_guess`. -/
def InvGuess (u : CSys) : Prop :=
  RefCore u.ref ∧ (∀ c, c ≠ 0 → u.ctl c = Ctl.init (elaborateText p_guess) c) ∧
  (∀ c, c ≠ 0 → u.ref.ended c = false) ∧ (u.ctl 0).reg 0 = 0 ∧ (u.ctl 0).reg 1 = 0 ∧
  (((u.ctl 0).pc = pGuessD.length ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 0 ∧ (u.ctl 0).msg 1 = none ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 1 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 0 ∧ (u.ctl 0).msg 1 = none ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 2 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧ (u.ctl 0).msg 1 = none ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 3 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧ (u.ctl 0).msg 1 = none ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 4 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧ MsgFrozenQ 0 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 5 ∧ (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      (u.ctl 0).reg 8 = 1 ∧ MsgFrozenQ 0 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 6 ∧ RegFrozenQ 0 2 u ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧ MsgFrozenQ 0 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 7 ∧ RegFrozenQ 0 2 u ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 8 ∧ RegFrozenQ 0 2 u ∧
      (u.ctl 0).reg 3 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 9 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 1 3 u ∧
      (u.ctl 0).reg 6 = ((u.ctl 0).reg 2 + (u.ctl 0).reg 3) % 2 ^ 64 ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 10 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 1 3 u ∧
      (u.ctl 0).reg 6 =
        (Nat.land (((u.ctl 0).reg 2 + (u.ctl 0).reg 3) % 2 ^ 64)
          ((u.ctl 0).reg 8)) % 2 ^ 64 ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 11 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 1 3 u ∧ Reg6FrozenG u ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 12 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 1 3 u ∧ Reg6FrozenG u ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 13 ∧ (u.ctl 0).reg 2 = 0 ∧ RegFrozenQ 1 3 u ∧ Reg6FrozenG u ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 14 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ Reg6FrozenG u ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 15 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ Reg6FrozenG u ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 16 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ Reg6FrozenG u ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 0 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 17 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ Reg6FrozenG u ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 0 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pGuessD.length + 17 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ Reg6FrozenG u ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 0 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = true ∧ True))

/-- The start state of `p_guess` keeps the invariant, at the first const. -/
theorem invGuess_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    InvGuess (M.init p_guess) := by
  have hinit : M.init p_guess =
      codeInit (elaborateText p_guess) (fun _ => 0) none := by
    simp only [CodeModel.init, CodeModel.initDom, guess_code_eq hE, pGuess_text.2.2.2.2]
    have hdom : domainsOfText p_guess = fun _ => 0 := by
      funext c
      simp only [p_guess, domainsOfText_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
      simp only [pGuessD]
      rfl
    rw [hdom]
  rw [hinit]
  refine ⟨refCore_init, fun c _ => rfl, fun c _ => rfl, rfl, rfl, Or.inl ⟨?_, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, True.intro⟩⟩
  show (Ctl.init (elaborateText p_guess) 0).pc = pGuessD.length
  simp only [Ctl.init, guess_entry_elab]

/-- The invariant is preserved by a successor with the same control and
    ended flags and at least the same received answers, over a core
    reference state. -/
theorem invGuess_of_ctl_received {u v : CSys} (hu : InvGuess u) (hctl : v.ctl = u.ctl)
    (hended : ∀ c, v.ref.ended c = u.ref.ended c)
    (hrcv : ∀ p, p ∈ u.ref.received → p ∈ v.ref.received) (hcore : RefCore v.ref) :
    InvGuess v := by
  have hmsgT : ∀ q, MsgFrozenQ q u → MsgFrozenQ q v := by
    intro q hq
    rcases hq with h1 | ⟨m, hm, hmem, hqid⟩
    · exact Or.inl (by rw [congrFun hctl 0]; exact h1)
    · exact Or.inr ⟨m, by rw [congrFun hctl 0]; exact hm, hrcv _ hmem, hqid⟩
  have hregT : ∀ q r, RegFrozenQ q r u → RegFrozenQ q r v := by
    intro q r hr
    rcases hr with h1 | ⟨m, hmem, hqid, hreg⟩
    · exact Or.inl (by rw [congrFun hctl 0]; exact h1)
    · exact Or.inr ⟨m, hrcv _ hmem, hqid, by rw [congrFun hctl 0]; exact hreg⟩
  have hreg6T : Reg6FrozenG u → Reg6FrozenG v := by
    intro h
    obtain ⟨a, b, h6, ha, hb⟩ := h
    exact ⟨a, b, by rw [congrFun hctl 0]; exact h6,
      frozenPayload_of_received hrcv ha, frozenPayload_of_received hrcv hb⟩
  obtain ⟨_, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  have hctl0 : v.ctl 0 = u.ctl 0 := congrFun hctl 0
  refine ⟨hcore, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [hctl]
    exact hctlOther c hc
  · intro c hc
    rw [hended]
    exact hendedOther c hc
  · rw [hctl0]
    exact hreg0
  · rw [hctl0]
    exact hreg1
  · rcases hphase with ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, h8, hm, hend, -⟩
    · exact Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, by rw [hctl0]; exact hm, by rw [hended]; exact hend,
        True.intro⟩
    · exact Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, by rw [hctl0]; exact hm, by rw [hended]; exact hend,
        True.intro⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, by rw [hctl0]; exact hm, by rw [hended]; exact hend,
        True.intro⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, by rw [hctl0]; exact hm,
        by rw [hended]; exact hend, True.intro⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, hmsgT 1 hm,
        by rw [hended]; exact hend, True.intro⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, by rw [hctl0]; exact h3,
        by rw [hctl0]; exact h6, by rw [hctl0]; exact h7, by rw [hctl0]; exact h8,
        hmsgT 1 hm, by rw [hended]; exact hend, True.intro⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, hregT 1 3 h3, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, hmsgT 1 hm,
        by rw [hended]; exact hend, True.intro⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, hregT 1 3 h3,
        by rw [hctl0]; exact h6, by rw [hctl0]; exact h7, by rw [hctl0]; exact h8,
        hmsgT 1 hm, by rw [hended]; exact hend, True.intro⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, hregT 1 3 h3, hreg6T h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, hmsgT 1 hm,
        by rw [hended]; exact hend, True.intro⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, hregT 1 3 h3,
        hreg6T h6, by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, hmsgT 1 hm,
        by rw [hended]; exact hend, True.intro⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, hregT 1 3 h3, hreg6T h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, hmsgT 1 hm, by rw [hended]; exact hend,
        True.intro⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, hreg6T h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, hmsgT 1 hm,
        by rw [hended]; exact hend, True.intro⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, hreg6T h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, hmsgT 1 hm,
        by rw [hended]; exact hend, True.intro⟩)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, hreg6T h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, hmsgT 1 hm,
        by rw [hended]; exact hend, True.intro⟩))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, hreg6T h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, hmsgT 1 hm,
        by rw [hended]; exact hend, True.intro⟩)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, hreg6T h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, hmsgT 1 hm,
        by rw [hended]; exact hend, True.intro⟩)))))))))))))))))

/-- The invariant after a crash: the start phase. -/
theorem invGuess_crash {u : CSys} (hu : InvGuess u) :
    InvGuess ⟨Step.apply u.ref .crash, Ctl.init (elaborateText p_guess),
      u.uarch, u.timeline⟩ := by
  obtain ⟨hcore, -, -, -, -, -⟩ := hu
  refine ⟨refCore_crash hcore, fun c _ => rfl, fun c _ => rfl, rfl, rfl,
    Or.inl ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩⟩
  show (Ctl.init (elaborateText p_guess) 0).pc = pGuessD.length
  simp only [Ctl.init, guess_entry_elab]

end Gabbro.Core.Goal.M1
