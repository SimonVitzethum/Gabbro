module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.CoreInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Code and declaration facts of `p_priv`, and its reachable-state invariant:
  context `0` walks its thirteen addresses in order, registers `0` and `1`
  staying `0`, register `2` holding the payload of the first taken answer,
  register `3` that of the second, register `4` that of the third, register
  `5` their lor combination from the third, register `6` the land result,
  and the message register holding an answer that arrived (or none).
-/

/-- The code of `p_priv` under any model with the trusted elaboration. -/
theorem priv_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_priv = elaborateText p_priv := by
  have hdev : devicesOfText p_priv = [] := by
    simp only [devicesOfText, pPriv_text.1, pPrivD]
    rfl
  simp only [CodeModel.code, hE, hdev, Gabbro.Core.LibAB.withDevices]

/-- The instruction at each address of `p_priv`. -/
theorem priv_instr_elab : ∀ pc, (elaborateText p_priv).instr pc =
    if pc = 3 then some (.ask 0)
    else if pc = 4 then some (.take 1 0)
    else if pc = 5 then some (.msgPayload 2 1)
    else if pc = 6 then some (.ask 1)
    else if pc = 7 then some (.take 1 1)
    else if pc = 8 then some (.msgPayload 3 1)
    else if pc = 9 then some (.ask 2)
    else if pc = 10 then some (.take 1 2)
    else if pc = 11 then some (.msgPayload 4 1)
    else if pc = 12 then some (.arith .lor 5 2 4)
    else if pc = 13 then some (.arith .land 6 3 5)
    else if pc = 14 then some (.send 0 6 0 0 false none)
    else if pc = 15 then some .stop
    else none := by
  intro pc
  by_cases h3 : pc = 3
  · subst h3
    have hs : pPrivS[0]? = some (.ask (.num 0)) := by
      simp only [pPrivS, List.getElem?_cons_zero]
    have h := pPriv_code 0 _ hs
    simp only [↓reduceIte]
    exact h
  · by_cases h4 : pc = 4
    · subst h4
      have hs : pPrivS[1]? = some (.take (.num 1) (.num 0)) := by
        simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have h := pPriv_code 1 _ hs
      have hlen : pPrivD.length + 1 = 4 := rfl
      rw [hlen] at h
      simp only [h3, ↓reduceIte]
      exact h
    · by_cases h5 : pc = 5
      · subst h5
        have hs : pPrivS[2]? = some (.msgPayload (.num 2) (.num 1)) := by
          simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have h := pPriv_code 2 _ hs
        have hlen : pPrivD.length + 2 = 5 := rfl
        rw [hlen] at h
        simp only [h3, h4, ↓reduceIte]
        exact h
      · by_cases h6 : pc = 6
        · subst h6
          have hs : pPrivS[3]? = some (.ask (.num 1)) := by
            simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
          have h := pPriv_code 3 _ hs
          have hlen : pPrivD.length + 3 = 6 := rfl
          rw [hlen] at h
          simp only [h3, h4, h5, ↓reduceIte]
          exact h
        · by_cases h7 : pc = 7
          · subst h7
            have hs : pPrivS[4]? = some (.take (.num 1) (.num 1)) := by
              simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
            have h := pPriv_code 4 _ hs
            have hlen : pPrivD.length + 4 = 7 := rfl
            rw [hlen] at h
            simp only [h3, h4, h5, h6, ↓reduceIte]
            exact h
          · by_cases h8 : pc = 8
            · subst h8
              have hs : pPrivS[5]? = some (.msgPayload (.num 3) (.num 1)) := by
                simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
              have h := pPriv_code 5 _ hs
              have hlen : pPrivD.length + 5 = 8 := rfl
              rw [hlen] at h
              simp only [h3, h4, h5, h6, h7, ↓reduceIte]
              exact h
            · by_cases h9 : pc = 9
              · subst h9
                have hs : pPrivS[6]? = some (.ask (.num 2)) := by
                  simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                have h := pPriv_code 6 _ hs
                have hlen : pPrivD.length + 6 = 9 := rfl
                rw [hlen] at h
                simp only [h3, h4, h5, h6, h7, h8, ↓reduceIte]
                exact h
              · by_cases h10 : pc = 10
                · subst h10
                  have hs : pPrivS[7]? = some (.take (.num 1) (.num 2)) := by
                    simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                  have h := pPriv_code 7 _ hs
                  have hlen : pPrivD.length + 7 = 10 := rfl
                  rw [hlen] at h
                  simp only [h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
                  exact h
                · by_cases h11 : pc = 11
                  · subst h11
                    have hs : pPrivS[8]? = some (.msgPayload (.num 4) (.num 1)) := by
                      simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                    have h := pPriv_code 8 _ hs
                    have hlen : pPrivD.length + 8 = 11 := rfl
                    rw [hlen] at h
                    simp only [h3, h4, h5, h6, h7, h8, h9, h10, ↓reduceIte]
                    exact h
                  · by_cases h12 : pc = 12
                    · subst h12
                      have hs : pPrivS[9]? = some (.arith .lor (.num 5) (.num 2) (.num 4)) := by
                        simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                      have h := pPriv_code 9 _ hs
                      have hlen : pPrivD.length + 9 = 12 := rfl
                      rw [hlen] at h
                      simp only [h3, h4, h5, h6, h7, h8, h9, h10, h11, ↓reduceIte]
                      exact h
                    · by_cases h13 : pc = 13
                      · subst h13
                        have hs : pPrivS[10]? =
                            some (.arith .land (.num 6) (.num 3) (.num 5)) := by
                          simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                        have h := pPriv_code 10 _ hs
                        have hlen : pPrivD.length + 10 = 13 := rfl
                        rw [hlen] at h
                        simp only [h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte]
                        exact h
                      · by_cases h14 : pc = 14
                        · subst h14
                          have hs : pPrivS[11]? =
                              some (.send (.num 0) (.num 6) 0 0 false none) := by
                            simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                          have h := pPriv_code 11 _ hs
                          have hlen : pPrivD.length + 11 = 14 := rfl
                          rw [hlen] at h
                          simp only [h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
                            ↓reduceIte]
                          exact h
                        · by_cases h15 : pc = 15
                          · subst h15
                            have hs : pPrivS[12]? = some .stop := by
                              simp only [pPrivS, List.getElem?_cons_succ,
                                List.getElem?_cons_zero]
                            have h := pPriv_code 12 _ hs
                            have hlen : pPrivD.length + 12 = 15 := rfl
                            rw [hlen] at h
                            simp only [h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
                              ↓reduceIte]
                            exact h
                          · simp only [h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
                              h15, ↓reduceIte]
                            by_cases hlt : pc < 3
                            · have hdlen : pPrivD.length = 3 := rfl
                              have h := elaborateText_printTextOf_instr_header
                                (ds := pPrivD) (ss := pPrivS) pPriv_textOk pPriv_ne
                                (j := pc) (by rw [hdlen]; exact hlt)
                              exact h
                            · have hge : 16 ≤ pc := by omega
                              have hlen : (placed p_priv).length = 16 := by
                                show (placed (printTextOf pPrivD pPrivS)).length = 16
                                rw [placed_printTextOf pPriv_textOk pPriv_ne]
                                simp only [List.length_map, List.length_range, pPrivD, pPrivS,
                                  List.length_cons, List.length_nil]
                              have hnone : (placed p_priv)[pc]? = none :=
                                List.getElem?_eq_none_iff.mpr (by rw [hlen]; omega)
                              show ((placed p_priv)[pc]?).bind Prod.fst = none
                              rw [hnone]
                              rfl

/-- Every context enters `p_priv` at its first body address `3`. -/
theorem priv_entry_elab : ∀ c, (elaborateText p_priv).entry c = 3 := by
  intro c
  have h := entry_printTextOf_default pPriv_declPrintable pPriv_textOk pPriv_ne c (by rfl)
  have hdlen : pPrivD.length = 3 := rfl
  rw [hdlen] at h
  exact h

/-- No context is outside in `p_priv`. -/
theorem priv_decl_outside : ∀ c, (Decl.ofText p_priv).outside c = false := by
  intro c
  simp only [p_priv, decl_outside_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
  simp only [pPrivD]
  rfl

/-- Every answer to `p_priv` carries label `0`. -/
theorem priv_decl_qlabel : ∀ q, (Decl.ofText p_priv).qlabel q = 0 := by
  intro q
  simp only [p_priv, decl_qlabel_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
  simp only [pPrivD]
  rfl

/-- The message register of `p_priv` holds nothing or an answer to question
    `q` that arrived. -/
def MsgFrozenQ (q : Nat) (u : CSys) : Prop :=
  (u.ctl 0).msg 1 = none ∨
    ∃ m, (u.ctl 0).msg 1 = some m ∧ (0, m) ∈ u.ref.received ∧ m.qid = q

/-- The message register holds nothing or the newest answer to the question
    in register `2` (the question the third take at `p_priv` names). -/
def MsgFrozenReg (u : CSys) : Prop :=
  (u.ctl 0).msg 1 = none ∨
    ∃ m, (u.ctl 0).msg 1 = some m ∧ (0, m) ∈ u.ref.received ∧
      m.qid = (u.ctl 0).reg 2

/-- Register `r` of `p_priv` holds `0` or the payload of an answer to
    question `q` that arrived. -/
def RegFrozenQ (q r : Nat) (u : CSys) : Prop :=
  (u.ctl 0).reg r = 0 ∨
    ∃ m, (0, m) ∈ u.ref.received ∧ m.qid = q ∧
      (u.ctl 0).reg r = m.payload % 2 ^ 64

/-- The reachable-state invariant of `p_priv`. -/
def InvPriv (u : CSys) : Prop :=
  RefCore u.ref ∧ (∀ c, c ≠ 0 → u.ctl c = Ctl.init (elaborateText p_priv) c) ∧
  (∀ c, c ≠ 0 → u.ref.ended c = false) ∧ (u.ctl 0).reg 0 = 0 ∧ (u.ctl 0).reg 1 = 0 ∧
  (((u.ctl 0).pc = 3 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).msg 1 = none ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 4 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).msg 1 = none ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 5 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ MsgFrozenQ 0 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 6 ∧ (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧ (u.ctl 0).reg 5 = 0 ∧
      (u.ctl 0).reg 6 = 0 ∧ MsgFrozenQ 0 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 7 ∧ (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧ (u.ctl 0).reg 5 = 0 ∧
      (u.ctl 0).reg 6 = 0 ∧ MsgFrozenQ 0 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 8 ∧ RegFrozenQ 0 2 u ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ MsgFrozenQ 0 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 9 ∧ RegFrozenQ 0 2 u ∧
      (u.ctl 0).reg 3 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ MsgFrozenQ 0 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 10 ∧ RegFrozenQ 0 2 u ∧
      (u.ctl 0).reg 3 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ MsgFrozenQ 0 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 11 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 0 3 u ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ MsgFrozenReg u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 12 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 0 3 u ∧
      (u.ctl 0).reg 4 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧ (u.ctl 0).reg 5 = 0 ∧
      (u.ctl 0).reg 6 = 0 ∧ MsgFrozenReg u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 13 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 0 3 u ∧
      (u.ctl 0).reg 4 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 5 = (Nat.lor ((u.ctl 0).reg 2) ((u.ctl 0).reg 4)) % 2 ^ 64 ∧
      (u.ctl 0).reg 6 = 0 ∧ MsgFrozenReg u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 14 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 0 3 u ∧
      (u.ctl 0).reg 4 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 5 = (Nat.lor ((u.ctl 0).reg 2) ((u.ctl 0).reg 4)) % 2 ^ 64 ∧
      (u.ctl 0).reg 6 =
        (Nat.land ((u.ctl 0).reg 3) ((u.ctl 0).reg 5)) % 2 ^ 64 ∧
      MsgFrozenReg u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 15 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 0 3 u ∧
      (u.ctl 0).reg 4 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 5 = (Nat.lor ((u.ctl 0).reg 2) ((u.ctl 0).reg 4)) % 2 ^ 64 ∧
      (u.ctl 0).reg 6 =
        (Nat.land ((u.ctl 0).reg 3) ((u.ctl 0).reg 5)) % 2 ^ 64 ∧
      MsgFrozenReg u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 15 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 0 3 u ∧
      (u.ctl 0).reg 4 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 5 = (Nat.lor ((u.ctl 0).reg 2) ((u.ctl 0).reg 4)) % 2 ^ 64 ∧
      (u.ctl 0).reg 6 =
        (Nat.land ((u.ctl 0).reg 3) ((u.ctl 0).reg 5)) % 2 ^ 64 ∧
      MsgFrozenReg u ∧ u.ref.ended 0 = true ∧ True))

/-- The start state of `p_priv` keeps the invariant, at the first ask. -/
theorem invPriv_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    InvPriv (M.init p_priv) := by
  have hinit : M.init p_priv =
      codeInit (elaborateText p_priv) (fun _ => 0) none := by
    simp only [CodeModel.init, CodeModel.initDom, priv_code_eq hE, pPriv_text.2.2.2.2]
    have hdom : domainsOfText p_priv = fun _ => 0 := by
      funext c
      simp only [p_priv, domainsOfText_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
      simp only [pPrivD]
      rfl
    rw [hdom]
  rw [hinit]
  refine ⟨refCore_init, fun c _ => rfl, fun c _ => rfl, rfl, rfl, Or.inl ⟨?_, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, True.intro⟩⟩
  show (Ctl.init (elaborateText p_priv) 0).pc = 3
  simp only [Ctl.init, priv_entry_elab]

/-- The invariant is preserved by a successor with the same control and
    ended flags and at least the same received answers, over a core
    reference state. -/
theorem invPriv_of_ctl_received {u v : CSys} (hu : InvPriv u) (hctl : v.ctl = u.ctl)
    (hended : ∀ c, v.ref.ended c = u.ref.ended c)
    (hrcv : ∀ p, p ∈ u.ref.received → p ∈ v.ref.received) (hcore : RefCore v.ref) :
    InvPriv v := by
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
  have hmsgRegT : MsgFrozenReg u → MsgFrozenReg v := by
    intro hq
    rcases hq with h1 | ⟨m, hm, hmem, hqid⟩
    · exact Or.inl (by rw [congrFun hctl 0]; exact h1)
    · exact Or.inr ⟨m, by rw [congrFun hctl 0]; exact hm, hrcv _ hmem,
        by rw [congrFun hctl 0]; exact hqid⟩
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
  · rcases hphase with ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ | ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ | ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ | ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ | ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ | ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ | ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩
    · exact Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4, by rw [hctl0]; exact h5,
        by rw [hctl0]; exact h6, by rw [hctl0]; exact hm, by rw [hended]; exact hend,
        True.intro⟩
    · exact Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4, by rw [hctl0]; exact h5,
        by rw [hctl0]; exact h6, by rw [hctl0]; exact hm, by rw [hended]; exact hend,
        True.intro⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4, by rw [hctl0]; exact h5,
        by rw [hctl0]; exact h6, hmsgT 0 hm, by rw [hended]; exact hend,
        True.intro⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, by rw [hctl0]; exact h6, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, by rw [hctl0]; exact h6, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, by rw [hctl0]; exact h6, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, by rw [hctl0]; exact h6, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, by rw [hctl0]; exact h6, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, hregT 0 3 h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        hmsgRegT hm, by rw [hended]; exact hend, True.intro⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, hregT 0 3 h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        hmsgRegT hm, by rw [hended]; exact hend, True.intro⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, hregT 0 3 h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        hmsgRegT hm, by rw [hended]; exact hend, True.intro⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, hregT 0 3 h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        hmsgRegT hm, by rw [hended]; exact hend, True.intro⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, hregT 0 3 h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        hmsgRegT hm, by rw [hended]; exact hend, True.intro⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, hregT 0 3 h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        hmsgRegT hm, by rw [hended]; exact hend, True.intro⟩))))))))))))

/-- The invariant after a crash: the start phase. -/
theorem invPriv_crash {u : CSys} (hu : InvPriv u) :
    InvPriv ⟨Step.apply u.ref .crash, Ctl.init (elaborateText p_priv),
      u.uarch, u.timeline⟩ := by
  obtain ⟨hcore, -, -, -, -, -⟩ := hu
  refine ⟨refCore_crash hcore, fun c _ => rfl, fun c _ => rfl, rfl, rfl,
    Or.inl ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩⟩
  show (Ctl.init (elaborateText p_priv) 0).pc = 3
  simp only [Ctl.init, priv_entry_elab]


/-- A received answer in a core state carries a word payload. -/
theorem priv_refCore_payload_lt {s : State} (hs : RefCore s) {m : Msg}
    (hm : (0, m) ∈ s.received) : m.payload < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h17, _, _⟩ := hs
  exact (h17 (0, m) hm).2.2

end Gabbro.Core.Goal.M1
