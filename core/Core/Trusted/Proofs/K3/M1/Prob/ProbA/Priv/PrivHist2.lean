module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivHist

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The history facts at `p_priv` under the privacy adversary (continued from
  `PrivHist.lean`): the full induction over reached histories.
-/

/-- The address after the stop instruction at `p_priv` is `29` only there. -/
theorem priv_pc_eq_29_of_stop {u : CSys} {i : Instr}
    (hi : (elaborateText p_priv).instr (u.ctl 0).pc = some i) (his : i = .stop) :
    (u.ctl 0).pc = 29 := by
  have hi2 : (elaborateText p_priv).instr (u.ctl 0).pc = some .stop := by
    rw [← his]
    exact hi
  have hc := priv_instr_cases _ _ hi2
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first | exact h1 | cases h2

/-- At every address below `29` the instruction at `p_priv` is not the stop. -/
theorem priv_stop_of_pc29 {u : CSys} {i : Instr}
    (hi : (elaborateText p_priv).instr (u.ctl 0).pc = some i)
    (hpc : (u.ctl 0).pc = 29) : i = .stop := by
  have hc := priv_instr_cases _ _ hi
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first | exact h2 | omega

/-- History facts at `p_priv` under the privacy adversary: the invariant, the
    address and ended flag by the acting count, the newest answers by the
    view-receive counts, the form of the choices, and the asks made. -/
theorem priv_hist_facts {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h : List Choice}
    (hr : Reached (Decl.ofText p_priv) (M.init p_priv) (privAdv hw (M.init p_priv) a) h) :
    InvPriv (lastState (M.init p_priv) h) ∧
    ((((lastState (M.init p_priv) h).ctl 0).pc = 4 + actsCount 0 h ∧
        (lastState (M.init p_priv) h).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h).ctl 0).pc = 29 ∧
        (lastState (M.init p_priv) h).ref.ended 0 = true ∧ actsCount 0 h = 26)) ∧
    (∀ q, newestReceived (lastState (M.init p_priv) h).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h = 0) ∧
    (∀ ch ∈ h, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0)) ∧
    (8 ≤ ((lastState (M.init p_priv) h).ctl 0).pc → 1 ≤ asksBy 0 0 h) ∧
    (11 ≤ ((lastState (M.init p_priv) h).ctl 0).pc → 1 ≤ asksBy 0 1 h) ∧
    (14 ≤ ((lastState (M.init p_priv) h).ctl 0).pc → 1 ≤ asksBy 0 2 h) := by
  induction hr with
  | nil =>
    have hpc0 : ((M.init p_priv).ctl 0).pc = 4 := priv_pc_init hE
    have hpc0' : ((lastState (M.init p_priv) ([] : List Choice)).ctl 0).pc = 4 := hpc0
    have hinit : M.init p_priv =
        codeInit (elaborateText p_priv) (fun _ => 0) none := by
      simp only [CodeModel.init, CodeModel.initDom, priv_code_eq hE, pPriv_text.2.2.2.2]
      have hdom : domainsOfText p_priv = fun _ => 0 := by
        funext c
        simp only [p_priv, domainsOfText_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
        simp only [pPrivD]
        rfl
      rw [hdom]
    have hend0 : (M.init p_priv).ref.ended 0 = false := by
      rw [hinit]
      simp only [codeInit, State.empty]
    have hnew0 : ∀ q, newestReceived (M.init p_priv).ref 0 q = none := by
      intro q
      rw [hinit]
      simp only [codeInit, newestReceived, State.empty, List.filter_nil, List.getLast?_nil,
        Option.map_none]
    refine ⟨invPriv_init hE, Or.inl ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lastState, List.getLast?_nil, Option.map_none, Option.getD_none, actsCount,
        List.filter_nil, List.length_nil]
      omega
    · simp only [lastState, List.getLast?_nil, Option.map_none, Option.getD_none]
      exact hend0
    · intro q
      simp only [lastState, List.getLast?_nil, Option.map_none, Option.getD_none, recvEvCount,
        List.map_nil, List.filter_nil, List.length_nil]
      exact ⟨fun _ => True.intro, fun _ => hnew0 q⟩
    · intro ch hch
      cases hch
    · intro hle
      omega
    · intro hle
      omega
    · intro hle
      omega
  | @step h0 d hd hr0 ih =>
    obtain ⟨hinv, hpcEnd, hnewest, hform, hask0, hask1, hask2⟩ := ih
    set u := lastState (M.init p_priv) h0 with hu
    have hstarted : u.ref.started 0 = true := priv_started0 hinv
    by_cases hcond : u.ref.started 0 = true ∧ u.ref.ended 0 = false
    · cases hrecvAt : recvAtPriv a u with
      | none =>
        have hAdv : privAdv hw (M.init p_priv) a h0 =
            actChoice (elaborateText p_priv) hw u 0 :=
          schedAdv_act (code := elaborateText p_priv) (hw := hw) hcond hrecvAt
        have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
            none := by
          rw [hAdv]
          exact randomDraw_actChoice _ _ _ _ _
        simp only [show ((randomDraw (Decl.ofText p_priv)
            (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) = none from by
          rw [hrnd]
          simp only [Option.map_none]]
        rw [hAdv]
        have hlast : lastState (M.init p_priv)
            (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
            (actChoice (elaborateText p_priv) hw u 0).2 := by
          simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
            Option.map_some, Option.getD_some]
        rw [hlast]
        obtain ⟨i, hi⟩ := priv_instr_exists_of_inv hf hc hinv hcond.2
        obtain ⟨r, vv, dd, cell, w, rd, hrdef, hf1⟩ := priv_actChoice_form hi
        have hstep := (priv_actChoice_step hf hc hinv hcond.2).1
        have hinv' := (priv_actChoice_step hf hc hinv hcond.2).2
        have hactc := (priv_class hf hc hinv hstep).2.1 r vv dd cell w rd hf1
        have hacts' : actsCount 0
            (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) = actsCount 0 h0 + 1 := by
          rw [actsCount_append, hf1]
          rfl
        have hrec' : (actChoice (elaborateText p_priv) hw u 0).2.ref.received =
            u.ref.received := priv_actChoice_received hi
        refine ⟨hinv', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rcases hpcEnd with ⟨hpcu, hendu⟩ | ⟨hpcu, hendu, -⟩
          · by_cases his : i = .stop
            · have hpc29 : (u.ctl 0).pc = 29 := priv_pc_eq_29_of_stop hi his
              refine Or.inr ⟨?_, ?_, ?_⟩
              · rcases hactc.2.2.2.2.2 with h1 | ⟨-, h1⟩
                · have hle := priv_pc_le_29 hinv'
                  omega
                · exact h1
              · exact priv_actChoice_ended_stop hi his
              · omega
            · have hpcne : (u.ctl 0).pc ≠ 29 := by
                intro hpc29
                exact his (priv_stop_of_pc29 hi hpc29)
              refine Or.inl ⟨?_, ?_⟩
              · rcases hactc.2.2.2.2.2 with h1 | ⟨h1, -⟩
                · omega
                · exact absurd h1 hpcne
              · rw [priv_actChoice_ended_ne hi his, hendu]
          · rw [hcond.2] at hendu
            cases hendu
        · intro q
          have hnew' : newestReceived (actChoice (elaborateText p_priv) hw u 0).2.ref 0 q =
              newestReceived u.ref 0 q := by
            simp only [newestReceived, hrec']
          have hvp : recvPred 0 q
              (viewOf (Decl.ofText p_priv) (actChoice (elaborateText p_priv) hw u 0)) = false := by
            cases hi2 : (elaborateText p_priv).instr (u.ctl 0).pc with
            | none => simp only [actChoice, hi2, viewOf, recvPred]
            | some j => cases j <;> simp only [actChoice, hi2, execStepOf, viewOf, recvPred]
          have hcnt : recvEvCount (Decl.ofText p_priv) 0 q
              (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
              recvEvCount (Decl.ofText p_priv) 0 q h0 := by
            rw [recvEvCount_append]
            simp only [hvp, List.filter_cons, List.filter_nil, List.length_nil,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [hnew', hcnt]
          exact hnewest q
        · intro ch hch
          simp only [List.mem_append, List.mem_singleton] at hch
          rcases hch with hch | rfl
          · exact hform ch hch
          · refine ⟨?_, ?_⟩
            · intro c1 r' vv' dd' cell' w' rd' heq c2 m hr'
              rw [hf1] at heq
              simp only [Option.some.injEq, CEv.act.injEq] at heq
              obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
              rw [hrdef] at hr'
              cases i <;> simp only [execStepOf] at hr' <;> cases hr'
            · intro c2 m heq
              rw [hf1] at heq
              simp only [Option.some.injEq] at heq
              cases heq
        · intro hle
          by_cases hpc7 : (u.ctl 0).pc = 7
          · have hi7 : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 7) := by
              rw [hpc7]
              exact priv_instr_ask7
            have hreg : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 7 = 0 := by
              have h1 : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 7 =
                  (u.ctl 0).reg 7 := rfl
              rw [h1]
              exact priv_reg7_of_pc7 hinv hpc7
            rw [priv_ask_increment hi7 hreg]
            omega
          · rw [asksBy_append]
            have hge : 1 ≤ asksBy 0 0 h0 := by
              apply hask0
              rcases hactc.2.2.2.2.2 with h1 | ⟨h1, -⟩
              · omega
              · omega
            omega
        · intro hle
          by_cases hpc10 : (u.ctl 0).pc = 10
          · have hi10 : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 8) := by
              rw [hpc10]
              exact priv_instr_ask8
            have hreg : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 = 1 := by
              have h1 : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 =
                  (u.ctl 0).reg 8 := rfl
              rw [h1]
              exact priv_reg8_of_pc10 hinv hpc10
            rw [priv_ask_increment hi10 hreg]
            omega
          · rw [asksBy_append]
            have hge : 1 ≤ asksBy 0 1 h0 := by
              apply hask1
              rcases hactc.2.2.2.2.2 with h1 | ⟨h1, -⟩
              · omega
              · omega
            omega
        · intro hle
          by_cases hpc13 : (u.ctl 0).pc = 13
          · have hi13 : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 9) := by
              rw [hpc13]
              exact priv_instr_ask9
            have hreg : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 = 2 := by
              have h1 : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 =
                  (u.ctl 0).reg 9 := rfl
              rw [h1]
              exact priv_reg9_of_pc13 hinv hpc13
            rw [priv_ask_increment hi13 hreg]
            omega
          · rw [asksBy_append]
            have hge : 1 ≤ asksBy 0 2 h0 := by
              apply hask2
              rcases hactc.2.2.2.2.2 with h1 | ⟨h1, -⟩
              · omega
              · omega
            omega
      | some m =>
        have hAdv : privAdv hw (M.init p_priv) a h0 = recvChoice u 0 m :=
          schedAdv_recv (code := elaborateText p_priv) (hw := hw) (m := m) hcond hrecvAt
        rw [hAdv] at hd
        have hrecvFacts := priv_recv_facts hf hc ha hinv hstarted hrecvAt hd
        obtain ⟨hstep, hinv', hex', hnewOther, hended', hpc'⟩ := hrecvFacts
        obtain ⟨m', hf1', hqid', hnew'⟩ := hex'
        have hacts' : actsCount 0 (h0 ++
            [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) = actsCount 0 h0 := by
          rw [actsCount_append]
          simp only [hf1', Nat.add_zero]
        have hasks' : ∀ q, asksBy 0 q (h0 ++
            [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) = asksBy 0 q h0 := by
          intro q
          rw [asksBy_append]
          simp only [hf1', CEv.emit, List.countP_cons, List.countP_nil, ↓reduceIte, Nat.add_zero,
            Bool.false_eq_true, if_false]
        cases hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 with
        | none =>
          simp only [hrnd, Option.map_none]
          rw [hAdv]
          have hrnd' : randomDraw (Decl.ofText p_priv) (recvChoice u 0 m).1 = none := by
            rw [← hAdv]
            exact hrnd
          have hwd : withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d =
              recvChoice u 0 m := withDraw_of_none hrnd'
          rw [hwd] at hstep hinv' hf1' hnew' hnewOther hended' hpc'
          have hf1'' := hf1'
          have hqid'' := hqid'
          have hnew'' := hnew'
          have hlast : lastState (M.init p_priv) (h0 ++ [recvChoice u 0 m]) =
              (recvChoice u 0 m).2 := by
            simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
              Option.map_some, Option.getD_some]
          rw [hlast]
          refine ⟨hinv', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rcases hpcEnd with ⟨hpcu, hendu⟩ | ⟨hpcu, hendu, hactu⟩
            · refine Or.inl ⟨?_, ?_⟩
              · rw [hpc', hpcu, ← hwd, hacts']
              · rw [hended', hendu]
            · refine Or.inr ⟨?_, ?_, ?_⟩
              · rw [hpc', hpcu]
              · rw [hended', hendu]
              · rw [← hwd, hacts', hactu]
          · intro q
            by_cases hqq : q = m.qid
            · subst hqq
              have hvp : recvPred 0 m.qid
                  (viewOf (Decl.ofText p_priv) (recvChoice u 0 m)) = true := by
                by_cases hc1 : (Decl.ofText p_priv).random m.qid ≠ [] ∨
                    ((Decl.ofText p_priv).privacy m.qid).isSome
                · simp only [viewOf, recvChoice, if_pos hc1, recvPred, beq_self_eq_true,
                    Bool.true_and]
                · simp only [viewOf, recvChoice, if_neg hc1, recvPred, beq_self_eq_true,
                    Bool.true_and]
              have hcnt : recvEvCount (Decl.ofText p_priv) 0 m.qid
                  (h0 ++ [recvChoice u 0 m]) = recvEvCount (Decl.ofText p_priv) 0 m.qid h0 + 1 := by
                rw [recvEvCount_append]
                simp only [hvp, List.filter_cons, List.filter_nil, ↓reduceIte, List.length_cons,
                  List.length_nil, Bool.false_eq_true, if_false]
              constructor
              · intro hnone
                rw [hnew''] at hnone
                cases hnone
              · intro hzero
                rw [hcnt] at hzero
                omega
            · have hvp : recvPred 0 q
                  (viewOf (Decl.ofText p_priv) (recvChoice u 0 m)) = false := by
                have hne : m.qid ≠ q := fun hh => hqq hh.symm
                by_cases hc1 : (Decl.ofText p_priv).random m.qid ≠ [] ∨
                    ((Decl.ofText p_priv).privacy m.qid).isSome
                · simp only [viewOf, recvChoice, if_pos hc1, recvPred, beq_self_eq_true,
                    Bool.true_and]
                  cases hbeq : (m.qid == q) with
                  | false => rfl
                  | true => exact absurd (beq_iff_eq.mp hbeq) hne
                · simp only [viewOf, recvChoice, if_neg hc1, recvPred, beq_self_eq_true,
                    Bool.true_and]
                  cases hbeq : (m.qid == q) with
                  | false => rfl
                  | true => exact absurd (beq_iff_eq.mp hbeq) hne
              have hcnt : recvEvCount (Decl.ofText p_priv) 0 q
                  (h0 ++ [recvChoice u 0 m]) = recvEvCount (Decl.ofText p_priv) 0 q h0 := by
                rw [recvEvCount_append]
                simp only [hvp, List.filter_cons, List.filter_nil, ↓reduceIte, List.length_nil,
                  Nat.add_zero, Bool.false_eq_true, if_false]
              rw [hnewOther q hqq, hcnt]
              exact hnewest q
          · intro ch hch
            simp only [List.mem_append, List.mem_singleton] at hch
            rcases hch with hch | rfl
            · exact hform ch hch
            · refine ⟨?_, ?_⟩
              · intro c1 r' vv' dd' cell' w' rd' heq
                rw [hf1''] at heq
                simp only [Option.some.injEq] at heq
                cases heq
              · intro c2 m2 heq
                rw [hf1''] at heq
                simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at heq
                exact heq.1.symm
          · intro hle
            have hge : 1 ≤ asksBy 0 0 h0 := hask0 (by omega)
            rw [← hwd, hasks' 0]
            exact hge
          · intro hle
            have hge : 1 ≤ asksBy 0 1 h0 := hask1 (by omega)
            rw [← hwd, hasks' 1]
            exact hge
          · intro hle
            have hge : 1 ≤ asksBy 0 2 h0 := hask2 (by omega)
            rw [← hwd, hasks' 2]
            exact hge
        | some ws =>
          simp only [hrnd, Option.map_some]
          rw [hAdv]
          have hlast : lastState (M.init p_priv)
              (h0 ++ [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) =
              (withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d).2 := by
            simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
              Option.map_some, Option.getD_some]
          rw [hlast]
          refine ⟨hinv', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rcases hpcEnd with ⟨hpcu, hendu⟩ | ⟨hpcu, hendu, hactu⟩
            · refine Or.inl ⟨?_, ?_⟩
              · rw [hpc', hpcu, hacts']
              · rw [hended', hendu]
            · refine Or.inr ⟨?_, ?_, ?_⟩
              · rw [hpc', hpcu]
              · rw [hended', hendu]
              · rw [hacts', hactu]
          · intro q
            by_cases hqq : q = m.qid
            · subst hqq
              have hvp : recvPred 0 m.qid
                  (viewOf (Decl.ofText p_priv)
                    (withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d)) = true := by
                simp only [viewOf, hf1']
                by_cases hc1 : (Decl.ofText p_priv).random m'.qid ≠ [] ∨
                    ((Decl.ofText p_priv).privacy m'.qid).isSome = true
                · rw [if_pos hc1]
                  simp only [recvPred, hqid', beq_self_eq_true, Bool.true_and]
                · rw [if_neg hc1]
                  simp only [recvPred, hqid', beq_self_eq_true, Bool.true_and]
              have hcnt : recvEvCount (Decl.ofText p_priv) 0 m.qid
                  (h0 ++ [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) =
                  recvEvCount (Decl.ofText p_priv) 0 m.qid h0 + 1 := by
                rw [recvEvCount_append]
                simp only [hvp, List.filter_cons, List.filter_nil, ↓reduceIte, List.length_cons,
                  List.length_nil, Bool.false_eq_true, if_false]
              constructor
              · intro hnone
                rw [hnew'] at hnone
                cases hnone
              · intro hzero
                rw [hcnt] at hzero
                omega
            · have hvp : recvPred 0 q
                  (viewOf (Decl.ofText p_priv)
                    (withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d)) = false := by
                have hne : m.qid ≠ q := fun hh => hqq hh.symm
                simp only [viewOf, hf1']
                by_cases hc1 : (Decl.ofText p_priv).random m'.qid ≠ [] ∨
                    ((Decl.ofText p_priv).privacy m'.qid).isSome = true
                · rw [if_pos hc1]
                  simp only [recvPred, hqid', beq_self_eq_true, Bool.true_and]
                  cases hbeq : (m.qid == q) with
                  | false => rfl
                  | true => exact absurd (beq_iff_eq.mp hbeq) hne
                · rw [if_neg hc1]
                  simp only [recvPred, hqid', beq_self_eq_true, Bool.true_and]
                  cases hbeq : (m.qid == q) with
                  | false => rfl
                  | true => exact absurd (beq_iff_eq.mp hbeq) hne
              have hcnt : recvEvCount (Decl.ofText p_priv) 0 q
                  (h0 ++ [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) =
                  recvEvCount (Decl.ofText p_priv) 0 q h0 := by
                rw [recvEvCount_append]
                simp only [hvp, List.filter_cons, List.filter_nil, ↓reduceIte, List.length_nil,
                  Nat.add_zero, Bool.false_eq_true, if_false]
              rw [hnewOther q hqq, hcnt]
              exact hnewest q
          · intro ch hch
            simp only [List.mem_append, List.mem_singleton] at hch
            rcases hch with hch | rfl
            · exact hform ch hch
            · refine ⟨?_, ?_⟩
              · intro c1 r' vv' dd' cell' w' rd' heq
                rw [hf1'] at heq
                simp only [Option.some.injEq] at heq
                cases heq
              · intro c2 m2 heq
                rw [hf1'] at heq
                simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at heq
                exact heq.1.symm
          · intro hle
            have hge : 1 ≤ asksBy 0 0 h0 := hask0 (by omega)
            rw [hasks' 0]
            exact hge
          · intro hle
            have hge : 1 ≤ asksBy 0 1 h0 := hask1 (by omega)
            rw [hasks' 1]
            exact hge
          · intro hle
            have hge : 1 ≤ asksBy 0 2 h0 := hask2 (by omega)
            rw [hasks' 2]
            exact hge
    · have hAdv : privAdv hw (M.init p_priv) a h0 = (none, u) :=
        schedAdv_wait (c := 0) (recvAt := recvAtPriv a) hcond
      have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
          none := by
        rw [hAdv]
        rfl
      simp only [show ((randomDraw (Decl.ofText p_priv)
          (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) = none from by
        rw [hrnd]
        simp only [Option.map_none]]
      rw [hAdv]
      have hlast : lastState (M.init p_priv) (h0 ++ [(none, u)]) = u := by
        simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.map_some, Option.getD_some]
      rw [hlast]
      have hacts0 : actsCount 0 (h0 ++ [(none, u)]) = actsCount 0 h0 := by
        rw [actsCount_append]
        rfl
      have hasks0 : ∀ q, asksBy 0 q (h0 ++ [(none, u)]) = asksBy 0 q h0 := by
        intro q
        rw [asksBy_append]
        simp only [CEv.emit, List.countP_nil, Nat.add_zero]
      refine ⟨hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hpcEnd with ⟨hpcu, hendu⟩ | ⟨hpcu, hendu, hactu⟩
        · exact Or.inl ⟨by rw [hacts0]; exact hpcu, hendu⟩
        · exact Or.inr ⟨hpcu, hendu, by rw [hacts0]; exact hactu⟩
      · intro q
        have hcnt : recvEvCount (Decl.ofText p_priv) 0 q (h0 ++ [(none, u)]) =
            recvEvCount (Decl.ofText p_priv) 0 q h0 := by
          rw [recvEvCount_append]
          simp only [viewOf, recvPred, List.filter_cons, List.filter_nil, ↓reduceIte,
            List.length_nil, Nat.add_zero, Bool.false_eq_true, if_false]
        rw [hcnt]
        exact hnewest q
      · intro ch hch
        simp only [List.mem_append, List.mem_singleton] at hch
        rcases hch with hch | rfl
        · exact hform ch hch
        · refine ⟨?_, ?_⟩
          · intro c1 r' vv' dd' cell' w' rd' heq
            cases heq
          · intro c2 m2 heq
            cases heq
      · intro hle
        rw [hasks0 0]
        exact hask0 hle
      · intro hle
        rw [hasks0 1]
        exact hask1 hle
      · intro hle
        rw [hasks0 2]
        exact hask2 hle


end Gabbro.Core.Goal.M1
