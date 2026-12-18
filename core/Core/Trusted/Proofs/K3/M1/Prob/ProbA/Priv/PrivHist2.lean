module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivHist2Base
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivHist

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The history facts at `p_priv` under the privacy adversary (continued from
  `PrivHist.lean`): the full induction over reached histories.
-/

/-- An acting choice is never a view-receive, in general form. -/
theorem actChoice_recvPred_gen {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {q : Nat} :
    recvPred 0 q (viewOf decl (actChoice code hw u 0)) = false := by
  cases hi2 : code.instr (u.ctl 0).pc with
  | none => simp only [actChoice, hi2, viewOf, recvPred]
  | some j => cases j <;> simp only [actChoice, hi2, execStepOf, viewOf, recvPred]

/-- An executed instruction step is never a receive step, in general form. -/
theorem execStepOf_ne_recv_gen {c : Ctx} {s : State} {l : Ctl} {i : Instr} {c2 : Ctx} {m : Msg}
    (h : execStepOf c s l i = some (.recv c2 m)) : False := by
  cases i <;> simp only [execStepOf] at h <;> cases h

/-- The view-receive predicate of a receive choice at its own question, in general form. -/
theorem recvPred_viewOf_recvChoice_true_pos_gen {decl : Decl} {u : CSys} {m : Msg}
    (hc1 : decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome) :
    recvPred 0 m.qid (viewOf decl (recvChoice u 0 m)) = true := by
  simp only [viewOf, recvChoice, if_pos hc1, recvPred, beq_self_eq_true, Bool.true_and]

/-- The view-receive predicate of a receive choice at its own question, undeclared form. -/
theorem recvPred_viewOf_recvChoice_true_neg_gen {decl : Decl} {u : CSys} {m : Msg}
    (hc1 : ¬ (decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome)) :
    recvPred 0 m.qid (viewOf decl (recvChoice u 0 m)) = true := by
  simp only [viewOf, recvChoice, if_neg hc1, recvPred, beq_self_eq_true, Bool.true_and]

/-- The view-receive predicate of a receive choice at another question, in general form. -/
theorem recvPred_viewOf_recvChoice_false_pos_gen {decl : Decl} {u : CSys} {q : Nat} {m : Msg}
    (hc1 : decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome) (hne : m.qid ≠ q) :
    recvPred 0 q (viewOf decl (recvChoice u 0 m)) = false := by
  simp only [viewOf, recvChoice, if_pos hc1, recvPred, beq_self_eq_true, Bool.true_and]
  cases hbeq : (m.qid == q) with
  | false => rfl
  | true => exact absurd (beq_iff_eq.mp hbeq) hne

/-- The view-receive predicate of a receive choice at another question, undeclared form. -/
theorem recvPred_viewOf_recvChoice_false_neg_gen {decl : Decl} {u : CSys} {q : Nat} {m : Msg}
    (hc1 : ¬ (decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome)) (hne : m.qid ≠ q) :
    recvPred 0 q (viewOf decl (recvChoice u 0 m)) = false := by
  simp only [viewOf, recvChoice, if_neg hc1, recvPred, beq_self_eq_true, Bool.true_and]
  cases hbeq : (m.qid == q) with
  | false => rfl
  | true => exact absurd (beq_iff_eq.mp hbeq) hne

/-- The view-receive predicate of a drawn receive at its own question, in general form. -/
theorem recvPred_viewOf_withDraw_true_pos_gen {decl : Decl} {u : CSys} {m m' : Msg} {d : Nat}
    (hf1' : (withDraw decl u (recvChoice u 0 m) d).1 = some (.env (.recv 0 m')))
    (hc1 : decl.random m'.qid ≠ [] ∨ (decl.privacy m'.qid).isSome = true) :
    recvPred 0 m'.qid (viewOf decl (withDraw decl u (recvChoice u 0 m) d)) = true := by
  simp only [viewOf, hf1']
  rw [if_pos hc1]
  simp only [recvPred, beq_self_eq_true, Bool.true_and]

/-- The view-receive predicate of a drawn receive at its own question, undeclared form. -/
theorem recvPred_viewOf_withDraw_true_neg_gen {decl : Decl} {u : CSys} {m m' : Msg} {d : Nat}
    (hf1' : (withDraw decl u (recvChoice u 0 m) d).1 = some (.env (.recv 0 m')))
    (hc1 : ¬ (decl.random m'.qid ≠ [] ∨ (decl.privacy m'.qid).isSome = true)) :
    recvPred 0 m'.qid (viewOf decl (withDraw decl u (recvChoice u 0 m) d)) = true := by
  simp only [viewOf, hf1']
  rw [if_neg hc1]
  simp only [recvPred, beq_self_eq_true, Bool.true_and]

/-- The view-receive predicate of a drawn receive at another question, in general form. -/
theorem recvPred_viewOf_withDraw_false_pos_gen {decl : Decl} {u : CSys} {q : Nat} {m m' : Msg} {d : Nat}
    (hf1' : (withDraw decl u (recvChoice u 0 m) d).1 = some (.env (.recv 0 m')))
    (hc1 : decl.random m'.qid ≠ [] ∨ (decl.privacy m'.qid).isSome = true) (hne : m'.qid ≠ q) :
    recvPred 0 q (viewOf decl (withDraw decl u (recvChoice u 0 m) d)) = false := by
  simp only [viewOf, hf1']
  rw [if_pos hc1]
  simp only [recvPred, beq_self_eq_true, Bool.true_and]
  cases hbeq : (m'.qid == q) with
  | false => rfl
  | true => exact absurd (beq_iff_eq.mp hbeq) hne

/-- The view-receive predicate of a drawn receive at another question, undeclared form. -/
theorem recvPred_viewOf_withDraw_false_neg_gen {decl : Decl} {u : CSys} {q : Nat} {m m' : Msg} {d : Nat}
    (hf1' : (withDraw decl u (recvChoice u 0 m) d).1 = some (.env (.recv 0 m')))
    (hc1 : ¬ (decl.random m'.qid ≠ [] ∨ (decl.privacy m'.qid).isSome = true)) (hne : m'.qid ≠ q) :
    recvPred 0 q (viewOf decl (withDraw decl u (recvChoice u 0 m) d)) = false := by
  simp only [viewOf, hf1']
  rw [if_neg hc1]
  simp only [recvPred, beq_self_eq_true, Bool.true_and]
  cases hbeq : (m'.qid == q) with
  | false => rfl
  | true => exact absurd (beq_iff_eq.mp hbeq) hne

/-- The ended flag of a fresh code-init state, in general form. -/
theorem codeInit_ended_gen {code : Code} {dom : Ctx → Domain} :
    (codeInit code dom none).ref.ended 0 = false := by
  simp only [codeInit, State.empty]

/-- No answer is newest in a fresh code-init state, in general form. -/
theorem newestReceived_codeInit_gen {code : Code} {dom : Ctx → Domain} {q : Nat} :
    newestReceived (codeInit code dom none).ref 0 q = none := by
  simp only [codeInit, newestReceived, State.empty, List.filter_nil, List.getLast?_nil,
    Option.map_none]

/-- An acting choice does not change the newest answer, in general form. -/
theorem newestReceived_actChoice_gen {code : Code} {hw : Hw} {u : CSys} {i : Instr}
    (hi : code.instr (u.ctl 0).pc = some i) (q : Nat) :
    newestReceived (actChoice code hw u 0).2.ref 0 q = newestReceived u.ref 0 q := by
  simp only [newestReceived, actChoice_received_gen hi]

/-- A drawn choice whose draw map is empty is the undrawn choice, in general form. -/
theorem match_map_none_gen {decl : Decl} {ch : Choice} {u : CSys} {d : Nat}
    (h : (randomDraw decl ch.1).map (fun r => r.2.2) = none) :
    (match (randomDraw decl ch.1).map (fun r => r.2.2) with
     | some val => withDraw decl u ch d
     | none => ch) = ch := by
  rw [h]

/-- The view-receive predicate of the waiting choice is false, in general form. -/
theorem recvPred_viewOf_none_gen {decl : Decl} {q : Nat} {u : CSys} :
    recvPred 0 q (viewOf decl (none, u)) = false := by
  simp only [viewOf, recvPred]

/-- The acting count over an appended drawn receive, in general form. -/
theorem actsCount_append_withDraw_recv_gen {decl : Decl} {u : CSys} {m m' : Msg} {d : Nat} {h0 : List Choice}
    (hf1' : (withDraw decl u (recvChoice u 0 m) d).1 = some (.env (.recv 0 m'))) :
    actsCount 0 (h0 ++ [withDraw decl u (recvChoice u 0 m) d]) = actsCount 0 h0 := by
  rw [actsCount_append]
  simp only [hf1', Nat.add_zero]

/-- The ask count over an appended drawn receive, in general form. -/
theorem asksBy_append_withDraw_recv_gen {decl : Decl} {u : CSys} {m m' : Msg} {d : Nat} {h0 : List Choice} {q : Nat}
    (hf1' : (withDraw decl u (recvChoice u 0 m) d).1 = some (.env (.recv 0 m'))) :
    asksBy 0 q (h0 ++ [withDraw decl u (recvChoice u 0 m) d]) = asksBy 0 q h0 := by
  rw [asksBy_append]
  simp only [hf1', CEv.emit, List.countP_cons, List.countP_nil, ↓reduceIte, Nat.add_zero,
    Bool.false_eq_true, if_false]

/-- The view-receive count over an appended drawn receive seen at its question, in general form. -/
theorem recvEvCount_append_withDraw_true_gen {decl : Decl} {u : CSys} {m : Msg} {d : Nat} {h0 : List Choice} {q : Nat}
    (hvp : recvPred 0 q (viewOf decl (withDraw decl u (recvChoice u 0 m) d)) = true) :
    recvEvCount decl 0 q (h0 ++ [withDraw decl u (recvChoice u 0 m) d]) =
      recvEvCount decl 0 q h0 + 1 := by
  rw [recvEvCount_append]
  simp only [hvp, List.filter_cons, List.filter_nil, ↓reduceIte, List.length_cons,
    List.length_nil, Bool.false_eq_true, if_false]

/-- The view-receive count over an appended drawn receive seen at another question, in general form. -/
theorem recvEvCount_append_withDraw_false_gen {decl : Decl} {u : CSys} {m : Msg} {d : Nat} {h0 : List Choice} {q : Nat}
    (hvp : recvPred 0 q (viewOf decl (withDraw decl u (recvChoice u 0 m) d)) = false) :
    recvEvCount decl 0 q (h0 ++ [withDraw decl u (recvChoice u 0 m) d]) =
      recvEvCount decl 0 q h0 := by
  rw [recvEvCount_append]
  simp only [hvp, List.filter_cons, List.filter_nil, ↓reduceIte, List.length_nil,
    Nat.add_zero, Bool.false_eq_true, if_false]

/-- The last state over an appended choice, in general form. -/
theorem lastState_append_singleton_gen {init : CSys} {h0 : List Choice} {c : Choice} :
    lastState init (h0 ++ [c]) = c.2 := by
  simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    Option.map_some, Option.getD_some]

/-- The last state over the empty history, in general form. -/
theorem lastState_nil_gen {init : CSys} :
    lastState init ([] : List Choice) = init := by
  simp only [lastState, List.getLast?_nil, Option.map_none, Option.getD_none]

/-- History facts after a waiting step at `p_priv`: the newest-answer
    component of `priv_hist_facts_step_none_rest`, factored out. -/
theorem priv_hist_facts_step_none_newest {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = 10 + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = 35 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : 14 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : 17 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : 20 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hcond : (lastState (M.init p_priv) h0).ref.started 0 = true ∧ (lastState (M.init p_priv) h0).ref.ended 0 = false)
    (hrecvAt : recvAtPriv a (lastState (M.init p_priv) h0) = none)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) d) :
    (∀ q, newestReceived ((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0]) = 0) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hstarted : u.ref.started 0 = true := priv_started0 hinv
  have hAdv : privAdv hw (M.init p_priv) a h0 =
      actChoice (elaborateText p_priv) hw u 0 :=
    schedAdv_act (code := elaborateText p_priv) (hw := hw) hcond hrecvAt
  have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
      none := by
    rw [hAdv]
    exact randomDraw_actChoice _ _ _ _ _
  have hlast : lastState (M.init p_priv) (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
      (actChoice (elaborateText p_priv) hw u 0).2 := lastState_append_singleton_gen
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
  intro q
  have hnew' : newestReceived (actChoice (elaborateText p_priv) hw u 0).2.ref 0 q =
      newestReceived u.ref 0 q := by
    exact newestReceived_actChoice_gen hi q
  have hvp : recvPred 0 q
      (viewOf (Decl.ofText p_priv) (actChoice (elaborateText p_priv) hw u 0)) = false :=
    actChoice_recvPred_gen
  have hcnt : recvEvCount (Decl.ofText p_priv) 0 q
      (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
      recvEvCount (Decl.ofText p_priv) 0 q h0 := by
    rw [recvEvCount_append]
    simp only [hvp, List.filter_cons, List.filter_nil, List.length_nil,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [hnew', hcnt]
  exact hnewest q


/-- History facts after a waiting step at `p_priv`: the form
    component of `priv_hist_facts_step_none_rest`, factored out. -/
theorem priv_hist_facts_step_none_form {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = 10 + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = 35 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : 14 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : 17 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : 20 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hcond : (lastState (M.init p_priv) h0).ref.started 0 = true ∧ (lastState (M.init p_priv) h0).ref.ended 0 = false)
    (hrecvAt : recvAtPriv a (lastState (M.init p_priv) h0) = none)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) d) :
    (∀ ch ∈ h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0],
      (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m2, r ≠ some (.recv c2 m2)) ∧
      (∀ c2 m2, ch.1 = some (.env (.recv c2 m2)) → c2 = 0)) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hstarted : u.ref.started 0 = true := priv_started0 hinv
  have hAdv : privAdv hw (M.init p_priv) a h0 =
      actChoice (elaborateText p_priv) hw u 0 :=
    schedAdv_act (code := elaborateText p_priv) (hw := hw) hcond hrecvAt
  have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
      none := by
    rw [hAdv]
    exact randomDraw_actChoice _ _ _ _ _
  have hlast : lastState (M.init p_priv) (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
      (actChoice (elaborateText p_priv) hw u 0).2 := lastState_append_singleton_gen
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
  intro ch hch
  simp only [List.mem_append, List.mem_singleton] at hch
  rcases hch with hch | rfl
  · exact hform ch hch
  · refine ⟨?_, ?_⟩
    · intro c1 r' vv' dd' cell' w' rd' heq c2 m hr'
      rw [hf1] at heq
      simp only [Option.some.injEq, CEv.act.injEq] at heq
      obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      rw [hrdef] at hr'
      exact execStepOf_ne_recv_gen hr'
    · intro c2 m heq
      rw [hf1] at heq
      simp only [Option.some.injEq] at heq
      cases heq

/-- History facts after a waiting step at `p_priv`: ask component 0. -/
theorem priv_hist_facts_step_none_ask0 {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = 10 + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = 35 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : 14 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : 17 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : 20 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hcond : (lastState (M.init p_priv) h0).ref.started 0 = true ∧ (lastState (M.init p_priv) h0).ref.ended 0 = false)
    (hrecvAt : recvAtPriv a (lastState (M.init p_priv) h0) = none)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) d) :
    (14 ≤ (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ctl 0).pc →
      1 ≤ asksBy 0 0 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0])) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hstarted : u.ref.started 0 = true := priv_started0 hinv
  have hAdv : privAdv hw (M.init p_priv) a h0 =
      actChoice (elaborateText p_priv) hw u 0 :=
    schedAdv_act (code := elaborateText p_priv) (hw := hw) hcond hrecvAt
  have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
      none := by
    rw [hAdv]
    exact randomDraw_actChoice _ _ _ _ _
  have hlast : lastState (M.init p_priv) (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
      (actChoice (elaborateText p_priv) hw u 0).2 := lastState_append_singleton_gen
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
  intro hle
  by_cases hpc7 : (u.ctl 0).pc = 13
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
      by_cases hpc14 : 14 ≤ (u.ctl 0).pc
      · exact hask0 hpc14
      · rcases hactc.2.2.2.2.2 with h1 | ⟨h1, h2⟩
        · omega
        · exact absurd h1 (by omega)
    omega

/-- History facts after a waiting step at `p_priv`: ask component 1. -/
theorem priv_hist_facts_step_none_ask1 {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = 10 + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = 35 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : 14 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : 17 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : 20 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hcond : (lastState (M.init p_priv) h0).ref.started 0 = true ∧ (lastState (M.init p_priv) h0).ref.ended 0 = false)
    (hrecvAt : recvAtPriv a (lastState (M.init p_priv) h0) = none)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) d) :
    (17 ≤ (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ctl 0).pc →
      1 ≤ asksBy 0 1 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0])) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hstarted : u.ref.started 0 = true := priv_started0 hinv
  have hAdv : privAdv hw (M.init p_priv) a h0 =
      actChoice (elaborateText p_priv) hw u 0 :=
    schedAdv_act (code := elaborateText p_priv) (hw := hw) hcond hrecvAt
  have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
      none := by
    rw [hAdv]
    exact randomDraw_actChoice _ _ _ _ _
  have hlast : lastState (M.init p_priv) (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
      (actChoice (elaborateText p_priv) hw u 0).2 := lastState_append_singleton_gen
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
  intro hle
  by_cases hpc10 : (u.ctl 0).pc = 16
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
      by_cases hpc17 : 17 ≤ (u.ctl 0).pc
      · exact hask1 hpc17
      · rcases hactc.2.2.2.2.2 with h1 | ⟨h1, h2⟩
        · omega
        · exact absurd h1 (by omega)
    omega

/-- History facts after a waiting step at `p_priv`: ask component 2. -/
theorem priv_hist_facts_step_none_ask2 {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = 10 + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = 35 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : 14 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : 17 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : 20 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hcond : (lastState (M.init p_priv) h0).ref.started 0 = true ∧ (lastState (M.init p_priv) h0).ref.ended 0 = false)
    (hrecvAt : recvAtPriv a (lastState (M.init p_priv) h0) = none)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) d) :
    (20 ≤ (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ctl 0).pc →
      1 ≤ asksBy 0 2 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0])) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hstarted : u.ref.started 0 = true := priv_started0 hinv
  have hAdv : privAdv hw (M.init p_priv) a h0 =
      actChoice (elaborateText p_priv) hw u 0 :=
    schedAdv_act (code := elaborateText p_priv) (hw := hw) hcond hrecvAt
  have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
      none := by
    rw [hAdv]
    exact randomDraw_actChoice _ _ _ _ _
  have hlast : lastState (M.init p_priv) (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
      (actChoice (elaborateText p_priv) hw u 0).2 := lastState_append_singleton_gen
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
  intro hle
  by_cases hpc13 : (u.ctl 0).pc = 19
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
      by_cases hpc20 : 20 ≤ (u.ctl 0).pc
      · exact hask2 hpc20
      · rcases hactc.2.2.2.2.2 with h1 | ⟨h1, h2⟩
        · omega
        · exact absurd h1 (by omega)
    omega


/-- History facts after a waiting step at `p_priv`: the `none` branch of
  the step case, factored out. -/

/-- History facts after a waiting step at `p_priv`: the newest, form and
  ask components of `priv_hist_facts_step_none`, factored out. -/
theorem priv_hist_facts_step_none_rest {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = 10 + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = 35 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : 14 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : 17 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : 20 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hcond : (lastState (M.init p_priv) h0).ref.started 0 = true ∧ (lastState (M.init p_priv) h0).ref.ended 0 = false)
    (hrecvAt : recvAtPriv a (lastState (M.init p_priv) h0) = none)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) d) :
    (∀ q, newestReceived ((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0]) = 0) ∧
    (∀ ch ∈ h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0],
      (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m2, r ≠ some (.recv c2 m2)) ∧
      (∀ c2 m2, ch.1 = some (.env (.recv c2 m2)) → c2 = 0)) ∧
    (14 ≤ (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ctl 0).pc →
      1 ≤ asksBy 0 0 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0])) ∧
    (17 ≤ (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ctl 0).pc →
      1 ≤ asksBy 0 1 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0])) ∧
    (20 ≤ (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ctl 0).pc →
      1 ≤ asksBy 0 2 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0])) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hstarted : u.ref.started 0 = true := priv_started0 hinv
  have hAdv : privAdv hw (M.init p_priv) a h0 =
      actChoice (elaborateText p_priv) hw u 0 :=
    schedAdv_act (code := elaborateText p_priv) (hw := hw) hcond hrecvAt
  have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
      none := by
    rw [hAdv]
    exact randomDraw_actChoice _ _ _ _ _
  have hlast : lastState (M.init p_priv) (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
      (actChoice (elaborateText p_priv) hw u 0).2 := lastState_append_singleton_gen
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact priv_hist_facts_step_none_newest hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd
  · exact priv_hist_facts_step_none_form hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd
  · exact priv_hist_facts_step_none_ask0 hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd
  · exact priv_hist_facts_step_none_ask1 hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd
  · exact priv_hist_facts_step_none_ask2 hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd

theorem priv_hist_facts_step_none {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = 10 + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = 35 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : 14 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : 17 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : 20 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hcond : (lastState (M.init p_priv) h0).ref.started 0 = true ∧ (lastState (M.init p_priv) h0).ref.ended 0 = false)
    (hrecvAt : recvAtPriv a (lastState (M.init p_priv) h0) = none)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) d) :
    InvPriv (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) ∧
    ((((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc =
        10 + actsCount 0 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]) ∧
        (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc = 35 ∧
        (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ref.ended 0 = true ∧
        actsCount 0 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]) = 26)) ∧
    (∀ q, newestReceived (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]) = 0) ∧
    (∀ ch ∈ h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0],
      (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m2, r ≠ some (.recv c2 m2)) ∧
      (∀ c2 m2, ch.1 = some (.env (.recv c2 m2)) → c2 = 0)) ∧
    (14 ≤ ((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc →
      1 ≤ asksBy 0 0 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) ∧
    (17 ≤ ((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc →
      1 ≤ asksBy 0 1 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) ∧
    (20 ≤ ((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc →
      1 ≤ asksBy 0 2 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hstarted : u.ref.started 0 = true := priv_started0 hinv
  have hAdv : privAdv hw (M.init p_priv) a h0 =
      actChoice (elaborateText p_priv) hw u 0 :=
    schedAdv_act (code := elaborateText p_priv) (hw := hw) hcond hrecvAt
  have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
      none := by
    rw [hAdv]
    exact randomDraw_actChoice _ _ _ _ _
  rw [match_map_none_gen (show ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) = none from by
    rw [hrnd]
    simp only [Option.map_none])]
  rw [hAdv]
  have hlast : lastState (M.init p_priv) (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
      (actChoice (elaborateText p_priv) hw u 0).2 := lastState_append_singleton_gen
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
  refine ⟨hinv', ?_, priv_hist_facts_step_none_rest hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd⟩
  · rcases hpcEnd with ⟨hpcu, hendu⟩ | ⟨hpcu, hendu, -⟩
    · by_cases his : i = .stop
      · have hpc29 : (u.ctl 0).pc = 35 := priv_pc_eq_29_of_stop hi his
        refine Or.inr ⟨?_, ?_, ?_⟩
        · rcases hactc.2.2.2.2.2 with h1 | ⟨-, h1⟩
          · have hle := priv_pc_le_29 hinv'
            omega
          · exact h1
        · exact priv_actChoice_ended_stop hi his
        · omega
      · have hpcne : (u.ctl 0).pc ≠ 35 := by
          intro hpc29
          exact his (priv_stop_of_pc29 hi hpc29)
        refine Or.inl ⟨?_, ?_⟩
        · rcases hactc.2.2.2.2.2 with h1 | ⟨h1, -⟩
          · omega
          · exact absurd h1 hpcne
        · rw [priv_actChoice_ended_ne hi his, hendu]
    · rw [hcond.2] at hendu
      cases hendu
/-- One reached-history step at `p_priv`: the step case of the
    `priv_hist_facts` induction, factored out. -/
theorem priv_hist_facts_step {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = 10 + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = 35 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : 14 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : 17 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : 20 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) d) :
    InvPriv (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) ∧
    ((((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc =
        10 + actsCount 0 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]) ∧
        (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc = 35 ∧
        (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ref.ended 0 = true ∧
        actsCount 0 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]) = 26)) ∧
    (∀ q, newestReceived (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]) = 0) ∧
    (∀ ch ∈ (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]),
      (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m2, r ≠ some (.recv c2 m2)) ∧
      (∀ c2 m2, ch.1 = some (.env (.recv c2 m2)) → c2 = 0)) ∧
    (14 ≤ ((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc →
      1 ≤ asksBy 0 0 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) ∧
    (17 ≤ ((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc →
      1 ≤ asksBy 0 1 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) ∧
    (20 ≤ ((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc →
      1 ≤ asksBy 0 2 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hstarted : u.ref.started 0 = true := priv_started0 hinv
  by_cases hcond : u.ref.started 0 = true ∧ u.ref.ended 0 = false
  · cases hrecvAt : recvAtPriv a u with
    | none =>
      exact priv_hist_facts_step_none hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd
    | some m =>
      have hAdv : privAdv hw (M.init p_priv) a h0 = recvChoice u 0 m :=
        schedAdv_recv (code := elaborateText p_priv) (hw := hw) (m := m) hcond hrecvAt
      rw [hAdv] at hd
      have hrecvFacts := priv_recv_facts hf hc ha hinv hstarted hrecvAt hd
      obtain ⟨hstep, hinv', hex', hnewOther, hended', hpc'⟩ := hrecvFacts
      obtain ⟨m', hf1', hqid', hnew'⟩ := hex'
      have hacts' : actsCount 0 (h0 ++
          [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) = actsCount 0 h0 :=
        actsCount_append_withDraw_recv_gen hf1'
      have hasks' : ∀ q, asksBy 0 q (h0 ++
          [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) = asksBy 0 q h0 :=
        fun q => asksBy_append_withDraw_recv_gen hf1'
      set rd := randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 with hrddef
      cases hrnd : rd with
      | none =>
        simp only [Option.map_none]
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
        have hlast : lastState (M.init p_priv) (h0 ++ [recvChoice u 0 m]) = (recvChoice u 0 m).2 := lastState_append_singleton_gen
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
              · exact recvPred_viewOf_recvChoice_true_pos_gen hc1
              · exact recvPred_viewOf_recvChoice_true_neg_gen hc1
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
              · exact recvPred_viewOf_recvChoice_false_pos_gen hc1 hne
              · exact recvPred_viewOf_recvChoice_false_neg_gen hc1 hne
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
        simp only [Option.map_some]
        rw [hAdv]
        have hlast : lastState (M.init p_priv) (h0 ++ [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) =
      (withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d).2 := lastState_append_singleton_gen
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
              by_cases hc1 : (Decl.ofText p_priv).random m'.qid ≠ [] ∨
                  ((Decl.ofText p_priv).privacy m'.qid).isSome = true
              · rw [← hqid']; exact recvPred_viewOf_withDraw_true_pos_gen (m' := m') hf1' hc1
              · rw [← hqid']; exact recvPred_viewOf_withDraw_true_neg_gen (m' := m') hf1' hc1
            have hcnt : recvEvCount (Decl.ofText p_priv) 0 m.qid
                (h0 ++ [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) =
                recvEvCount (Decl.ofText p_priv) 0 m.qid h0 + 1 :=
              recvEvCount_append_withDraw_true_gen hvp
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
              by_cases hc1 : (Decl.ofText p_priv).random m'.qid ≠ [] ∨
                  ((Decl.ofText p_priv).privacy m'.qid).isSome = true
              · exact recvPred_viewOf_withDraw_false_pos_gen hf1' hc1 (by omega)
              · exact recvPred_viewOf_withDraw_false_neg_gen hf1' hc1 (by omega)
            have hcnt : recvEvCount (Decl.ofText p_priv) 0 q
                (h0 ++ [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) =
                recvEvCount (Decl.ofText p_priv) 0 q h0 :=
              recvEvCount_append_withDraw_false_gen hvp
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
    rw [match_map_none_gen (show ((randomDraw (Decl.ofText p_priv)
        (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) = none from by
      rw [hrnd]
      simp only [Option.map_none])]
    rw [hAdv]
    have hlast : lastState (M.init p_priv) (h0 ++ [(none, u)]) = u := lastState_append_singleton_gen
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
        simp only [recvPred_viewOf_none_gen, List.filter_cons, List.filter_nil, ↓reduceIte,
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




/-- History facts at `p_priv` under the privacy adversary: the invariant, the
    address and ended flag by the acting count, the newest answers by the
    view-receive counts, the form of the choices, and the asks made. -/
theorem priv_hist_facts {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h : List Choice}
    (hr : Reached (Decl.ofText p_priv) (M.init p_priv) (privAdv hw (M.init p_priv) a) h) :
    InvPriv (lastState (M.init p_priv) h) ∧
    ((((lastState (M.init p_priv) h).ctl 0).pc = 10 + actsCount 0 h ∧
        (lastState (M.init p_priv) h).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h).ctl 0).pc = 35 ∧
        (lastState (M.init p_priv) h).ref.ended 0 = true ∧ actsCount 0 h = 26)) ∧
    (∀ q, newestReceived (lastState (M.init p_priv) h).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h = 0) ∧
    (∀ ch ∈ h, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0)) ∧
    (14 ≤ ((lastState (M.init p_priv) h).ctl 0).pc → 1 ≤ asksBy 0 0 h) ∧
    (17 ≤ ((lastState (M.init p_priv) h).ctl 0).pc → 1 ≤ asksBy 0 1 h) ∧
    (20 ≤ ((lastState (M.init p_priv) h).ctl 0).pc → 1 ≤ asksBy 0 2 h) := by
  induction hr with
  | nil =>
    have hpc0 : ((M.init p_priv).ctl 0).pc = 10 := priv_pc_init hE
    have hpc0' : ((lastState (M.init p_priv) ([] : List Choice)).ctl 0).pc = 10 := hpc0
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
      exact codeInit_ended_gen
    have hnew0 : ∀ q, newestReceived (M.init p_priv).ref 0 q = none := by
      intro q
      rw [hinit]
      exact newestReceived_codeInit_gen
    refine ⟨invPriv_init hE, Or.inl ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lastState_nil_gen]; simp only [actsCount, List.filter_nil, List.length_nil]
      omega
    · rw [lastState_nil_gen]
      exact hend0
    · intro q
      rw [lastState_nil_gen]; simp only [recvEvCount, List.map_nil, List.filter_nil, List.length_nil]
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
    exact priv_hist_facts_step hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hd

end Gabbro.Core.Goal.M1
