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
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + 25 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : pPrivD.length + 4 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : pPrivD.length + 7 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : pPrivD.length + 10 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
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
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + 25 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : pPrivD.length + 4 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : pPrivD.length + 7 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : pPrivD.length + 10 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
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

end Gabbro.Core.Goal.M1
