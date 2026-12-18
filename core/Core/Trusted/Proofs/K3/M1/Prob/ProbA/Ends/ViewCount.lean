module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Ends.EndsProb353

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  View-determined counts: the acting count and the received-answer counts
  of a history are read off its adversary view, and (along histories whose
  acting steps are program steps, never receives) the received counts are
  the history's own receive counts. Also: an acting choice never is a
  receive and never allocates or glitches.
-/

/-- The view of a step acts at the same context as the step. -/
theorem actOf_viewOf {decl : Decl} {ch : Choice} :
    actOf (viewOf decl ch) = actOf ch.1 := by
  obtain ⟨e, s⟩ := ch
  cases e with
  | none => rfl
  | some ev =>
    cases ev with
    | act c r vv d cell w rd =>
      cases r with
      | none => rfl
      | some st => cases st <;> rfl
    | env r =>
      cases r with
      | recv c m =>
        by_cases hcond : decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome <;>
          simp only [viewOf, actOf, hcond, ↓reduceIte]
      | _ => simp only [viewOf, actOf]
    | spec c pc n cell w sc ds => rfl
    | glitch c pc r v cap => rfl
    | noise cell w => rfl

theorem actsCount_eq_filter_view {decl : Decl} {c : Ctx} {h : List Choice} :
    actsCount c h =
      ((h.map (viewOf decl)).filter (fun e => match e with
        | some (.act c' ..) => decide (c' = c)
        | _ => false)).length := by
  have hview : ∀ ch : Choice, (match viewOf decl ch with
        | some (.act c' ..) => decide (c' = c)
        | _ => false) =
      (match ch.1 with
        | some (.act c' ..) => decide (c' = c)
        | _ => false) := by
    intro ch
    cases h1 : ch.1 with
    | none => simp only [viewOf, h1]
    | some ev =>
      cases ev with
      | act c' r vv d cell w rd =>
        cases r with
        | none => simp only [viewOf, h1]
        | some st => cases st <;> simp only [viewOf, h1]
      | env r =>
        cases r with
        | recv c2 m =>
          by_cases hcond : decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome <;>
            simp only [viewOf, h1, hcond, ↓reduceIte]
        | _ => simp only [viewOf, h1]
      | spec c' pc n cell w sc ds => simp only [viewOf, h1]
      | glitch c' pc r v cap => simp only [viewOf, h1]
      | noise cell w => simp only [viewOf, h1]
  calc actsCount c h = h.countP (fun ch => match ch.1 with
          | some (.act c' ..) => decide (c' = c)
          | _ => false) := by
        simp only [actsCount, List.countP_eq_length_filter]
        rfl
    _ = (h.map (viewOf decl)).countP (fun e => match e with
          | some (.act c' ..) => decide (c' = c)
          | _ => false) := by
        rw [List.countP_map]
        exact List.countP_congr (fun ch _ => by rw [Function.comp_apply, hview ch])
    _ = ((h.map (viewOf decl)).filter (fun e => match e with
          | some (.act c' ..) => decide (c' = c)
          | _ => false)).length := List.countP_eq_length_filter

/-- The receive predicate on viewed steps. -/
def recvPred (c q : Nat) (e : Option CEv) : Bool :=
  match e with
  | some (.env (.recv c' m)) => c' == c && m.qid == q
  | _ => false

/-- The view-count of receives of question `q` at context `c`. -/
def recvEvCount (decl : Decl) (c q : Nat) (h : List Choice) : Nat :=
  ((h.map (viewOf decl)).filter (recvPred c q)).length

/-- An acting choice never is a receive step. -/
theorem actChoice_ne_recv {code : Code} {hw : Hw} {u : CSys} {c : Ctx}
    {c2 : Ctx} {m : Msg} {vv : Bool} {dd cell w : Nat} {rd : Bool} :
    (actChoice code hw u c).1 ≠ some (.act c2 (some (.recv c2 m)) vv dd cell w rd) := by
  intro hcon
  cases hi : code.instr (u.ctl c).pc with
  | none =>
    simp only [actChoice, hi] at hcon
    cases hcon
  | some i =>
    cases i <;> simp only [actChoice, hi, execStepOf, Option.some.injEq, CEv.act.injEq] at hcon <;>
      obtain ⟨-, hstepEq, -⟩ := hcon <;> cases hstepEq

/-- An acting choice never allocates. -/
theorem allocBase_actChoice {code : Code} {hw : Hw} {u : CSys} {c : Ctx} :
    allocBase (actChoice code hw u c).1 = none := by
  cases hi : code.instr (u.ctl c).pc with
  | none => simp only [actChoice, hi, allocBase]
  | some i => cases i <;> simp only [actChoice, hi, execStepOf, allocBase]

/-- An acting choice never glitches. -/
theorem glitchOf_actChoice {code : Code} {hw : Hw} {u : CSys} {c : Ctx} :
    glitchOf (actChoice code hw u c).1 = none := by
  cases hi : code.instr (u.ctl c).pc with
  | none => simp only [actChoice, hi, glitchOf]
  | some i => cases i <;> simp only [actChoice, hi, execStepOf, glitchOf]

/-- Along histories whose acting steps never are receives and whose
    receives are at context `c`, the received count and the answer count
    to question `q` are the view receive count. -/
theorem recvsBy_eq_recvEvCount {decl : Decl} {c q : Nat} {h : List Choice}
    (hform : ∀ ch ∈ h,
      (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = c)) :
    recvsBy c q h = recvEvCount decl c q h ∧ answersTo q h = recvsBy c q h := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons ch t ih =>
    have htail := ih (fun ch' hch' => hform ch' (List.mem_cons_of_mem _ hch'))
    have hch := hform ch List.mem_cons_self
    have hrecCh : ((CEv.emit ch.1).countP (fun st => match st with
        | .recv c' m => c' == c && m.qid == q
        | _ => false)) =
        (([viewOf decl ch].filter (recvPred c q)).length) ∧
        (([ch].filter (fun ch => match ch.1 with
          | some (.env (.recv _ m)) => decide (m.qid = q)
          | _ => false)).length =
          ((CEv.emit ch.1).countP (fun st => match st with
            | .recv c' m => c' == c && m.qid == q
            | _ => false))) := by
      cases h1 : ch.1 with
      | none =>
        refine ⟨?_, ?_⟩
        · simp only [recvPred, h1, CEv.emit, viewOf, List.countP_nil, List.filter_cons,
            List.filter_nil, List.length_nil, ↓reduceIte, Bool.false_eq_true, if_false,
            eq_self_iff_true]
        · simp only [recvPred, h1, CEv.emit, List.countP_nil, List.filter_cons,
            List.filter_nil, List.length_nil, ↓reduceIte, Bool.false_eq_true, if_false,
            eq_self_iff_true]
      | some ev =>
        cases ev with
        | act c1 r vv dd cell w rd =>
          have hr : ∀ c2 m, r ≠ some (.recv c2 m) := hch.1 c1 r vv dd cell w rd h1
          cases r with
          | none =>
            simp only [recvPred, h1, CEv.emit, Option.toList_none, viewOf, List.countP_cons,
              List.countP_nil, List.filter_cons, List.filter_nil, List.length_nil,
              List.length_cons, ↓reduceIte, Bool.false_eq_true, add_zero, List.nil_append,
              eq_self_iff_true, and_self_iff]
          | some st =>
            have hst : ∀ c2 m, st ≠ .recv c2 m := by
              intro c2 m hst2
              exact hr c2 m (by rw [hst2])
            by_cases hrecv : ∃ c2 m, st = .recv c2 m
            · obtain ⟨c2, m, rfl⟩ := hrecv
              exact absurd rfl (hst c2 m)
            · cases st with
              | recv c2 m => exact absurd ⟨c2, m, rfl⟩ hrecv
              | _ =>
                simp only [recvPred, h1, CEv.emit, Option.toList_some, Option.map_some, viewOf, List.countP_cons,
                  List.countP_nil, List.filter_cons, List.filter_nil, List.length_nil,
                  List.length_cons, ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append,
                  List.nil_append] <;> exact ⟨trivial, trivial⟩
        | env r =>
          cases r with
          | recv c2 m =>
            have hc2 : c2 = c := hch.2 c2 m h1
            subst hc2
            by_cases hcond : decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome
            · by_cases hq : m.qid = q
              · simp only [recvPred, h1, CEv.emit, viewOf, List.countP_cons, List.countP_nil,
                  List.filter_cons, List.length_cons, List.length_nil]
                rw [if_pos hcond]
                simp only [recvPred, hq, beq_self_eq_true, decide_eq_true_eq, ↓reduceIte,
                  eq_self_iff_true, if_true] <;> try simp only [recvPred, List.length_cons, List.length_nil] <;> exact ⟨rfl, rfl⟩
              · simp only [recvPred, h1, CEv.emit, viewOf, List.countP_cons, List.countP_nil,
                  List.filter_cons, List.length_cons, List.length_nil]
                rw [if_pos hcond]
                simp only [recvPred, hq, beq_self_eq_true, decide_eq_false_iff_not, not_false_eq_true,
                  ↓reduceIte, List.length_nil]
                rw [if_neg (show ¬ ((true && m.qid == q) = true) from
                    fun h => hq (beq_iff_eq.mp ((Bool.and_eq_true (a := true) (b := m.qid == q) ▸ h).2))),
                  if_neg (show ¬ ((true && m.qid == q) = true) from
                    fun h => hq (beq_iff_eq.mp ((Bool.and_eq_true (a := true) (b := m.qid == q) ▸ h).2))),
                  if_neg (show ¬ (decide False = true) from fun h => by cases h)]
                simp only [recvPred, List.filter_nil, List.length_nil, zero_add, eq_self_iff_true] <;>
                  exact ⟨trivial, trivial⟩
            · by_cases hq : m.qid = q
              · simp only [recvPred, h1, CEv.emit, viewOf, List.countP_cons, List.countP_nil,
                  List.filter_cons, List.length_cons, List.length_nil]
                rw [if_neg hcond]
                simp only [recvPred, hq, beq_self_eq_true, decide_eq_true_eq, ↓reduceIte,
                  eq_self_iff_true, if_true] <;> try simp only [recvPred, List.length_cons, List.length_nil] <;> exact ⟨rfl, rfl⟩
              · simp only [recvPred, h1, CEv.emit, viewOf, List.countP_cons, List.countP_nil,
                  List.filter_cons, List.length_cons, List.length_nil]
                rw [if_neg hcond]
                simp only [recvPred, hq, beq_self_eq_true, decide_eq_false_iff_not, not_false_eq_true,
                  ↓reduceIte, List.length_nil]
                rw [if_neg (show ¬ ((true && m.qid == q) = true) from
                    fun h => hq (beq_iff_eq.mp ((Bool.and_eq_true (a := true) (b := m.qid == q) ▸ h).2))),
                  if_neg (show ¬ ((true && m.qid == q) = true) from
                    fun h => hq (beq_iff_eq.mp ((Bool.and_eq_true (a := true) (b := m.qid == q) ▸ h).2))),
                  if_neg (show ¬ (decide False = true) from fun h => by cases h)]
                simp only [recvPred, List.filter_nil, List.length_nil, zero_add, eq_self_iff_true] <;>
                  exact ⟨trivial, trivial⟩
          | _ =>
            simp only [recvPred, h1, CEv.emit, viewOf, List.countP_cons, List.countP_nil,
              List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
              ↓reduceIte, Bool.false_eq_true, add_zero] <;> exact ⟨trivial, trivial⟩
        | spec c1 pc n cell w sc ds =>
            simp only [recvPred, h1, CEv.emit, viewOf, List.countP_cons, List.countP_nil,
              List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
              ↓reduceIte, Bool.false_eq_true, add_zero] <;> exact ⟨trivial, trivial⟩
        | glitch c1 pc r0 v cap =>
            simp only [recvPred, h1, CEv.emit, viewOf, List.countP_cons, List.countP_nil,
              List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
              ↓reduceIte, Bool.false_eq_true, add_zero] <;> exact ⟨trivial, trivial⟩
        | noise cell w =>
            simp only [recvPred, h1, CEv.emit, viewOf, List.countP_cons, List.countP_nil,
              List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
              ↓reduceIte, Bool.false_eq_true, add_zero] <;> exact ⟨trivial, trivial⟩
    obtain ⟨hrec1, hrec2⟩ := hrecCh
    constructor
    · have hrecCons : recvsBy c q (ch :: t) =
          ((CEv.emit ch.1).countP (fun st => match st with
            | .recv c' m => c' == c && m.qid == q
            | _ => false)) + recvsBy c q t := by
        simp only [recvPred, recvsBy, List.flatMap_cons, List.countP_append]
        rfl
      calc recvsBy c q (ch :: t) =
            ((CEv.emit ch.1).countP (fun st => match st with
              | .recv c' m => c' == c && m.qid == q
              | _ => false)) + recvsBy c q t := hrecCons
        _ = ((List.filter (recvPred c q) [viewOf decl ch]).length) + recvEvCount decl c q t := by
            rw [hrec1, htail.1]
        _ = recvEvCount decl c q (ch :: t) := by
            simp only [recvEvCount, ← List.countP_eq_length_filter, List.map_cons]
            by_cases hp : recvPred c q (viewOf decl ch) = true
            · simp only [List.countP_cons_of_pos hp, List.countP_nil, zero_add]
              exact Nat.add_comm 1 _
            · simp only [List.countP_cons_of_neg hp, List.countP_nil, zero_add, eq_self_iff_true]
    · have h2 : answersTo q (ch :: t) =
          ((CEv.emit ch.1).countP (fun st => match st with
            | .recv c' m => c' == c && m.qid == q
            | _ => false)) + answersTo q t := by
        cases h1 : ch.1 with
        | none =>
          simp only [answersTo, h1, CEv.emit, List.countP_nil, List.filter_cons,
            ↓reduceIte, add_zero]
          rw [if_neg (show ¬ ((false : Bool) = true) from fun h => by cases h)]
          simp only [zero_add, eq_self_iff_true]
        | some ev =>
          cases ev with
          | act c1 r vv dd cell w rd =>
            have hr : ∀ c2 m, r ≠ some (.recv c2 m) := hch.1 c1 r vv dd cell w rd h1
            cases r with
            | none =>
              simp only [h1, CEv.emit, answersTo, Option.toList_none, List.countP_cons,
                List.countP_nil, List.filter_cons, ↓reduceIte, Bool.false_eq_true, add_zero,
                List.nil_append, eq_self_iff_true, and_self_iff, zero_add]
            | some st =>
              have hst : ∀ c2 m, st ≠ .recv c2 m := by
                intro c2 m hst2
                exact hr c2 m (by rw [hst2])
              by_cases hrecv : ∃ c2 m, st = .recv c2 m
              · obtain ⟨c2, m, rfl⟩ := hrecv
                exact absurd rfl (hst c2 m)
              · cases st with
                | recv c2 m => exact absurd ⟨c2, m, rfl⟩ hrecv
                | _ =>
                  simp only [h1, CEv.emit, answersTo, Option.toList_some, List.countP_cons,
                    List.countP_nil, List.filter_cons, ↓reduceIte, Bool.false_eq_true, add_zero,
                    beq_self_eq_true, List.cons_append, List.nil_append, zero_add,
                    eq_self_iff_true]
          | env r =>
            cases r
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · rename_i c2 m
              have hc2 : c2 = c := hch.2 c2 m h1
              subst hc2
              by_cases hq : m.qid = q <;>
                simp only [h1, CEv.emit, answersTo, hq, List.countP_cons, List.countP_nil,
                  List.filter_cons, decide_eq_true_eq, List.length_cons, List.length_nil,
                  beq_self_eq_true, beq_iff_eq, Bool.and_eq_true, eq_self_iff_true, and_self_iff, ↓reduceIte, if_true, if_false,
                  Bool.false_eq_true, not_false_eq_true] <;>
                simp only [Bool.true_and, beq_self_eq_true, eq_self_iff_true, if_true,
                  zero_add] <;> first | exact Nat.add_comm _ _ | exact rfl | (rw [if_neg (show ¬ (True ∧ False) from fun h => False.elim h.2)]; simp only [zero_add, eq_self_iff_true])
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
            · simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
                List.filter_cons, List.filter_nil, List.length_nil, List.length_cons,
                ↓reduceIte, Bool.false_eq_true, add_zero, List.cons_append, List.nil_append,
                zero_add, eq_self_iff_true]
          | spec c1 pc n cell w sc ds =>
            simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
              List.filter_cons, ↓reduceIte, Bool.false_eq_true, add_zero, eq_self_iff_true,
              zero_add]
          | glitch c1 pc r0 v cap =>
            simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
              List.filter_cons, ↓reduceIte, Bool.false_eq_true, add_zero, eq_self_iff_true,
              zero_add]
          | noise cell w =>
            simp only [h1, CEv.emit, answersTo, List.countP_cons, List.countP_nil,
              List.filter_cons, ↓reduceIte, Bool.false_eq_true, add_zero, eq_self_iff_true,
              zero_add]
      rw [h2, htail.2]
      simp only [recvsBy, List.flatMap_cons, List.countP_append]
      rfl


end Gabbro.Core.Goal.M1
