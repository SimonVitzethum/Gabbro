module

public import Core.Trusted.Runs.CodeTransient

/-
  A speculation barrier behind a revealed comparison. A transient run may start at the comparison and compute the real
  result before it is told; with the barrier (row 10) and speculation that follows the code (rows 12 and 15) the run
  ends at the fence, so no transient branch depends on the result.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {hw : Hw} {s : State} {c : Ctx} {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)}
  {n w w' ds : Nat} {l : Ctl} {sc : List TChoice}

/-- A transient run that stands at a fence executes nothing more under rows 10, 12 and 15. -/
theorem Transient.stops_at_fence {o : Order} (h10 : hw.specBarrier = true) (hfollow : hw.specFollowsCode = true)
    (hrsb : hw.rsbSafe = true) (hbhi : hw.bhiSafe = true) (hbuf : hw.bufferSampling = false)
    (hdiv : hw.divStaleSafe = true) (hf : code.instr l.pc = some (.fence o))
    (h : Transient code hw s c tl done fw n l w w' ds sc) : n = 0 ∧ w' = w ∧ ds = 0 := by
  cases h <;> first
    | exact ⟨rfl, rfl, rfl⟩
    | (exfalso; simp_all only [Option.some.injEq, reduceCtorEq, Instr.transient, Instr.passable, Bool.not_true,
        Bool.false_eq_true, false_and, and_false, false_or, or_false, exists_false, forall_const, and_self, imp_false,
        not_true_eq_false, ne_eq, not_false_eq_true])

/-- From a revealed comparison with a fence behind it a transient run executes at most the comparison. -/
theorem Transient.at_most_comparison {o : Order} {r a b : Reg} (h10 : hw.specBarrier = true)
    (hfollow : hw.specFollowsCode = true) (hrsb : hw.rsbSafe = true) (hbhi : hw.bhiSafe = true)
    (hbuf : hw.bufferSampling = false) (hdiv : hw.divStaleSafe = true) (hc : code.instr l.pc = some (.ctEq r a b))
    (hf : code.instr (l.pc + 1) = some (.fence o)) (h : Transient code hw s c tl done fw n l w w' ds sc) : n ≤ 1 := by
  cases h with
  | stop => exact Nat.zero_le _
  | squash => exact Nat.zero_le _
  | step hi ht hp hcl hsp hex hrest =>
    rw [hc] at hi
    cases hi
    cases hex
    exact Nat.succ_le_succ (Nat.le_of_eq (hrest.stops_at_fence h10 hfollow hrsb hbhi hbuf hdiv hf).1)
  | redirect pc' hr hrest =>
    rcases hr ⟨hfollow, hrsb, hbhi⟩ with ⟨_, _, hi, _⟩ | ⟨_, hi, _⟩ <;> (rw [hc] at hi; cases hi)
  | pass hi hp hrest =>
    rw [hc] at hi
    cases hi
    rcases hp with hp | ⟨_, hp⟩ <;> cases hp
  | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]

/-- Whatever a revealed comparison is compared with, both results occur: the word an answer brought decides. -/
theorem both_told {c : Ctx} {d v : Nat} {r a b : Reg} (hr : hw.reveals c ≠ 0)
    (hne : (l.cap b).loc ≠ (l.cap a).loc) (hv : v ≤ 1) : ∃ x l',
      Exec hw { s with word := upd s.word (l.cap a).loc x } c l d tl (.ctEq r a b)
        (some (.ctEq c (l.cap a) (l.cap b) d (some v))) l' := by
  have h : ∀ x, v = (if upd s.word (l.cap a).loc x (l.cap a).loc = upd s.word (l.cap a).loc x (l.cap b).loc
      then 1 else 0) → ∃ l', Exec hw { s with word := upd s.word (l.cap a).loc x } c l d tl (.ctEq r a b)
        (some (.ctEq c (l.cap a) (l.cap b) d (some v))) l' := fun x hx => by
    have h := Exec.ctEq (hw := hw) (s := { s with word := upd s.word (l.cap a).loc x }) (c := c) (l := l) (d := d)
      (tl := tl) r a b v hv (fun _ => hx)
    rw [if_neg hr] at h
    exact ⟨_, h⟩
  by_cases h1 : v = 1
  · exact ⟨s.word (l.cap b).loc, h _ (by rw [upd, upd, if_pos rfl, if_neg hne, if_pos rfl]; exact h1)⟩
  · refine ⟨s.word (l.cap b).loc + 1, h _ ?_⟩
    rw [upd, upd, if_pos rfl, if_neg hne, if_neg (Nat.succ_ne_self _)]
    omega

end Gabbro.Core.Ref
