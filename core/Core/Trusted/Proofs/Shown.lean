module

public import Core.Trusted.Code

/-
  What a take shows on A (`shownAnswer`): nothing at an open question, else the newest answer received.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {s t : State} {c : Ctx} {q : Nat} {m : Msg}

theorem shown_open (h : openAsk s c q) : shownAnswer s c q = none := if_pos h

theorem shown_closed (h : ¬ openAsk s c q) : shownAnswer s c q = newestReceived s c q := if_neg h

/-- What a take shows is the newest answer received. -/
theorem newest_of_shown (h : shownAnswer s c q = some m) : ¬ openAsk s c q ∧ newestReceived s c q = some m := by
  by_cases ho : openAsk s c q
  · rw [shown_open ho] at h
    cases h
  · exact ⟨ho, (shown_closed ho).symm.trans h⟩

/-- A take shows nothing exactly at an open question or where no answer arrived. -/
theorem shown_none_iff : shownAnswer s c q = none ↔ openAsk s c q ∨ newestReceived s c q = none := by
  by_cases ho : openAsk s c q
  · exact iff_of_true (shown_open ho) (.inl ho)
  · rw [shown_closed ho]
    exact (or_iff_right ho).symm

/-- Where no answer arrived a take shows nothing, whether its question is open or not. -/
theorem shown_missing (h : newestReceived s c q = none) : shownAnswer s c q = newestReceived s c q :=
  (shown_none_iff.mpr (.inr h)).trans h.symm

theorem shown_congr (h1 : t.received = s.received) (h2 : t.askedBy = s.askedBy) :
    shownAnswer t c q = shownAnswer s c q := by
  unfold shownAnswer openAsk newestReceived
  rw [h1, h2]

/-- A question never asked shows what arrived. -/
theorem shown_unasked (h : (c, q) ∉ s.askedBy) : shownAnswer s c q = newestReceived s c q :=
  shown_closed fun ho => by
    rw [openAsk, List.count_eq_zero_of_not_mem h] at ho
    exact Nat.not_lt_zero _ ho

/-- After an ask, a take shows nothing exactly while the question is open. -/
theorem shown_none_of_asked (h : (c, q) ∈ s.askedBy) : shownAnswer s c q = none ↔ openAsk s c q := by
  refine shown_none_iff.trans (or_iff_left_of_imp fun hn => Classical.byContradiction fun ho => ?_)
  have h1 := Nat.lt_of_lt_of_le (List.count_pos_iff.mpr h) (Nat.le_of_not_lt ho)
  obtain ⟨p, h2, h3⟩ := List.countP_pos_iff.mp h1
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h3
  rw [newestReceived, Option.map_eq_none_iff, List.getLast?_eq_none_iff] at hn
  exact List.not_mem_nil (hn ▸ List.mem_filter.mpr ⟨h2, decide_eq_true h3⟩)

/-- A take whose shown answer is known. -/
theorem Exec.takes {hw : Hw} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} (r i : Reg) {v : Option Msg}
    (h : shownAnswer s c (l.reg i) = v) :
    Exec hw s c l d tl (.take r i) none { l with
      msg := upd l.msg r v,
      msgLab := upd l.msgLab r (joinLabel (l.lab i) l.ctlLab),
      taken := upd l.taken r s.received.length,
      pc := l.pc + 1 } := by
  subst h
  exact .take r i

end Gabbro.Core.Ref
