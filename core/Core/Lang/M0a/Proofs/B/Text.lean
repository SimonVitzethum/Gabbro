module

public import Core.Lang.M0a.Proofs.B.Loop
public import Core.Lang.M0a.Proofs.Keep.Program

/-
  What holds at every line a run of an accepted text comes to, whatever its registers were at the start.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The registers of a new start: any words, and no array. -/
structure Regs.New (R : Regs) : Prop where
  words : R.Words
  bare : ∀ a, R.arr a = none

theorem Regs.new_zero : Regs.zero.New := ⟨fit_zero.words, fun _ => rfl⟩

variable {p : Prog} {R S : Regs} {tr : List Exchange} {a : Atom}

theorem Regs.New.fit (h : R.New) : Fit [] 0 [] R := ⟨.nil, h.words, fun _ h => (by cases h), .nil⟩

theorem Regs.New.own (h : R.New) : Own [] [] R := fun a ws ha => by
  rw [h.bare a] at ha
  cases ha

/-- From any new registers the lines of the body do the exchanges of the source. -/
theorem Prog.Ok.linesNew (hp : p.Ok) (hR : R.New) :
    Both (p.Runs p.number) (Lines R p.lowBody.1) (After [] 0 R) :=
  keeps_body hp.number_lt p.body [] 0 [] R hR.fit hp.sound

/-- The lines of an accepted text: no line breaks a guarantee, and the arrays have their owners. -/
theorem Prog.Ok.fineNew (hp : p.Ok) (hR : R.New) : Fine (InHand p.decls.memory) (fun _ => False) R p.code := by
  obtain ⟨_, ways, h1, h2⟩ := hp.checked
  refine fine_app (E' := Ending p.number p.body [] 0 R [])
    (owned_all hp.number_lt p.body h1 start_of hR.fit hR.own) ?_
  rintro T ⟨tr, us, s', h3, h4, h5, h6⟩
  refine fine_atom ?_ nofun
  obtain ⟨q, hq, h7⟩ := (good_all p.body h1 start_of h3).2 _ rfl
  rw [List.append_nil] at h5
  exact h5.bare h7 (List.all_eq_true.mp h2 q hq)

/-- No line of an accepted text breaks a guarantee. -/
theorem Prog.Ok.never (hp : p.Ok) (hR : R.New) (h : Lines R p.code tr .wrong) : False := by
  rcases (lines_app _ _ _ _ _).mp h with ⟨_, _, _, _, _, h⟩ | ⟨h, _⟩
  · cases h with
    | atom hd => cases hd
    | breaks hb => exact hb.elim
  · obtain ⟨o, h1, h2⟩ := (hp.linesNew hR).back _ _ h
    cases o with
    | wrong => exact hp.sound _ h1
    | _ => exact h2.elim

/-- What holds at a line of an accepted text a run comes to. -/
theorem Prog.Ok.spot (hp : p.Ok) (hR : R.New) (h : Spot R p.code tr a S) :
    ¬ a.Breaks S ∧ InHand p.decls.memory a S :=
  ⟨fun hb => hp.never hR (h.wrong hb), (hp.fineNew hR).at_ h⟩

/-- The exchanges of a run of the lines are those of a run of the source. -/
theorem Prog.Ok.traceNew (hp : p.Ok) (hR : R.New) {e : End} (h : Lines R p.code tr e) : ∃ o, p.Runs p.number tr o := by
  rcases (lines_app _ _ _ _ _).mp h with ⟨t, t', _, rfl, h1, h2⟩ | ⟨h, _⟩
  · obtain ⟨o, h3, _⟩ := (hp.linesNew hR).back _ _ h1
    have : t' = [] := by
      cases h2 with
      | atom hd => cases hd
      | _ => rfl
    exact ⟨o, by rw [this, List.append_nil]; exact h3⟩
  · obtain ⟨o, h3, _⟩ := (hp.linesNew hR).back _ _ h
    exact ⟨o, h3⟩

end Gabbro.Core.Lang.M0a
