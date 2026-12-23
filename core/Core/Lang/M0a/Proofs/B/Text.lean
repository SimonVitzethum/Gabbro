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

/-- A run of lines for the order goes through them, and then on in what follows them. -/
theorem KCode.Points.runs {k : KCode} {e : End} : ∀ {a : KCode} {tr : List Exchange}, a.Points → Lines R (a.app k)
    tr e →
    (tr <+: a.said ∧ e = .cut) ∨ ∃ t, tr = a.said ++ t ∧ Lines R k t e
  | .done, tr, _, h => .inr ⟨tr, rfl, h⟩
  | .atom (.more x on) a, _, ha, h => by
    cases h with
    | cut => exact .inl ⟨List.nil_prefix, rfl⟩
    | breaks hb => cases x <;> first | exact hb.elim | exact ha.1.elim
    | atom hd h =>
      cases hd with
      | more hd =>
      cases hd with
      | mark | require =>
        rcases ha.2.runs h with ⟨h2, rfl⟩ | ⟨t, rfl, h2⟩
        · exact .inl ⟨(List.prefix_append_right_inj [_]).mpr h2, rfl⟩
        · exact .inr ⟨t, rfl, h2⟩
      | _ => exact ha.1.elim

theorem KCode.Points.fine {k : KCode} {M : Nat} {E : Regs → Prop} (h : Fine (InHand M) E R k) : ∀ {a : KCode},
    a.Points →
    Fine (InHand M) E R (a.app k)
  | .done, _ => h
  | .atom (.more x on) a, ha => by
    refine fine_atom ?_ fun ev S hd => ?_
    · cases x <;> first | exact trivial | exact ha.1.elim
    · cases hd with
      | more hd =>
      cases hd with
      | mark | require => exact KCode.Points.fine h ha.2
      | _ => exact ha.1.elim

section context

variable (hp : p.Ok) {c : Ref.Ctx} (hc : c ∈ p.contexts)

include hp hc

/-- From any new registers the lines of the body of a context do the exchanges of the source. -/
theorem Prog.Ok.linesNew (hR : R.New) :
    Both (Run p.number [] (p.bodyOf c)) (Lines R ((p.bodyOf c).low p.number [] 0).1) (After [] 0 R) :=
  keeps_body hp.number_lt _ [] 0 [] R hR.fit (hp.sound hc)

/-- The lines of the body of a context: no line breaks a guarantee, and the arrays have their owners. -/
theorem Prog.Ok.fineLines (hR : R.New) :
    Fine (InHand (p.roomAt c)) (fun _ => False) R (p.linesOf (p.bodyOf c)) := by
  obtain ⟨_, ways, h1, h2, rfl⟩ := hp.contextChecked hc
  refine fine_app (E' := Ending p.number (p.bodyOf c) [] 0 R [])
    (owned_all hp.number_lt _ h1 start_of hR.fit hR.own) ?_
  rintro T ⟨tr, us, s', h3, h4, h5, h6⟩
  refine fine_atom ?_ nofun
  obtain ⟨q, hq, h7⟩ := (good_all _ h1 start_of h3).2 _ rfl
  rw [List.append_nil] at h5
  exact h5.bare h7 (List.all_eq_true.mp h2 q hq)

/-- The lines of an accepted text: no line breaks a guarantee, and the arrays have their owners. -/
theorem Prog.Ok.fineNew (hR : R.New) : Fine (InHand (p.roomAt c)) (fun _ => False) R (p.codeOf c) := by
  obtain ⟨a, ⟨ha, _⟩, he⟩ := p.codeOf_eq c
  rw [he]
  exact KCode.Points.fine (hp.fineLines hc hR) ha

/-- What a run of the code of a context does: the exchanges of its first lines, those for the order, and then those of
    a run of its body, which never goes wrong. -/
theorem Prog.Ok.bodyRuns (hR : R.New) {e : End} (h : Lines R (p.codeOf c) tr e) :
    (tr <+: p.preface c ∧ e = .cut) ∨ ∃ t o, tr = p.preface c ++ t ∧ Run p.number [] (p.bodyOf c) t o ∧ o ≠ .wrong ∧
      (e = .ret → o.over) ∧ (e = .ret ∨ e = .cut) := by
  obtain ⟨a, ⟨ha, hs⟩, he⟩ := p.codeOf_eq c
  rw [he] at h
  rw [← hs]
  have never : ∀ {t o}, Run p.number [] (p.bodyOf c) t o → o ≠ .wrong := fun h ho => hp.sound hc _ (ho ▸ h)
  rcases ha.runs h with h0 | ⟨t, rfl, h0⟩
  · exact .inl h0
  · refine .inr ⟨t, ?_⟩
    rcases (lines_app _ _ _ _ _).mp h0 with ⟨t1, t2, S, rfl, h1, h2⟩ | ⟨h, h1⟩
    · obtain ⟨o, h3, h4⟩ := (hp.linesNew hc hR).back _ _ h1
      obtain ⟨s, rfl, _⟩ := h4.fin'
      have h5 : t2 = [] ∧ (e = .ret ∨ e = .cut) := by
        cases h2 with
        | atom hd => cases hd
        | breaks hb => exact hb.elim
        | cut => exact ⟨rfl, .inr rfl⟩
        | stop => exact ⟨rfl, .inl rfl⟩
      rw [h5.1, List.append_nil]
      exact ⟨_, rfl, h3, nofun, fun _ => trivial, h5.2⟩
    · obtain ⟨o, h3, h4⟩ := (hp.linesNew hc hR).back _ _ h
      refine ⟨o, rfl, h3, never h3, fun he => ?_, ?_⟩
      · rw [he] at h4
        cases o <;> first | exact trivial | exact h4.elim
      · cases e with
        | fin => exact h1.elim
        | ret => exact .inl rfl
        | cut => exact .inr rfl
        | wrong =>
          cases o with
          | wrong => exact absurd rfl (never h3)
          | _ => exact h4.elim

/-- No line of an accepted text breaks a guarantee. -/
theorem Prog.Ok.clean (hR : R.New) (h : Lines R (p.codeOf c) tr .wrong) : False := by
  rcases hp.bodyRuns hc hR h with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h | h⟩ <;> cases h

/-- What holds at a line of an accepted text a run comes to. -/
theorem Prog.Ok.spot (hR : R.New) (h : Spot R (p.codeOf c) tr a S) :
    ¬ a.Breaks S ∧ InHand (p.roomAt c) a S :=
  ⟨fun hb => hp.clean hc hR (h.wrong hb), (hp.fineNew hc hR).at_ h⟩

end context

section entry

variable {p : Prog} {R S : Regs} {tr : List Exchange} (hp : p.Ok)

include hp

/-- A run of the lines of the entry does the exchanges of a run of the program. -/
theorem Prog.Ok.traceNew (hR : R.New) {e : End} (h : Lines R p.code tr e) : ∃ o, p.Runs p.number tr o := by
  rcases hp.bodyRuns p.zero_context hR (by rw [p.codeOf_zero]; exact h) with ⟨h, _⟩ | ⟨t, o, rfl, h, _⟩
  · exact ⟨_, .inl ⟨rfl, h⟩⟩
  · rw [p.bodyOf_zero] at h
    exact ⟨o, .inr ⟨t, rfl, h⟩⟩

theorem Prog.Ok.fineEntry (hR : R.New) : Fine (InHand p.decls.memory) (fun _ => False) R p.code := by
  have h := hp.fineNew p.zero_context hR
  rwa [p.codeOf_zero] at h

theorem Prog.Ok.spotEntry {a : Atom} (hR : R.New) (h : Spot R p.code tr a S) :
    ¬ a.Breaks S ∧ InHand p.decls.memory a S := hp.spot p.zero_context hR (by rwa [p.codeOf_zero])

end entry


end Gabbro.Core.Lang.M0a
