module

public import Core.Lang.M0a.Proofs.B.Loop
public import Core.Lang.M0a.Proofs.Front.Begin
public import Core.Lang.M0a.Proofs.Front.Sealed

/-
  What holds at every line a run of an accepted text comes to, whatever its registers were at the start.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

theorem Regs.new_zero : Regs.zero.New := ⟨(fit_zero (num := ⟨fun _ => 0, fun _ => [], [], [], []⟩) rfl).words, fun _ =>
    rfl,
    fun _ => rfl, fun _ => rfl, rfl⟩

variable {p : Prog} {R S : Regs} {tr : List Exchange} {a : Atom} {gs : List Nat}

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

theorem Prog.giftsTo_zero (p : Prog) : p.giftsTo 0 = [] := if_pos (Nat.succ_pos _)

/-- What a context does with the places of locks. -/
theorem Prog.numberAt_at {c : Ref.Ctx} : (p.numberAt c).At c := by
  rw [Prog.numberAt]
  split
  · rename_i h0
    subst h0
    refine ⟨fun _ => rfl, fun h => absurd rfl h, fun d hd h => hd ?_, fun _ => List.Subset.refl _⟩
    subst h
    exact p.giftsTo_zero
  · rename_i h0
    exact ⟨fun h => absurd rfl h, fun _ => h0, fun _ h => absurd rfl h, fun h => absurd h h0⟩

/-- The run of a body the lines of it come to. -/
def Prog.Does (p : Prog) (c : Ref.Ctx) (tr : List Exchange) (e : End) : Prop :=
  ∃ o, Run (p.numberAt c) [] (p.bodyOf c) tr o ∧ o ≠ .wrong ∧ (e = .ret → o.over) ∧ (e = .ret ∨ e = .cut)

/-- The exchanges of the first lines are of the order, or make or take up places of locks. -/
theorem Prog.Lead.mem {c : Ref.Ctx} {o : Outcome} (h : p.Lead c tr o) : ∀ x ∈ tr, x.OfOrder ∨ x.OfEnd := by
  have h1 := p.preface_order c
  rw [Prog.preface] at h1
  rw [Prog.Lead, Prog.preface] at h
  split at h
  · rename_i h0
    rw [if_pos h0] at h1
    rcases h with ⟨_, h⟩ | ⟨t, rfl, h⟩
    · exact fun x hx => .inl (h1 x (h.subset hx))
    · exact fun x hx => (List.mem_append.mp hx).imp (h1 x) (h.ofEnd x)
  · rename_i h0
    rw [if_neg h0] at h1
    have h2 : ∀ x ∈ gateOf (p.numberAt c).locks ++ ((List.range p.statics.length).map (· + 1)).map .require,
        x.OfOrder ∨ x.OfEnd := fun x hx => ((List.mem_append.mp hx).imp (gateOf_end _ x) (h1 x)).symm
    rcases h with ⟨_, h⟩ | ⟨_, rfl⟩
    · exact fun x hx => h2 x (h.subset hx)
    · exact h2

section context

variable (hp : p.Ok) {c : Ref.Ctx} (hc : c ∈ p.contexts)

include hp hc

/-- What the lines of the body of a context do once it has the places of its locks. -/
theorem Prog.Ok.body_tells (hS : S.Ready (p.numberAt c).locks) :
    Tells (InHand (roomWith (p.roomAt c) (p.numberAt c)) c) (p.Does c) S (p.linesOf (p.numberAt c) (p.bodyOf c)) := by
  obtain ⟨_, ways, h1, h2, rfl⟩ := hp.contextChecked hc
  have hn := hp.numbersSmall c
  have hf := hS.fit (num := p.numberAt c) (n := p.base) (fun h => Prog.numberAt_pos h rfl) fun _ h =>
    Prog.numberAt_base h
  have hl := keeps_body hn _ [] p.base [] S hf (hp.sound hc)
  have never : ∀ {t o}, Run (p.numberAt c) [] (p.bodyOf c) t o → o ≠ .wrong := fun h ho => hp.sound hc _ (ho ▸ h)
  refine ⟨(fine_app (E := fun _ => False) (E' := Ending (p.numberAt c) (p.bodyOf c) [] p.base S [])
    (owned_all (hp.declsFit hc) hn p.numberAt_at _ h1 start_of hf hS.own) ?_).at_, fun {tr e} h0 => ?_⟩
  · rintro T ⟨tr, us, s', h3, h4, h5, h6⟩
    have hk := Prog.stays hc h3
    refine fine_atom ⟨?_, ?_, fun _ l => ?_⟩ nofun
    obtain ⟨q, hq, h7⟩ := (good_all (hp.declsFit hc) _ h1 start_of h3).2 _ rfl
    rw [List.append_nil] at h5
    · exact h5.bare h7 (List.all_eq_true.mp h2 q hq)
    · exact fun l => (h4.keys.mine l).trans (if_neg List.not_mem_nil)
    · exact Bool.eq_false_iff.mpr fun hl => absurd (h4.keys.only l hl) (hk ▸ List.not_mem_nil)
  · rcases (lines_app _ _ _ _ _).mp h0 with ⟨t1, t2, T, rfl, h1, h2⟩ | ⟨h, h1⟩
    · obtain ⟨o, h3, h4⟩ := hl.back _ _ h1
      obtain ⟨s, rfl, _⟩ := h4.fin'
      have h5 : t2 = [] ∧ (e = .ret ∨ e = .cut) := by
        cases h2 with
        | atom hd => cases hd
        | breaks hb => exact hb.elim
        | cut => exact ⟨rfl, .inr rfl⟩
        | stop => exact ⟨rfl, .inl rfl⟩
      rw [h5.1, List.append_nil]
      exact ⟨_, h3, nofun, fun _ => trivial, h5.2⟩
    · obtain ⟨o, h3, h4⟩ := hl.back _ _ h
      refine ⟨o, h3, never h3, fun he => ?_, ?_⟩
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

/-- What a run of the code of a context does: the exchanges of its first lines, those for the order and for the places
    of the locks, and then those of a run of its body, which never goes wrong. -/
theorem Prog.Ok.code_tells (hR : R.New (p.giftsTo c)) :
    Tells (InHand (roomWith (p.roomAt c) (p.numberAt c)) c) (p.Leads c (p.Does c)) R (p.codeOf c) := by
  rw [p.codeOf_eq]
  exact hp.lead_tells hR hc fun S hS => hp.body_tells hc hS

theorem Prog.Ok.bodyRuns (hR : R.New (p.giftsTo c)) {e : End} (h : Lines R (p.codeOf c) tr e) : p.Leads c (p.Does c)
    tr e :=
  (hp.code_tells hc hR).runs h

theorem Prog.Ok.ends (hR : R.New (p.giftsTo c)) {e : End} (h : Lines R (p.codeOf c) tr e) : e = .ret ∨ e = .cut := by
  rcases hp.bodyRuns hc hR h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
  · exact .inr h
  · exact .inl h
  · exact h

/-- A run of the code of a context is one of its first lines, and then, where those are through, one of its body. -/
theorem Prog.Ok.parts (hR : R.New (p.giftsTo c)) {e : End} (h : Lines R (p.codeOf c) tr e) :
    ∃ t t' o, tr = t ++ t' ∧ p.Lead c t o ∧ (t' = [] ∨ o = .fin [] ∧ p.Does c t' e) := by
  rcases hp.bodyRuns hc hR h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨t, t', h1, h2, h3⟩
  · exact ⟨tr, [], _, (List.append_nil _).symm, h, .inl rfl⟩
  · exact ⟨tr, [], _, (List.append_nil _).symm, h, .inl rfl⟩
  · exact ⟨t, t', _, h1, h2, .inr ⟨rfl, h3⟩⟩

/-- No line of an accepted text breaks a guarantee. -/
theorem Prog.Ok.clean (hR : R.New (p.giftsTo c)) (h : Lines R (p.codeOf c) tr .wrong) : False := by
  rcases hp.ends hc hR h with h | h <;> cases h

/-- What holds at a line of an accepted text a run comes to. -/
theorem Prog.Ok.spot (hR : R.New (p.giftsTo c)) (h : Spot R (p.codeOf c) tr a S) :
    ¬ a.Breaks S ∧ InHand (roomWith (p.roomAt c) (p.numberAt c)) c a S :=
  ⟨fun hb => hp.clean hc hR (h.wrong hb), (hp.code_tells hc hR).at_ h⟩

end context

section entry

variable (hp : p.Ok)

include hp

/-- A run of the lines of the entry does the exchanges of a run of the program, which does not go wrong. -/
theorem Prog.Ok.trace (hR : R.New) {e : End} (hl : Lines R p.code tr e) :
    ∃ o, p.Runs p.number tr o ∧ o ≠ .wrong ∧ (e = .ret → o.over) ∧ (e = .ret ∨ e = .cut) := by
  rcases hp.bodyRuns p.zero_context (p.giftsTo_zero.symm ▸ hR) (by rw [p.codeOf_zero]; exact hl) with
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨t, t', rfl, h, o, h1, h2, h3, h4⟩ <;> rw [Prog.Lead, if_pos rfl] at h
  · refine ⟨.cut [], ?_, nofun, nofun, .inr rfl⟩
    rcases h with h | ⟨t, rfl, h⟩
    · exact .inl h
    · exact .inr ⟨t, rfl, .inl ⟨trivial, h⟩⟩
  · rcases h with ⟨h, _⟩ | ⟨t, rfl, h⟩
    · cases h
    · exact ⟨.ret, .inr ⟨t, rfl, .inl ⟨trivial, h⟩⟩, nofun, fun _ => trivial, .inl rfl⟩
  · rw [p.numberAt_zero, p.bodyOf_zero] at h1
    rcases h with ⟨h, _⟩ | ⟨t, rfl, h⟩
    · cases h
    · exact ⟨o, .inr ⟨_, List.append_assoc _ _ _, .inr ⟨t, t', rfl, h, h1⟩⟩, h2, h3, h4⟩

theorem Prog.Ok.traceNew (hR : R.New) {e : End} (h : Lines R p.code tr e) : ∃ o, p.Runs p.number tr o :=
  let ⟨o, h, _⟩ := hp.trace hR h
  ⟨o, h⟩

theorem Prog.Ok.unfinished (hR : R.New) (h : Lines R p.code tr (.fin S)) : False := by
  obtain ⟨_, _, _, _, h | h⟩ := hp.trace hR h <;> cases h

omit hp in
/-- In a program without a lock a context begins with nothing and takes only its arrays. -/
theorem Prog.new_bare (hn : p.locks = []) (c : Ref.Ctx) : Regs.zero.New (p.giftsTo c) :=
  (p.giftsTo_none hn c).symm ▸ Regs.new_zero

theorem Prog.Ok.spotBare (hn : p.locks = []) {c : Ref.Ctx} (hc : c ∈ p.contexts) {a : Atom}
    (h : Spot Regs.zero (p.codeOf c) tr a S) : ¬ a.Breaks S ∧ InHand (p.roomAt c) c a S := by
  have := Prog.Ok.spot hp hc (Prog.new_bare hn c) h
  rwa [p.numberAt_none hn, roomWith, (p.number_bare hn).locks, List.length_nil, Nat.mul_zero, Nat.add_zero] at this

theorem Prog.Ok.spotEntry (hn : p.locks = []) {a : Atom} (hR : R.New) (h : Spot R p.code tr a S) :
    ¬ a.Breaks S ∧ InHand p.decls.memory 0 a S := by
  have := hp.spot p.zero_context (p.giftsTo_zero.symm ▸ hR) (by rwa [p.codeOf_zero])
  rwa [p.numberAt_zero, roomWith, (p.number_bare hn).locks, List.length_nil, Nat.mul_zero, Nat.add_zero] at this

end entry

end Gabbro.Core.Lang.M0a
