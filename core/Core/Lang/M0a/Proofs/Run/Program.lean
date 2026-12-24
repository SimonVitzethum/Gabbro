module

public import Core.Lang.M0a.Proofs.B.Text
public import Core.Lang.M0a.Proofs.Decls.Single
public import Core.Lang.M0a.Proofs.Place.Names
public import Core.Lang.M0a.Proofs.Run.Back
public import Core.Lang.M0a.Proofs.Run.Rows

/-
  Preservation, back: every run of machine A over the code of a program does the exchanges of a run of the source.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- The start of a text on machine A. -/
def start (text : String) : CSys := codeInit (elaborateText text) (domainsOfText text) (durableOfText text)

/-- The runs of a text on machine A without a crash: `Runs text hw n tr u` goes in `n` steps to `u` and exchanges
    `tr`. -/
def RunsA (text : String) (hw : Hw) (n : Nat) (tr : List Exchange) (u : CSys) : Prop :=
  Goes (elaborateText text) (Decl.ofText text) hw n (start text) tr u

/-- Such a run in which the outside does nothing but answer, each time where the program looks for the answer. -/
def PlaysA (text : String) (hw : Hw) (n : Nat) (tr : List Exchange) (u : CSys) : Prop :=
  Plays (elaborateText text) (Decl.ofText text) hw n (start text) tr u

theorem empty_world (decl : Decl) (pw : Nat) (dom : Ctx → Domain) : World decl pw (State.empty dom none) where
  started _ := rfl
  durable := rfl
  apart _ _ _ _ h := by cases h
  inside _ _ h := by cases h
  held _ _ _ h := by cases h
  cache _ h := by cases h
  words _ h := by cases h

theorem zero_carries (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (code : Code) (dom : Ctx → Domain) :
    Carries decl hw ρ W Regs.zero (codeInit code dom none) where
  world := empty_world decl hw.pageWords dom
  ended := rfl
  num _ _ := rfl
  word _ := word_pos
  msg _ _ := rfl
  arr _ _ _ h := by cases h
  apart _ _ _ _ _ h := absurd rfl h
  grip _ _ h := absurd rfl h

theorem zero_whole (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (M : Nat) (code : Code) (dom : Ctx → Domain) :
    Whole decl hw ρ W M Regs.zero (codeInit code dom none) where
  left := zero_carries decl hw ρ W code dom
  right := {
    cover := fun _ _ h => by cases h.1
    room := fun bs _ h => by
      cases bs with
      | nil => exact Nat.zero_le _
      | cons b bs => obtain ⟨_, h, _⟩ := h b List.mem_cons_self; cases h }

theorem init_pc (code : Code) (dom : Ctx → Domain) : ((codeInit code dom none).ctl 0).pc = code.entry 0 := rfl

theorem whole_lines {R : Regs} {k : KCode} {tr : List Exchange} {o : End} (h : Lines R k.whole tr o) :
    (∃ S, Lines R k tr (.fin S) ∧ (o = .ret ∨ o = .cut)) ∨ Lines R k tr o ∧ o.stops := by
  rcases (lines_app R k _ tr o).mp h with ⟨t, t', S, rfl, h1, h2⟩ | h
  · cases h2 with
    | cut => exact .inl ⟨S, by rw [List.append_nil]; exact h1, .inr rfl⟩
    | stop => exact .inl ⟨S, by rw [List.append_nil]; exact h1, .inl rfl⟩
    | atom hd => cases hd
    | breaks hb => exact hb.elim
  · exact .inr h

variable {p : Prog} {hw : Hw}

/-- The registers of the names of the text, each with one of its own below those of the expressions. -/
theorem Prog.Ok.namesAll : Names (wordReg p.text) (tempBase p.text) p.whole.regs :=
  ⟨fun _ ha _ hb he => wordReg_inj headLines_ne ha hb he, fun _ ha => wordReg_lt_tempBase headLines_ne ha⟩

theorem Prog.Ok.names : Names (wordReg p.text) (tempBase p.text) p.code.regs :=
  have h : ∀ r ∈ p.code.regs, r ∈ p.whole.regs := fun r hr => by
    rw [KCode.regs, Prog.whole, lines_append, List.flatMap_append]
    exact List.mem_append_left _ hr
  ⟨fun a ha b hb => Prog.Ok.namesAll.inj a (h a ha) b (h b hb), fun a ha => Prog.Ok.namesAll.low a (h a ha)⟩

/-- At the lines of a context stand its instructions. -/
theorem Prog.Ok.holdingAt {c : Ctx} (hc : c ∈ p.contexts) :
    AllAt (Holding (elaborateText p.text)) ((elaborateText p.text).entry c)
      ((p.codeOf c).instrs (wordReg p.text) (tempBase p.text) (p.headLines.length + (p.front c).len)
        ((elaborateText p.text).entry c)) := by
  obtain ⟨m, hw, he⟩ := p.entry_at hc
  rw [he]
  refine AllAt.of_get fun i x hx => ?_
  have ht : coreText p.headLines p.whole = p.text := rfl
  rw [Holding, show elaborateText p.text = elaborateText (coreText p.headLines p.whole) from rfl,
    instr_core headLines_ne, if_neg (by omega), ht, hw, instrs_app, instrs_app,
    List.getElem?_append_right (by rw [length_instrs_code]; omega),
    show p.headLines.length + (p.front c).size + i - p.headLines.length -
      ((p.front c).instrs _ _ p.headLines.length p.headLines.length).length = i by rw [length_instrs_code]; omega,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
  exact congrArg (Option.map Prod.fst) hx

theorem Prog.Ok.holding : AllAt (Holding (elaborateText p.text)) p.headLines.length
    (p.code.instrs (wordReg p.text) (tempBase p.text) p.headLines.length p.headLines.length) := by
  have h := Prog.Ok.holdingAt p.zero_context
  rw [p.entry_other (.inl rfl), p.codeOf_zero] at h
  exact h

/-- A run from the start follows the lines of the program. -/
theorem Prog.Accepted.follows (hp : p.Accepted) (hw' : Selected p.text hw) {n : Nat} {tr : List Exchange}
    {u : CSys} (h : RunsA p.text hw n tr u) : Follows (elaborateText p.text) (Decl.ofText p.text) hw (wordReg p.text)
      p.code.regs p.decls.memory Regs.zero p.code (p.headLines.length + p.code.size) n tr u := by
  have hc := hp.calm hw'
  have he := hp.entry 0
  have hl := Prog.Ok.holding (p := p)
  have hn := Prog.Ok.names (p := p)
  rw [RunsA, start, hp.headed.durable] at h
  generalize elaborateText p.text = code at h he hl ⊢
  generalize Decl.ofText p.text = decl at h hc ⊢
  exact lines_back hc hc.main hn p.code hl (fun _ => id) (hp.spotEntry Regs.new_zero)
      (fun h => .off (h.all hp.code_plain))
      (zero_whole decl hw _ _ _ code _)
      ((init_pc code _).trans he) (h.walk hc)

/-- Where context 0 stands in its lines, the program has a run of its source with the same exchanges, and if the context
    has ended, one that has come to its end. -/
theorem Prog.Ok.source (hp : p.Ok) {R : Regs} (hR : R.New) {code : Code} {decl : Decl} {ρ : Nat → Reg} {W : List Nat}
    {M : Nat} {tr : List Exchange} {u : CSys} (h : Stand code decl hw ρ W M R p.code tr u) :
    ∃ o, p.Runs p.number tr o ∧ o ≠ .wrong ∧ (u.ref.ended 0 = true → o.over) := by
  have ends : ∀ {o}, Lines R p.code tr o → (u.ref.ended 0 = true → o = .ret) →
      ∃ o, p.Runs p.number tr o ∧ o ≠ .wrong ∧ (u.ref.ended 0 = true → o.over) := by
    intro o h1 h3
    rcases hp.bodyRuns p.zero_context hR (by rw [p.codeOf_zero]; exact h1) with ⟨h, rfl⟩ | ⟨t, o', rfl, h, h4, h5, _⟩
    · exact ⟨_, .inl ⟨rfl, h⟩, nofun, fun he => by cases h3 he⟩
    · rw [p.bodyOf_zero] at h
      exact ⟨o', .inr ⟨t, rfl, h⟩, h4, fun he => h5 (h3 he)⟩
  rcases h with ⟨_, _, _, h1⟩ | ⟨S, h0, h1⟩
  · exact ends h1 (fun _ => rfl)
  · refine ends (o := .cut) ?_ (fun h => ?_)
    · rcases h1 with ⟨_, h1⟩ | ⟨a, h1, _⟩
      · exact h1
      · have := h1.on (ev := []) (e := .cut) trivial fun _ => .cut _ _
        rwa [List.append_nil] at this
    · rw [h0.1.ended] at h
      cases h

/-- Every run of machine A over the text of a program in order that never goes wrong, with everything the outside may do
    on hardware with the selected rows, does the exchanges of a run of the source; and where the program has ended on A,
    that run has come to its end. -/
theorem Prog.Accepted.back (hp : p.Accepted) (hw' : Selected p.text hw) {n : Nat} {tr : List Exchange} {u : CSys}
    (h : RunsA p.text hw n tr u) :
    ∃ o, p.Runs p.number tr o ∧ o ≠ .wrong ∧ (u.ref.ended 0 = true → o.over) := by
  rcases hp.follows hw' h with h | ⟨S, _, _, t1, t2, _, h1, _⟩
  · exact hp.source Regs.new_zero h
  · rcases hp.bodyRuns p.zero_context Regs.new_zero (by rw [p.codeOf_zero]; exact h1) with ⟨_, h4⟩ | ⟨_, _, _, _, _,
        _, h4⟩
    · cases h4
    · rcases h4 with h4 | h4 <;> cases h4

/-- The same for the runs of machine A as the goal writes them: event by event, without a crash. -/
theorem Prog.Accepted.backEvents (hp : p.Accepted) (hw' : Selected p.text hw) {es : List (Option CEv)} {u : CSys}
    (h : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw) (start p.text) es u)
    (hn : ∀ e ∈ es, ¬ Crash e) :
    ∃ tr o, RunsA p.text hw es.length tr u ∧ p.Runs p.number tr o ∧ o ≠ .wrong ∧
      (u.ref.ended 0 = true → o.over) := by
  obtain ⟨tr, h⟩ := goes_of_reaches h hn
  obtain ⟨o, h1⟩ := hp.back hw' h
  exact ⟨tr, o, h, h1⟩

end Gabbro.Core.Lang.M0a
