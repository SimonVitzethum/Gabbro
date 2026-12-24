module

public import Core.Lang.M0a.Proofs.Run.Back
public import Core.Trusted.Proofs.Shown

/-
  What the outside has to do so that machine A does the exchanges of a run of the source: to grant the rooms one behind
  the other, and to send each answer just before it is looked at.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The words an exchange takes when every room begins at a new page behind the one before. -/
def Exchange.space (pw : Nat) : Exchange → Nat
  | .room n true => n + pw
  | _ => 0

/-- The words all rooms granted in a run take one behind the other. -/
def space (pw : Nat) (tr : List Exchange) : Nat := (tr.map (Exchange.space pw)).sum

/-- An answer that was found once is found again: machine A keeps the newest answer to a question. `A` are the questions
    answered before. -/
def Steady : List Nat → List Exchange → Prop
  | _, [] => True
  | A, .look q none :: tr => q ∉ A ∧ Steady A tr
  | A, .look q (some _) :: tr => Steady (q :: A) tr
  | A, _ :: tr => Steady A tr

/-- The questions answered after the exchanges. -/
def answered : List Nat → List Exchange → List Nat
  | A, [] => A
  | A, .look q (some _) :: tr => answered (q :: A) tr
  | A, _ :: tr => answered A tr

theorem space_append (pw : Nat) (t t' : List Exchange) : space pw (t ++ t') = space pw t + space pw t' := by
  rw [space, List.map_append, List.sum_append]
  rfl

/-- What a run has behind it: the questions it asked and those it found an answer to. -/
structure Tale where
  answered : List Nat
  asked : List Nat

/-- What is behind a run after the exchanges. -/
def Tale.after : Tale → List Exchange → Tale
  | A, [] => A
  | A, .look q (some _) :: tr => after ⟨q :: A.answered, A.asked⟩ tr
  | A, .ask q :: tr => after ⟨A.answered, q :: A.asked⟩ tr
  | A, _ :: tr => after A tr

/-- The exchanges look for no answer found before and ask no question asked before. -/
def Tale.Fits : Tale → List Exchange → Prop
  | _, [] => True
  | A, .look q none :: tr => q ∉ A.answered ∧ A.Fits tr
  | A, .look q (some _) :: tr => Fits ⟨q :: A.answered, A.asked⟩ tr
  | A, .ask q :: tr => q ∉ A.asked ∧ Fits ⟨A.answered, q :: A.asked⟩ tr
  | A, _ :: tr => A.Fits tr

theorem Tale.after_append : ∀ {A : Tale} {t t' : List Exchange}, A.after (t ++ t') = (A.after t).after t'
  | _, [], _ => rfl
  | A, .look q none :: t, _ => after_append (A := A) (t := t)
  | A, .look q (some _) :: t, _ => after_append (A := ⟨q :: A.answered, A.asked⟩) (t := t)
  | A, .send .. :: t, _ => after_append (A := A) (t := t)
  | A, .ask q :: t, _ => after_append (A := ⟨A.answered, q :: A.asked⟩) (t := t)
  | A, .room .. :: t, _ | A, .start .. :: t, _ | A, .wait _ :: t, _ | A, .mark _ :: t, _
  | A, .require _ :: t, _ => after_append (A := A) (t := t)
  | A, .hand .. :: t, _ | A, .back _ :: t, _ | A, .lock .. :: t, _ => after_append (A := A) (t := t)
  | A, .unlock .. :: t, _ => after_append (A := A) (t := t)

theorem Tale.Fits.append : ∀ {A : Tale} {t t' : List Exchange}, A.Fits (t ++ t') → A.Fits t ∧ (A.after t).Fits t'
  | _, [], _, h => ⟨trivial, h⟩
  | A, .look q none :: t, _, h => ⟨⟨h.1, (append (t := t) h.2).1⟩, (append (t := t) h.2).2⟩
  | A, .look q (some _) :: t, _, h => append (A := ⟨q :: A.answered, A.asked⟩) (t := t) h
  | A, .send .. :: t, _, h => append (A := A) (t := t) h
  | A, .ask q :: t, _, h => ⟨⟨h.1, (append (t := t) h.2).1⟩, (append (t := t) h.2).2⟩
  | A, .room .. :: t, _, h | A, .start .. :: t, _, h | A, .wait _ :: t, _, h | A, .mark _ :: t, _, h
  | A, .require _ :: t, _, h => append (A := A) (t := t) h
  | A, .hand .. :: t, _, h | A, .back _ :: t, _, h | A, .lock .. :: t, _, h => append (A := A) (t := t) h
  | A, .unlock .. :: t, _, h => append (A := A) (t := t) h

/-- The questions asked in the exchanges. -/
def asksOf (tr : List Exchange) : List Nat := tr.filterMap fun e => match e with
  | .ask q => some q
  | _ => none

/-- The two parts of `Tale.Fits`. -/
theorem Tale.fits : ∀ {A : Tale} {tr : List Exchange}, Steady A.answered tr → (asksOf tr).Nodup →
    (∀ q ∈ asksOf tr, q ∉ A.asked) → A.Fits tr
  | _, [], _, _, _ => trivial
  | _, .look _ none :: tr, h, h1, h2 => ⟨h.1, fits (tr := tr) h.2 h1 h2⟩
  | A, .look q (some _) :: tr, h, h1, h2 => fits (A := ⟨q :: A.answered, A.asked⟩) (tr := tr) h h1 h2
  | A, .send .. :: tr, h, h1, h2 => fits (A := A) (tr := tr) h h1 h2
  | A, .room .. :: tr, h, h1, h2 | A, .start .. :: tr, h, h1, h2 | A, .wait _ :: tr, h, h1, h2
  | A, .mark _ :: tr, h, h1, h2 | A, .require _ :: tr, h, h1, h2
  | A, .hand .. :: tr, h, h1, h2 | A, .back _ :: tr, h, h1, h2
  | A, .lock .. :: tr, h, h1, h2 | A, .unlock .. :: tr, h, h1, h2 => fits (A := A) (tr := tr) h h1 h2
  | A, .ask q :: tr, h, h1, h2 => ⟨h2 q List.mem_cons_self, by
      have h1 := List.nodup_cons.mp h1
      exact fits (A := ⟨A.answered, q :: A.asked⟩) (tr := tr) h h1.2 fun r hr hm => (List.mem_cons.mp hm).elim
        (fun he => h1.1 (he ▸ hr)) (h2 r (List.mem_cons_of_mem _ hr))⟩

theorem steady_append : ∀ {A : List Nat} {t t' : List Exchange}, Steady A (t ++ t') →
    Steady A t ∧ Steady (answered A t) t'
  | _, [], _, h => ⟨trivial, h⟩
  | A, .look q none :: t, _, h => ⟨⟨h.1, (steady_append (t := t) h.2).1⟩, (steady_append (t := t) h.2).2⟩
  | A, .look q (some _) :: t, _, h => steady_append (A := q :: A) (t := t) h
  | A, .send .. :: t, _, h => steady_append (A := A) (t := t) h
  | A, .ask .. :: t, _, h => steady_append (A := A) (t := t) h
  | A, .room .. :: t, _, h | A, .start .. :: t, _, h | A, .wait _ :: t, _, h | A, .mark _ :: t, _, h
  | A, .require _ :: t, _, h => steady_append (A := A) (t := t) h
  | A, .hand .. :: t, _, h | A, .back _ :: t, _, h | A, .lock .. :: t, _, h => steady_append (A := A) (t := t) h
  | A, .unlock .. :: t, _, h => steady_append (A := A) (t := t) h

theorem answered_append : ∀ {A : List Nat} {t t' : List Exchange}, answered A (t ++ t') = answered (answered A t) t'
  | _, [], _ => rfl
  | A, .look q none :: t, _ => answered_append (A := A) (t := t)
  | A, .look q (some _) :: t, _ => answered_append (A := q :: A) (t := t)
  | A, .send .. :: t, _ => answered_append (A := A) (t := t)
  | A, .ask .. :: t, _ => answered_append (A := A) (t := t)
  | A, .room .. :: t, _ | A, .start .. :: t, _ | A, .wait _ :: t, _ | A, .mark _ :: t, _
  | A, .require _ :: t, _ => answered_append (A := A) (t := t)
  | A, .hand .. :: t, _ | A, .back _ :: t, _ | A, .lock .. :: t, _ => answered_append (A := A) (t := t)
  | A, .unlock .. :: t, _ => answered_append (A := A) (t := t)

theorem Tale.after_answered : ∀ {A : Tale} {t : List Exchange}, (A.after t).answered = M0a.answered A.answered t
  | _, [] => rfl
  | A, .look _ none :: t => after_answered (A := A) (t := t)
  | A, .look q (some _) :: t => after_answered (A := ⟨q :: A.answered, A.asked⟩) (t := t)
  | A, .send .. :: t => after_answered (A := A) (t := t)
  | A, .ask q :: t => after_answered (A := ⟨A.answered, q :: A.asked⟩) (t := t)
  | A, .room .. :: t | A, .start .. :: t | A, .wait _ :: t | A, .mark _ :: t
  | A, .require _ :: t => after_answered (A := A) (t := t)
  | A, .hand .. :: t | A, .back _ :: t | A, .lock .. :: t => after_answered (A := A) (t := t)
  | A, .unlock .. :: t => after_answered (A := A) (t := t)

theorem Tale.after_asked {q : Nat} : ∀ {A : Tale} {t : List Exchange}, q ∈
  (A.after t).asked → q ∈ asksOf t ∨ q ∈ A.asked
  | _, [], h => .inr h
  | A, .look _ none :: t, h => after_asked (A := A) (t := t) h
  | A, .look r (some _) :: t, h => after_asked (A := ⟨r :: A.answered, A.asked⟩) (t := t) h
  | A, .send .. :: t, h => after_asked (A := A) (t := t) h
  | A, .ask r :: t, h => (after_asked (A := ⟨A.answered, r :: A.asked⟩) (t := t) h).elim
      (fun h => .inl (List.mem_cons_of_mem _ h)) fun h => (List.mem_cons.mp h).elim
        (fun h => .inl (h ▸ List.mem_cons_self)) .inr
  | A, .room .. :: t, h | A, .start .. :: t, h | A, .wait _ :: t, h | A, .mark _ :: t, h
  | A, .require _ :: t, h => after_asked (A := A) (t := t) h
  | A, .hand .. :: t, h | A, .back _ :: t, h | A, .lock .. :: t, h => after_asked (A := A) (t := t) h
  | A, .unlock .. :: t, h => after_asked (A := A) (t := t) h

/-- In the state only questions answered in `A` have an answer, only those asked in `A` were asked, and none twice. -/
structure Tale.Of (A : Tale) (s : State) : Prop where
  heard : ∀ m ∈ s.received, m.2.qid ∈ A.answered
  asked : ∀ q, (0, q) ∈ s.askedBy → q ∈ A.asked
  once : ∀ q, s.askedBy.count (0, q) ≤ 1

theorem Tale.Of.same {A : Tale} {s t : State} (h : A.Of s) (h1 : t.received = s.received) (h2 : t.askedBy = s.askedBy) :
    A.Of t := ⟨by rw [h1]; exact h.heard, by rw [h2]; exact h.asked, by rw [h2]; exact h.once⟩

theorem Tale.Of.mono {A B : Tale} {s : State} (h : A.Of s) (h1 : A.answered ⊆ B.answered) (h2 : A.asked ⊆ B.asked) :
    B.Of s := ⟨fun m hm => h1 (h.heard m hm), fun q hq => h2 (h.asked q hq), h.once⟩

/-- A question is asked. -/
theorem Tale.Of.ask {A : Tale} {q : Nat} {s t : State} (h : A.Of s) (hq : q ∉ A.asked) (h1 : t.received = s.received)
    (h2 : t.askedBy = s.askedBy ++ [(0, q)]) : Tale.Of ⟨A.answered, q :: A.asked⟩ t := by
  refine ⟨by rw [h1]; exact h.heard, fun r hr => ?_, fun r => ?_⟩
  · rw [h2] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_cons_of_mem _ (h.asked r hr)
    · cases List.mem_singleton.mp hr
      exact List.mem_cons_self
  · rw [h2, List.count_append]
    by_cases he : r = q
    · subst he
      rw [List.count_eq_zero_of_not_mem fun hm => hq (h.asked r hm), Nat.zero_add]
      exact List.count_le_length
    · rw [List.count_eq_zero_of_not_mem (l := [((0 : Ctx), q)]) fun hm => by
        cases List.mem_singleton.mp hm
        exact he rfl]
      exact h.once r

/-- An answer arrives: the question is closed, and the next look finds it. -/
theorem Tale.Of.recv {A : Tale} {s : State} (h : A.Of s) (m : Msg) :
    Tale.Of ⟨m.qid :: A.answered, A.asked⟩ (Step.apply s (.recv 0 m)) ∧
      shownAnswer (Step.apply s (.recv 0 m)) 0 m.qid = some m := by
  refine ⟨⟨fun x hx => ?_, h.asked, h.once⟩, (shown_closed fun ho => ?_).trans ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_cons_of_mem _ (h.heard x hx)
    · rw [List.mem_singleton.mp hx]
      exact List.mem_cons_self
  · refine Nat.not_lt.mpr (Nat.le_trans (h.once m.qid) ?_) ho
    exact List.countP_pos_iff.mpr ⟨(0, m), List.mem_append_right _ (List.mem_singleton_self _),
      Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, beq_self_eq_true _⟩⟩
  · rw [newestReceived, show (Step.apply s (.recv 0 m)).received = s.received ++ [(0, m)] from rfl, List.filter_append,
      show [((0 : Ctx), m)].filter (fun p => decide (p.1 = 0 ∧ p.2.qid = m.qid)) = [(0, m)] from
        List.filter_cons_of_pos (decide_eq_true ⟨rfl, rfl⟩), List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

theorem Tale.Of.none {A : Tale} {q : Nat} {s : State} (h : A.Of s)
  (hq : q ∉ A.answered) : shownAnswer s 0 q = none := by
  have : (s.received.filter fun p => decide (p.1 = 0 ∧ p.2.qid = q)) = [] :=
    List.filter_eq_nil_iff.mpr fun m hm hd => hq ((decide_eq_true_eq.mp hd).2 ▸ h.heard m hm)
  refine shown_none_iff.mpr (.inr ?_)
  rw [newestReceived, this]
  rfl

/-- All cells lie below `b`, and `A` is behind the run. -/
structure Ready (b : Nat) (A : Tale) (s : State) : Prop where
  cells : ∀ d x, s.cells d = some x → d < b ∧ d + x.size ≤ b
  past : A.Of s

theorem Ready.same {b : Nat} {A : Tale} {s t : State} (h : Ready b A s) (h1 : t.cells = s.cells)
    (h2 : t.received = s.received) (h3 : t.askedBy = s.askedBy) : Ready b A t :=
  ⟨by rw [h1]; exact h.cells, h.past.same h2 h3⟩

/-- The first page behind `b`. -/
def pageUp (pw b : Nat) : Nat := (b + pw) / pw * pw

theorem pageUp_le (pw b : Nat) : pageUp pw b ≤ b + pw := Nat.div_mul_le_self _ _

theorem le_pageUp {pw : Nat} (h : pw ≠ 0) (b : Nat) : b ≤ pageUp pw b := by
  have h1 := Nat.div_add_mod (b + pw) pw
  have h2 := Nat.mod_lt (b + pw) (Nat.pos_of_ne_zero h)
  rw [Nat.mul_comm] at h1
  rw [pageUp]
  omega

theorem pageUp_mod (pw b : Nat) : pageUp pw b % pw = 0 := Nat.mul_mod_left _ _

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R S : Regs} {u : CSys}
  {ev : List Exchange}

/-- An exchange decides what a line leaves. -/
theorem does_det {a : Atom} {S' : Regs} (h : a.Does R ev S) (h' : a.Does R ev S') : S = S' := by
  cases h with
  | load h1 h2 =>
    cases h' with
    | load h3 h4 =>
      rw [h1] at h3
      cases h3
      rw [h2] at h4
      cases h4
      rfl
  | store h1 =>
    cases h' with
    | store h3 =>
      rw [h1] at h3
      cases h3
      rfl
  | more h1 => cases h' with | more h2 => cases h1 <;> cases h2 <;> rfl
  | _ => cases h'; rfl

theorem does_sound {a : Atom} (h : a.Does R ev S) : ¬ a.Breaks R := by
  cases h with
  | load h1 h2 => exact fun h => Nat.not_le.mpr (List.getElem?_eq_some_iff.mp h2).1 (h _ h1)
  | store h1 h2 => exact fun h => Nat.not_le.mpr h2 (h _ h1)
  | granted h | refused h | assert h => exact h
  | free h1 => exact fun h => by rw [Atom.Breaks, h1] at h; cases h
  | send h1 => exact fun h => h h1
  | more h1 => cases h1 with
    | lock h1 h2 _ => exact fun h => h.elim (absurd h1) (absurd h2)
    | unlock h1 h2 => exact fun h => h.elim h1 fun h => h _ h2
    | placed h1 h2 h3 h4 | notPlaced h1 h2 h3 h4 =>
      rintro (h | h | h | h | h | h | h)
      · exact h rfl
      · exact h rfl
      · exact h rfl
      · exact h1 h
      · exact h h2
      · exact h3 h
      · exact nomatch h.symm.trans h4
    | share h1 => exact fun h => nomatch h1.symm.trans h
    | pick h1 h2 h3 =>
      rintro (h | h | ⟨b, h⟩)
      · exact h h1
      · exact nomatch h.symm.trans h2
      · exact h (h3 b)
    | give h1 h2 h3 =>
      rintro (h | h | h)
      · exact nomatch h1.symm.trans h
      · exact h h2
      · exact h h3
    | _ => exact id
  | _ => exact id

/-- What a run of a line on machine A leaves; the answers in `ev` may have come before it. -/
def Did (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (u : CSys) (ev : List Exchange) (S : Regs)
    (b : Nat) (A : Tale) : Prop :=
  ∃ m v b', (Goes code decl hw m u ev v ∧ Served code decl hw u (unfound ev) v) ∧ Carries decl hw ρ W S v ∧
    (v.ctl 0).pc = (u.ctl 0).pc + 1 ∧ Ready b' (A.after ev) v.ref ∧ b' ≤ b + space hw.pageWords ev

/-- What a run of a line on machine A leaves. -/
def Done (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (u : CSys) (ev : List Exchange) (S : Regs)
    (b : Nat) (A : Tale) : Prop :=
  ∃ m v b', Plays code decl hw m u ev v ∧ Carries decl hw ρ W S v ∧ (v.ctl 0).pc = (u.ctl 0).pc + 1 ∧
    Ready b' (A.after ev) v.ref ∧ b' ≤ b + space hw.pageWords ev

/-- The program can do a line where machine A can execute its instruction with the exchange. -/
theorem can_do {a : Atom} {b b' : Nat} {A : Tale} {r : Nat → Option Step} {l : Ctl} (hc : Calm decl hw)
    (hn : Names ρ t W)
    (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W) (hu : Carries decl hw ρ W R u)
    (hi : code.instr (u.ctl 0).pc = some (a.instr ρ)) (hd : a.Does R ev S)
    (h : ∀ d tl, Exec hw u.ref 0 ((u.ctl 0).atJoin code) d tl (a.instr ρ) (r d) l)
    (hs : ∀ d, shown u.ref (u.ctl 0) (r d) (a.instr ρ) = ev)
    (hb : ∀ d, Ready b' (A.after ev) (applyOpt u.ref (r d)))
    (hle : b' ≤ b + space hw.pageWords ev) (hpl : a.Plain := by exact trivial)
    (hnw : ∀ d, ¬ Waits (r d) := by exact fun _ => id) : Did code decl hw ρ W u ev S b A := by
  obtain ⟨v, d, rd, h1, h1', h2, h3⟩ := act_step hc hu.world hu.ended hi h hnw
  rw [hs] at h1 h1' h2
  have hstop : a ≠ .stop := fun h => by rw [h] at hd; cases hd
  rcases did hc hn hstop hr hu h2 (hf := .off hpl) (hb0 := fun h => absurd hpl h) with ⟨S', h4, h5, h6⟩ | h4
  · rw [does_det hd h4]
    exact ⟨1, v, b', ⟨h1, h1'⟩, h5, h6, (hb d).same (by rw [h3]; rfl) (by rw [h3]; rfl) (by rw [h3]; rfl), hle⟩
  · exact absurd h4 (does_sound hd)

/-- The same for a line that finds no answer. -/
theorem can {a : Atom} {b b' : Nat} {A : Tale} {r : Nat → Option Step} {l : Ctl} (hc : Calm decl hw)
    (hn : Names ρ t W)
    (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W) (hu : Carries decl hw ρ W R u)
    (hi : code.instr (u.ctl 0).pc = some (a.instr ρ)) (hd : a.Does R ev S)
    (h : ∀ d tl, Exec hw u.ref 0 ((u.ctl 0).atJoin code) d tl (a.instr ρ) (r d) l)
    (hs : ∀ d, shown u.ref (u.ctl 0) (r d) (a.instr ρ) = ev)
    (hb : ∀ d, Ready b' (A.after ev) (applyOpt u.ref (r d)))
    (hle : b' ≤ b + space hw.pageWords ev) (hf : unfound ev = ev := by rfl)
    (hpl : a.Plain := by exact trivial) (hnw : ∀ d, ¬ Waits (r d) := by exact fun _ => id) :
    Done code decl hw ρ W u ev S b A := by
  have h := can_do hc hn hr hu hi hd h hs hb hle hpl hnw
  rw [Did, hf] at h
  exact h

/-- The outside answers question `q` with `w`, where the program is about to look for it. -/
theorem hear {b q w : Nat} {A : Tale} (hc : Calm decl hw) (hn : Names ρ t W) (hu : Carries decl hw ρ W R u)
    (hb : Ready b A u.ref) (hw' : w < wordBound) {x p : Reg} (hi : code.instr (u.ctl 0).pc = some (.take x p))
    (hq : (u.ctl 0).reg p = q) :
    ∃ v, Goes code decl hw 1 u [] v ∧ Served code decl hw u [.look q (some w)] v ∧ Carries decl hw ρ W R v ∧
      v.ctl = u.ctl ∧ Ready b ⟨q :: A.answered, A.asked⟩ v.ref ∧ (shownAnswer v.ref 0 q).map Msg.payload = some w := by
  have ho : OutsideStep decl hw hw.confined hw.faults hw.crashes u.ref (.recv 0 ⟨q, decl.qlabel q, w⟩) :=
    ⟨by rw [hu.world.started]; rfl, rfl, hw', fun h => absurd (hc.random q) h⟩
  have hs := CStep.env (code := code) (ctl' := u.ctl) ho ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩
  obtain ⟨h1, h2, h3⟩ := outside_world hu.world hc ho nofun nofun
  have hg := Goes.step hs (fun h => by rcases h with h | h <;> cases h) (.refl _)
  obtain ⟨h4, h5⟩ := hb.past.recv ⟨q, decl.qlabel q, w⟩
  exact ⟨_, hg, .answer hs hi hq hu.ended (.refl _), hu.near hn (D := fun _ => False) ⟨h1, congrFun h3 0, h2,
      outside_firm hu.world hc ho nofun nofun, rfl, rfl, fun _ _ => rfl⟩ fun _ => False.elim, rfl, ⟨hb.cells, h4⟩,
    congrArg (Option.map Msg.payload) h5⟩

end Gabbro.Core.Lang.M0a
