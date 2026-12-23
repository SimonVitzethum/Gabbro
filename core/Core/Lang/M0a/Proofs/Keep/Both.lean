module

public import Core.Lang.M0a.Machine

/-
  The runs of a block and the runs of its lines match, both ways: the same exchanges, and ends that meet. One rule for
  each way the runs of a form are built from those of its parts.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- Two ends of one kind, with `J` between the values and the registers where the block comes to its end. -/
def Meets (J : Vals → Regs → Prop) : Outcome → End → Prop
  | .fin s, .fin R => J s R
  | .ret, .ret | .cut _, .cut | .wrong, .wrong => True
  | _, _ => False

/-- Each run of the one has a run of the other with the same exchanges, and their ends meet. -/
structure Both (P : List Exchange → Outcome → Prop) (Q : List Exchange → End → Prop) (J : Vals → Regs → Prop) :
    Prop where
  there : ∀ tr o, P tr o → ∃ e, Q tr e ∧ Meets J o e
  back : ∀ tr e, Q tr e → ∃ o, P tr o ∧ Meets J o e

variable {P P' : List Exchange → Outcome → Prop} {Q Q' : List Exchange → End → Prop} {J J' : Vals → Regs → Prop}

theorem Meets.mono {o : Outcome} {e : End} (h : Meets J o e) (hj : ∀ s R, J s R → J' s R) : Meets J' o e := by
  cases o <;> cases e <;> first | exact h | exact hj _ _ h

theorem Meets.stops {o : Outcome} {e : End} (h : Meets J o e) (ho : o.stops ∨ e.stops) :
    Meets J' o e ∧ o.stops ∧ e.stops := by
  cases o <;> cases e <;> first
    | exact h.elim
    | exact ⟨trivial, trivial, trivial⟩
    | exact (ho.elim id id).elim

theorem Meets.fin {s : Vals} {e : End} (h : Meets J (.fin s) e) : ∃ R, e = .fin R ∧ J s R := by
  cases e <;> first | exact ⟨_, rfl, h⟩ | exact h.elim

theorem Meets.fin' {o : Outcome} {R : Regs} (h : Meets J o (.fin R)) : ∃ s, o = .fin s ∧ J s R := by
  cases o <;> first | exact ⟨_, rfl, h⟩ | exact h.elim

theorem Both.mono (h : Both P Q J) (hj : ∀ s R, J s R → J' s R) : Both P Q J' :=
  ⟨fun tr o hp => let ⟨e, h1, h2⟩ := h.there tr o hp; ⟨e, h1, h2.mono hj⟩,
    fun tr e hq => let ⟨o, h1, h2⟩ := h.back tr e hq; ⟨o, h1, h2.mono hj⟩⟩

theorem Both.congr (h : Both P Q J) (hp : ∀ tr o, P' tr o ↔ P tr o) (hq : ∀ tr e, Q' tr e ↔ Q tr e) : Both P' Q' J :=
  ⟨fun tr o h' => let ⟨e, h1, h2⟩ := h.there tr o ((hp tr o).mp h'); ⟨e, (hq tr e).mpr h1, h2⟩,
    fun tr e h' => let ⟨o, h1, h2⟩ := h.back tr e ((hq tr e).mp h'); ⟨o, (hp tr o).mpr h1, h2⟩⟩

/-- The run is watched only before its first statement, with the values `s`, or it goes on as `P`. -/
def First (s : Vals) (P : List Exchange → Outcome → Prop) (tr : List Exchange) (o : Outcome) : Prop :=
  (tr = [] ∧ o = .cut s) ∨ P tr o

/-- A statement that has no part in the exchanges. -/
theorem Both.step {s : Vals} (h : Both P Q J) (hc : Q [] .cut) (hp : ∀ tr o, P' tr o ↔ First s P tr o)
    (hq : ∀ tr e, Q' tr e ↔ Q tr e) : Both P' Q' J := by
  refine Both.congr (P := First s P) ⟨?_, fun tr e h' => ?_⟩ hp hq
  · rintro tr o (⟨rfl, rfl⟩ | h')
    · exact ⟨_, hc, trivial⟩
    · exact h.there tr o h'
  · obtain ⟨o, h1, h2⟩ := h.back tr e h'
    exact ⟨o, .inr h1, h2⟩

theorem Both.or (h : Both P Q J) (h' : Both P' Q' J) :
    Both (fun tr o => P tr o ∨ P' tr o) (fun tr e => Q tr e ∨ Q' tr e) J := by
  constructor
  · intro tr o hp
    rcases hp with hp | hp
    · obtain ⟨e, h1, h2⟩ := h.there tr o hp
      exact ⟨e, .inl h1, h2⟩
    · obtain ⟨e, h1, h2⟩ := h'.there tr o hp
      exact ⟨e, .inr h1, h2⟩
  · intro tr e hq
    rcases hq with hq | hq
    · obtain ⟨o, h1, h2⟩ := h.back tr e hq
      exact ⟨o, .inl h1, h2⟩
    · obtain ⟨o, h1, h2⟩ := h'.back tr e hq
      exact ⟨o, .inr h1, h2⟩

/-- Watched up to here, or the exchange `x` and then a run of `P`. -/
def Pre {ω : Type} (cut : ω) (x : Exchange) (P : List Exchange → ω → Prop) (tr : List Exchange) (o : ω) : Prop :=
  (tr = [] ∧ o = cut) ∨ ∃ tr', tr = x :: tr' ∧ P tr' o

theorem pre_iff {ω : Type} {cut : ω} {x : Exchange} {P P' : List Exchange → ω → Prop} (h : ∀ tr o, P' tr o ↔ P tr o)
    {tr : List Exchange} {o : ω} : Pre cut x P' tr o ↔ Pre cut x P tr o :=
  or_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl (h _ _))

theorem Both.pre {s : Vals} (h : Both P Q J) (x : Exchange) : Both (Pre (.cut s) x P) (Pre .cut x Q) J := by
  constructor
  · rintro tr o (⟨rfl, rfl⟩ | ⟨tr', rfl, hp⟩)
    · exact ⟨.cut, .inl ⟨rfl, rfl⟩, trivial⟩
    · obtain ⟨e, h1, h2⟩ := h.there tr' o hp
      exact ⟨e, .inr ⟨tr', rfl, h1⟩, h2⟩
  · rintro tr e (⟨rfl, rfl⟩ | ⟨tr', rfl, hp⟩)
    · exact ⟨.cut _, .inl ⟨rfl, rfl⟩, trivial⟩
    · obtain ⟨o, h1, h2⟩ := h.back tr' e hp
      exact ⟨o, .inr ⟨tr', rfl, h1⟩, h2⟩

/-- A run of `P` to its end and then one of `K`, or a run of `P` that stops. -/
def Seq {σ ω : Type} (fin : σ → ω) (stops : ω → Prop) (P : List Exchange → ω → Prop)
    (K : σ → List Exchange → ω → Prop) (tr : List Exchange) (o : ω) : Prop :=
  (∃ t t' s, tr = t ++ t' ∧ P t (fin s) ∧ K s t' o) ∨ P tr o ∧ stops o

/-- Two blocks one after the other. -/
abbrev Seqs := Seq Outcome.fin Outcome.stops
/-- Two trees one after the other. -/
abbrev Seqt := Seq End.fin End.stops

theorem Both.seq {K : Vals → List Exchange → Outcome → Prop} {L : Regs → List Exchange → End → Prop}
    (h : Both P Q J) (hk : ∀ tr s R, P tr (.fin s) → J s R → Both (K s) (L R) J') :
    Both (Seqs P K) (Seqt Q L) J' := by
  constructor
  · rintro tr o (⟨t, t', s, rfl, h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨e, h3, h4⟩ := h.there t _ h1
      obtain ⟨R, rfl, hj⟩ := h4.fin
      obtain ⟨e, h5, h6⟩ := (hk t s R h1 hj).there t' o h2
      exact ⟨e, .inl ⟨t, t', R, rfl, h3, h5⟩, h6⟩
    · obtain ⟨e, h3, h4⟩ := h.there tr o h1
      obtain ⟨h5, _, h6⟩ := h4.stops (J' := J') (.inl h2)
      exact ⟨e, .inr ⟨h3, h6⟩, h5⟩
  · rintro tr e (⟨t, t', R, rfl, h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨o, h3, h4⟩ := h.back t _ h1
      obtain ⟨s, rfl, hj⟩ := h4.fin'
      obtain ⟨o, h5, h6⟩ := (hk t s R h3 hj).back t' e h2
      exact ⟨o, .inl ⟨t, t', s, rfl, h3, h5⟩, h6⟩
    · obtain ⟨o, h3, h4⟩ := h.back tr e h1
      obtain ⟨h5, h6, _⟩ := h4.stops (J' := J') (.inr h2)
      exact ⟨o, .inr ⟨h3, h6⟩, h5⟩

/-- A block that never comes to its end: what follows its lines is not reached. -/
theorem Both.never (h : Both P Q J) (hn : ∀ tr s, ¬ P tr (.fin s)) (L : Regs → List Exchange → End → Prop) :
    Both P (Seqt Q L) J' := by
  constructor
  · intro tr o hp
    obtain ⟨e, h1, h2⟩ := h.there tr o hp
    have hs : o.stops := by
      cases o with
      | fin s => exact absurd hp (hn tr s)
      | _ => trivial
    obtain ⟨h3, _, h4⟩ := h2.stops (J' := J') (.inl hs)
    exact ⟨e, .inr ⟨h1, h4⟩, h3⟩
  · rintro tr e (⟨t, t', R, rfl, h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨o, h3, h4⟩ := h.back t _ h1
      obtain ⟨s, rfl, _⟩ := h4.fin'
      exact absurd h3 (hn t s)
    · obtain ⟨o, h3, h4⟩ := h.back tr e h1
      exact ⟨o, h3, (h4.stops (.inr h2)).1⟩

/-- At most `m` looks for the answer to `q`: watched up to one of them, an answer at one of them and on with `A`, or
    none and on with `B`. -/
def Looks {ω : Type} (cut : ω) (q m : Nat) (A : Nat → List Exchange → ω → Prop) (B : List Exchange → ω → Prop)
    (tr : List Exchange) (o : ω) : Prop :=
  (∃ j, j ≤ m ∧ tr = missed q j ∧ o = cut) ∨
    (∃ j w t, j < m ∧ w < wordBound ∧ tr = missed q j ++ .look q (some w) :: t ∧ A w t o) ∨
    ∃ t, tr = missed q m ++ t ∧ B t o

theorem Both.looks {A : Nat → List Exchange → Outcome → Prop} {A' : Nat → List Exchange → End → Prop} {q m : Nat}
    {s : Vals}
    (ha : ∀ w, w < wordBound → Both (A w) (A' w) J) (hb : Both P Q J) :
    Both (Looks (.cut s) q m A P) (Looks .cut q m A' Q) J := by
  constructor
  · rintro tr o (⟨j, hj, rfl, rfl⟩ | ⟨j, w, t, hj, hw, rfl, h⟩ | ⟨t, rfl, h⟩)
    · exact ⟨.cut, .inl ⟨j, hj, rfl, rfl⟩, trivial⟩
    · obtain ⟨e, h1, h2⟩ := (ha w hw).there t o h
      exact ⟨e, .inr (.inl ⟨j, w, t, hj, hw, rfl, h1⟩), h2⟩
    · obtain ⟨e, h1, h2⟩ := hb.there t o h
      exact ⟨e, .inr (.inr ⟨t, rfl, h1⟩), h2⟩
  · rintro tr o (⟨j, hj, rfl, rfl⟩ | ⟨j, w, t, hj, hw, rfl, h⟩ | ⟨t, rfl, h⟩)
    · exact ⟨.cut _, .inl ⟨j, hj, rfl, rfl⟩, trivial⟩
    · obtain ⟨e, h1, h2⟩ := (ha w hw).back t o h
      exact ⟨e, .inr (.inl ⟨j, w, t, hj, hw, rfl, h1⟩), h2⟩
    · obtain ⟨e, h1, h2⟩ := hb.back t o h
      exact ⟨e, .inr (.inr ⟨t, rfl, h1⟩), h2⟩

end Gabbro.Core.Lang.M0a
