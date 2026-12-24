module

public import Core.Trusted.Runs.ProbSecure
public import Core.Trusted.Proofs.Runs.Flow.SamePicks
public import Core.Trusted.Proofs.Memory.Found

/-
  No choice of an adversary on A is hidden but a secret payload (`SameChoice`): an instruction and a transient run are
  determined here. A step is determined by the state it starts in and by
  what `PickMatch` compares of the choice (which context acts, the base, the contents and the outcome of an
  allocation, a fault, the script of a transient run, what a crash leaves), by the result a comparison tells, and by the
  payloads of answers and outside writes, which `pickOf` hides only where their label does not flow to the observer.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw}

/-- Two controls agree on everything but labels: address, numbers, handles and messages. -/
def Ctl.SameData (l m : Ctl) : Prop := l.pc = m.pc ∧ l.reg = m.reg ∧ l.cap = m.cap ∧ l.msg = m.msg

theorem Ctl.SameData.rfl {l : Ctl} : l.SameData l := ⟨_root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl⟩

theorem Ctl.SameData.view {l m : Ctl} (h : l.SameData m) (s : State) (i : Instr) : ctlView s l i = ctlView s m i := by
  obtain ⟨pc, reg, cap, msg, _, _, _, _, _, _⟩ := l
  obtain ⟨pc', reg', cap', msg', _, _, _, _, _, _⟩ := m
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases h1; cases h2; cases h3; cases h4
  cases i <;> exact _root_.rfl

theorem Ctl.SameData.touch {l m l' m' : Ctl} (h : l.SameData m) (h' : l'.SameData m') (s : State) (i : Instr) :
    touchOf s l l' i = touchOf s m m' i := by
  have hv := h.view s i
  have h1 : touchAddr l i = touchAddr m i := congrArg View.addr hv
  have h2 : cellBases s l i = cellBases s m i := congrArg View.bases hv
  have h3 : takenPayload l' i = takenPayload m' i := by
    cases i <;> first
      | exact _root_.rfl
      | exact congrArg (fun f : Reg → Option Msg => ((f _).map (·.payload)).getD 0) h'.2.2.2
  unfold touchOf
  rw [h.1, h'.1, h.2.1, h'.2.1, h1, h2, h3]

theorem Ctl.SameData.set {l m : Ctl} (h : l.SameData m) (r : Reg) (v a b : Nat) :
    (l.set r v a).next.SameData (m.set r v b).next :=
  ⟨congrArg (· + 1) h.1, congrArg (fun f => upd f r (v % 2 ^ 64)) h.2.1, h.2.2.1, h.2.2.2⟩

theorem Ctl.SameData.found {l m : Ctl} (h : l.SameData m) {op : RmwOp Reg} {r : Reg} {v a b : Nat} {made : Bool} :
    (l.found op r v a made).next.SameData (m.found op r v b made).next :=
  have h1 := Ctl.found_rel (R := Ctl.SameData) (op := op) (r := r) (v := v) (a := a) (b := b) (made := made)
    (fun _ _ r v _ _ h => ⟨h.1, congrArg (fun f => upd f r (v % 2 ^ 64)) h.2.1, h.2.2.1, h.2.2.2⟩) h
  ⟨congrArg (· + 1) h1.1, h1.2.1, h1.2.2.1, h1.2.2.2⟩

theorem Ctl.SameData.fits {l m : Ctl} (h : l.SameData m) {s : State} {c : Ctx} {fw : List (Loc × Nat)} {ch : TChoice}
    (hf : ch.Fits code hw s c fw l) : ch.Fits code hw s c fw m := by
  obtain ⟨pc, reg, cap, msg, _, _, _, _, _, _⟩ := l
  obtain ⟨pc', reg', cap', msg', _, _, _, _, _, _⟩ := m
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases h1; cases h2; cases h3; cases h4
  cases ch <;> exact hf

theorem Ctl.SameData.symm {l m : Ctl} (h : l.SameData m) : m.SameData l :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

/-- An instruction executed twice from the same state and control does the same, where what the environment decides of
    it is the same: the base, the outcome and the contents of an allocation, the outcome of a start, the result a
    comparison tells. -/
theorem Exec.determined {s : State} {c : Ctx} {l l₁ l₂ : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr}
    {r₁ r₂ : Option Step} {v₁ v₂ rd₁ rd₂ : Bool} {d₁ d₂ e₁ e₂ w₁ w₂ : Nat} (h₁ : Exec hw s c l d tl i r₁ l₁)
    (h₂ : Exec hw s c l d tl i r₂ l₂)
    (hb : ∀ x y, allocBase (some (.act c r₁ v₁ d₁ e₁ w₁ rd₁)) = some x →
      allocBase (some (.act c r₂ v₂ d₂ e₂ w₂ rd₂)) = some y → x = y)
    (ho : ∀ x y, allocOutcome (some (.act c r₁ v₁ d₁ e₁ w₁ rd₁)) = some x →
      allocOutcome (some (.act c r₂ v₂ d₂ e₂ w₂ rd₂)) = some y → x = y)
    (hc : ∀ x y, allocContent (some (.act c r₁ v₁ d₁ e₁ w₁ rd₁)) = some x →
      allocContent (some (.act c r₂ v₂ d₂ e₂ w₂ rd₂)) = some y → x = y)
    (ht : ∀ x y, toldOf (some (.act c r₁ v₁ d₁ e₁ w₁ rd₁)) = some x →
      toldOf (some (.act c r₂ v₂ d₂ e₂ w₂ rd₂)) = some y → x = y) : r₁ = r₂ ∧ l₁ = l₂ := by
  have told : ∀ {op : RmwOp Reg}, op.exch true = some (some true) → ∀ g, (op.exch g).join.map (!·) = some !g :=
    fun h g => by rw [RmwOp.exch_told h g]; rfl
  cases h₁ <;> cases h₂ <;> first
    | exact ⟨rfl, rfl⟩
    | exact absurd ‹l.reg _ = 0› ‹l.reg _ ≠ 0›
    | (cases ho _ _ rfl rfl; done)
    | (cases hc _ _ rfl rfl; done)
    | (cases hc _ _ rfl rfl; cases hb _ _ rfl rfl; exact ⟨rfl, rfl⟩)
    | (exact absurd (Eq.trans (Eq.symm ‹s.ticket _ _ = none›) ‹s.ticket _ _ = some _›) (fun h => nomatch h))
    | skip
  case clock.clock r v h v' h' =>
    have : v = v' := h.trans h'.symm
    subst this
    exact ⟨rfl, rfl⟩
  case rmw.rmw h _ h' =>
    cases h.symm.trans h'
    exact ⟨rfl, rfl⟩
  case rmw.rmwFail h g h' =>
    cases g with
    | false => cases h.symm.trans h'
    | true => cases ho true false (told h' false) (told h' true)
  case rmwFail.rmw g h' _ h =>
    cases g with
    | false => cases h.symm.trans h'
    | true => cases ho false true (told h' true) (told h' false)
  case rmwFail.rmwFail g h g' h' =>
    cases g <;> cases g' <;> first
      | exact ⟨rfl, rfl⟩
      | cases ho true false (told h' false) (told h' true)
      | cases ho false true (told h true) (told h false)
  case ctEq.ctEq r a b v hv h v' hv' h' =>
    have : v = v' := by
      by_cases h0 : hw.reveals c = 0
      · exact (h (Or.inr h0)).trans (h' (Or.inr h0)).symm
      · refine ht v v' ?_ ?_ <;> simp only [toldOf, if_neg h0]
    subst this
    exact ⟨rfl, rfl⟩

/-- An instruction of a transient run does the same from two controls that differ in labels only, and forwards the same
    stores. -/
theorem Exec.sameData {s : State} {c : Ctx} {l m l₁ l₂ : Ctl} (hs : l.SameData m) {d : Nat} {tl : List (Ctx × Nat)}
    {i : Instr} {r₁ r₂ : Option Step} {b f : Bool} (hi : i.transient b f = true) (hcl : ∀ cr, i ≠ .clock cr)
    (hf₁ : r₁.any Step.refused = false) (hf₂ : r₂.any Step.refused = false)
    (h₁ : Exec { hw with freeTold := false } s c l d tl i r₁ l₁)
    (h₂ : Exec { hw with freeTold := false } s c m d tl i r₂ l₂) :
    l₁.SameData l₂ ∧ Step.stores r₁ = Step.stores r₂ := by
  obtain ⟨pc, reg, cap, msg, _, _, _, _, _, _⟩ := l
  obtain ⟨pc', reg', cap', msg', _, _, _, _, _, _⟩ := m
  obtain ⟨h1, h2, h3, h4⟩ := hs
  cases h1; cases h2; cases h3; cases h4
  cases h₁ <;> cases h₂ <;> first
    | exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    | exact absurd ‹reg _ = 0› ‹reg _ ≠ 0›
    | (cases hi; done)
    | (cases hf₁; done)
    | (cases hf₂; done)
    | exact (hcl _ rfl).elim
    | (exact absurd (Eq.trans (Eq.symm ‹s.ticket _ _ = none›) ‹s.ticket _ _ = some _›) (fun h => nomatch h))
    | skip
  case rmw.rmw h _ h' =>
    cases h.symm.trans h'
    exact ⟨Ctl.SameData.found (by exact ⟨rfl, rfl, rfl, rfl⟩), rfl⟩
  case rmw.rmwFail h _ h' => cases h.symm.trans (RmwOp.fails hf₂ h')
  case rmwFail.rmw _ h' _ h => cases h.symm.trans (RmwOp.fails hf₁ h')
  case rmwFail.rmwFail => exact ⟨Ctl.SameData.found (by exact ⟨rfl, rfl, rfl, rfl⟩), rfl⟩
  case ctEq.ctEq r a b v hv h v' hv' h' =>
    have : v = v' := (h (Or.inl rfl)).trans (h' (Or.inl rfl)).symm
    subst this
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- A transient run is determined by its script and by where it starts, labels aside: no choice of it is left out of
    the script. -/
theorem Transient.determined {s : State} {c : Ctx} {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)}
    {n w w₁ ds₁ : Nat} {l : Ctl} {sc : List TChoice} (h : Transient code hw s c tl done fw n l w w₁ ds₁ sc) :
    ∀ {m : Ctl} {k w₂ ds₂ : Nat}, l.SameData m → Transient code hw s c tl done fw k m w w₂ ds₂ sc →
      n = k ∧ w₁ = w₂ ∧ ds₁ = ds₂ := by
  induction h with
  | stop =>
    intro m k w₂ ds₂ hs h₂
    cases h₂
    exact ⟨rfl, rfl, rfl⟩
  | squash hn =>
    intro m k w₂ ds₂ hs h₂
    have hn' := fun hf => hn (hs.symm.fits hf)
    cases h₂ with
    | squash => exact ⟨rfl, rfl, rfl⟩
    | step hi ht hp => exact (hn' ⟨_, hi, ht, hp⟩).elim
    | clock hi ht hp => exact (hn' ⟨_, hi, ht, hp⟩).elim
    | stale i hi hg hb => exact (hn' ⟨_, _, _, _, _, _, _, _, _, _, hi, hb, hg⟩).elim
    | redirect pc' hr => exact (hn' hr).elim
    | forward i hi hf hg => exact (hn' ⟨_, _, _, _, _, _, _, _, hi, hf, hg⟩).elim
    | pass hi hp => exact (hn' ⟨_, hi, hp⟩).elim
    | alloc base hi => exact (hn' (Or.inl ⟨_, _, _, _, _, _, _, hi⟩)).elim
    | allocS base hi => exact (hn' (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, hi⟩))).elim
    | allocP base hi => exact (hn' (Or.inr (Or.inr ⟨_, _, _, _, _, hi⟩))).elim
    | current a hi hg => exact (hn' ⟨⟨_, _, _, _, _, _, hi⟩, hg⟩).elim
    | regSample c' rr hi hg => exact (hn' ⟨⟨_, _, _, _, _, _, hi⟩, hg⟩).elim
    | @divStale _ _ _ _ _ _ _ o r a b _ _ _ c' rr hi ho hg =>
      have hd : ∃ r a b, code.instr m.pc = some (.arith .div r a b) ∨ code.instr m.pc = some (.arith .mod r a b) := by
        rcases ho with rfl | rfl
        · exact ⟨_, _, _, Or.inl hi⟩
        · exact ⟨_, _, _, Or.inr hi⟩
      exact (hn' ⟨hd, hg⟩).elim
  | @step done fw n l l' w w' ds i r sc hi ht hp hc hsf he _ ih =>
    intro m k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (hs.fits ⟨_, hi, ht, hp⟩)).elim
    | clock hi' => exact (hc _ (Option.some.inj (hi.symm.trans ((congrArg code.instr hs.1).trans hi')))).elim
    | step hi' ht' hp' hc' hsf' he' h₂ =>
      cases Option.some.inj (hi.symm.trans ((congrArg code.instr hs.1).trans hi'))
      rw [← hs.view] at he' h₂
      obtain ⟨hd, hst⟩ := Exec.sameData hs ht hc hsf hsf' he he'
      rw [← hst, ← hs.touch hd] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih hd h₂
      exact ⟨rfl, rfl, by rw [hs.view]⟩
  | @clock done fw n l w w' ds cr v sc hi ht hp hv _ ih =>
    intro m k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (hs.fits ⟨_, hi, ht, hp⟩)).elim
    | step hi' _ _ hc' =>
      exact (hc' _ (Option.some.inj (hi'.symm.trans ((congrArg code.instr hs.1).symm.trans hi)))).elim
    | @clock _ _ _ _ _ _ _ cr' v' _ hi' _ _ hv' h₂ =>
      cases Option.some.inj (hi.symm.trans ((congrArg code.instr hs.1).trans hi'))
      have : v = v' := hv.trans hv'.symm
      subst this
      have hd := hs.set cr v 0 0
      rw [← hs.view, ← hs.touch hd] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih hd h₂
      exact ⟨rfl, rfl, by rw [hs.view]⟩
  | @stale done fw n l w w' ds r k₀ off order ty v lb width f c' a' sc i hi hg hb _ ih =>
    intro m k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (hs.fits ⟨_, _, _, _, _, _, _, _, _, _, hi, hb, hg⟩)).elim
    | stale _ hi' _ hb' h₂ =>
      cases Option.some.inj (hi.symm.trans ((congrArg code.instr hs.1).trans hi'))
      cases Option.some.inj (hb.symm.trans hb')
      have hd := hs.set r ((width.bytes l.reg).get v) lb ‹_›
      rw [← hs.2.1, ← hs.view, ← hs.touch hd] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih hd h₂
      exact ⟨rfl, rfl, by rw [hs.view]⟩
  | redirect pc' hr _ ih =>
    intro m k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (hs.fits hr)).elim
    | redirect _ _ h₂ => exact ih (m := { m with pc := pc' }) ⟨rfl, hs.2⟩ h₂
  | @forward done fw n l w w' ds r k₀ off order ty v lb width a' sc i hi hf hg _ ih =>
    intro m k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (hs.fits ⟨_, _, _, _, _, _, _, _, hi, hf, hg⟩)).elim
    | forward _ hi' hf' _ h₂ =>
      cases Option.some.inj (hi.symm.trans ((congrArg code.instr hs.1).trans hi'))
      cases Option.some.inj (hf.symm.trans hf')
      have hd := hs.set r ((width.bytes l.reg).get v) lb ‹_›
      rw [← hs.2.1, ← hs.view, ← hs.touch hd] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih hd h₂
      exact ⟨rfl, rfl, by rw [hs.view]⟩
  | @pass done fw n l w w' ds i sc hi hp _ ih =>
    intro m k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (hs.fits ⟨_, hi, hp⟩)).elim
    | pass hi' _ h₂ =>
      cases Option.some.inj (hi.symm.trans ((congrArg code.instr hs.1).trans hi'))
      have hd : l.next.SameData m.next := ⟨congrArg (· + 1) hs.1, hs.2⟩
      rw [← hs.view, ← hs.touch hd] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih hd h₂
      exact ⟨rfl, rfl, by rw [hs.view]⟩
  | @alloc done fw n l w w' ds k₀ size label kind purpose layout exec sc base hi _ ih =>
    intro m k w₂ ds₂ hs h₂
    have hj := (congrArg code.instr hs.1).symm.trans hi
    cases h₂ with
    | squash hn => exact (hn (hs.fits (Or.inl ⟨_, _, _, _, _, _, _, hi⟩))).elim
    | allocS _ hi' => cases Option.some.inj (hj.symm.trans hi')
    | allocP _ hi' => cases Option.some.inj (hj.symm.trans hi')
    | alloc _ hi' h₂ =>
      cases Option.some.inj (hj.symm.trans hi')
      have hd : (l.withCap k₀ ⟨base, 0, true⟩).SameData (m.withCap k₀ ⟨base, 0, true⟩) :=
        ⟨congrArg (· + 1) hs.1, hs.2.1, congrArg (fun f => upd f k₀ _) hs.2.2.1, hs.2.2.2⟩
      rw [← hs.view, ← hs.touch hd] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih hd h₂
      exact ⟨rfl, rfl, by rw [hs.view]⟩
  | @allocS done fw n l w w' ds k₀ st size label kind purpose layout exec sc base hi _ ih =>
    intro m k w₂ ds₂ hs h₂
    have hj := (congrArg code.instr hs.1).symm.trans hi
    cases h₂ with
    | squash hn => exact (hn (hs.fits (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, hi⟩)))).elim
    | alloc _ hi' => cases Option.some.inj (hj.symm.trans hi')
    | allocP _ hi' => cases Option.some.inj (hj.symm.trans hi')
    | allocS _ hi' h₂ =>
      cases Option.some.inj (hj.symm.trans hi')
      have hd : ((l.withCap k₀ ⟨base, 0, true⟩).set st 1 0).SameData ((m.withCap k₀ ⟨base, 0, true⟩).set st 1 0) :=
        ⟨congrArg (· + 1) hs.1, congrArg (fun f => upd f st _) hs.2.1, congrArg (fun f => upd f k₀ _) hs.2.2.1,
          hs.2.2.2⟩
      rw [← hs.view, ← hs.touch hd] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih hd h₂
      exact ⟨rfl, rfl, by rw [hs.view]⟩
  | @allocP done fw n l w w' ds k₀ st pages label purpose sc base hi _ ih =>
    intro m k w₂ ds₂ hs h₂
    have hj := (congrArg code.instr hs.1).symm.trans hi
    cases h₂ with
    | squash hn => exact (hn (hs.fits (Or.inr (Or.inr ⟨_, _, _, _, _, hi⟩)))).elim
    | alloc _ hi' => cases Option.some.inj (hj.symm.trans hi')
    | allocS _ hi' => cases Option.some.inj (hj.symm.trans hi')
    | allocP _ hi' h₂ =>
      cases Option.some.inj (hj.symm.trans hi')
      have hd : ((l.withCap k₀ ⟨base, 0, true⟩).set st 1 0).SameData ((m.withCap k₀ ⟨base, 0, true⟩).set st 1 0) :=
        ⟨congrArg (· + 1) hs.1, congrArg (fun f => upd f st _) hs.2.1, congrArg (fun f => upd f k₀ _) hs.2.2.1,
          hs.2.2.2⟩
      rw [← hs.view, ← hs.touch hd] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih hd h₂
      exact ⟨rfl, rfl, by rw [hs.view]⟩
  | @current done fw n l w w' ds r k₀ off order ty lb width sc a hi hg _ ih =>
    intro m k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (hs.fits ⟨⟨_, _, _, _, _, _, hi⟩, hg⟩)).elim
    | current _ hi' _ h₂ =>
      cases Option.some.inj (hi.symm.trans ((congrArg code.instr hs.1).trans hi'))
      have hd := hs.set r ((width.bytes l.reg).get (s.word a)) lb ‹_›
      rw [← hs.2.1, ← hs.view, ← hs.touch hd] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih hd h₂
      exact ⟨rfl, rfl, by rw [hs.view]⟩
  | @regSample done fw n l w w' ds r k₀ off order ty v lb width sc c' rr hi hg hv _ _ ih =>
    intro m k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (hs.fits ⟨⟨_, _, _, _, _, _, hi⟩, hg⟩)).elim
    | regSample _ _ hi' _ hv' hl' h₂ =>
      cases Option.some.inj (hi.symm.trans ((congrArg code.instr hs.1).trans hi'))
      subst hv hv' hl'
      have hd := hs.set r (s.regOf c' rr).1 lb (s.regOf c' rr).2
      rw [← hs.view, ← hs.touch hd] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih hd h₂
      exact ⟨rfl, rfl, by rw [hs.view]⟩
  | @divStale done fw n l w w' ds o r a b v lb sc c' rr hi ho hg hv _ _ ih =>
    intro m k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn =>
      have hd : ∃ r a b, code.instr l.pc = some (.arith .div r a b) ∨ code.instr l.pc = some (.arith .mod r a b) := by
        rcases ho with rfl | rfl
        · exact ⟨_, _, _, Or.inl hi⟩
        · exact ⟨_, _, _, Or.inr hi⟩
      exact (hn (hs.fits ⟨hd, hg⟩)).elim
    | divStale _ _ hi' _ _ hv' _ h₂ =>
      cases Option.some.inj (hi.symm.trans ((congrArg code.instr hs.1).trans hi'))
      subst hv hv'
      have hd := hs.set r (c'.elim rr fun k => (s.regOf k rr).1) lb ‹_›
      rw [← hs.view, ← hs.touch hd] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih hd h₂
      exact ⟨rfl, rfl, by rw [hs.view]⟩

end Gabbro.Core.Ref
