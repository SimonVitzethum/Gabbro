module

public import Core.Trusted.Proofs.Runs.Flow.Same.Below
public import Core.Trusted.Proofs.AB.Run.DomainDet
public import Core.Trusted.Proofs.Axiomatic.Flow
public import Core.Trusted.Proofs.Asked
public import Core.Trusted.Proofs.Runs.Flow.DeterminedB

/-
  Two executions of B that are the same below an event of one context (`Into`): the context comes to the event with the
  same domain, the same answers and the same labels in both, whatever the event is.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- What holds of an execution on hardware that zeroes what it creates, where a context is started once in a start. -/
structure Settled (x : Execution) : Prop where
  wf : x.WellFormed
  /-- No creation leaves old contents behind (row 31). -/
  zeroed : ∀ k c b s g o l kd p d ly shp ct, x.event k ≠ some (.allocFresh c b s g o l kd p d ly shp ct)
  freshGen : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
    x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
    x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) → False
  spawns : ∀ i j c₁ c₂ c' d₁ d₂, x.event i = some (.spawn c₁ c' d₁) → x.event j = some (.spawn c₂ c' d₂) → i ≠ j →
    x.CrashBetween i j ∨ x.CrashBetween j i

namespace Settled

variable {x : Execution} (S : Settled x)
include S

theorem irr (j : Nat) : ¬ Hb x j j := fun h => Nat.lt_irrefl _ (S.wf.hbForward _ _ h)

theorem domain {c i d d' : Nat} (h : x.DomainAt c i d) (h' : x.DomainAt c i d') : d = d' :=
  AB.domainAt_unique_of_spawnCrash S.wf S.spawns h h'

theorem domainDet {c i d : Nat} (h : x.DomainAt c i d) : x.domainAtDet c i = d :=
  S.domain (domainAtDet_domainAt S.wf c i) h

theorem wordLabel (i l lb : Nat) : x.wordLabel i l lb = lb := by
  rw [Execution.wordLabel, if_neg]
  rintro ⟨u, ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩, _⟩
  exact S.zeroed _ _ _ _ _ _ _ _ _ _ _ _ _ h

theorem created {a a' b s s' g o o' l l' p p' : Nat} {k k' : CellKind} (h : x.Created a b s g o l k p)
    (h' : x.Created a' b s' g o' l' k' p') : a = a' ∧ l = l' := by
  rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩
  · rcases h' with ⟨_, _, _, _, h'⟩ | ⟨_, _, _, _, _, h'⟩
    · have ha : a = a' := Decidable.byContradiction fun hn =>
        S.freshGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn h h'
      subst ha
      cases h.symm.trans h'
      exact ⟨rfl, rfl⟩
    · exact (S.zeroed _ _ _ _ _ _ _ _ _ _ _ _ _ h').elim
  · exact (S.zeroed _ _ _ _ _ _ _ _ _ _ _ _ _ h).elim

end Settled

/-- The events that lead to every later event of the context `c`: its own, every crash and every start of it. -/
def Ev.LeadsTo (c : Ctx) (e : Ev) : Prop :=
  (e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm ∨ ∃ c₀ d, e = .spawn c₀ c d

/-- The index `i` is an event of the context `c`. -/
def Execution.OwnAt (x : Execution) (c : Ctx) (i : Nat) : Prop := ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false

theorem Execution.OwnAt.po {x : Execution} (hx : x.WellFormed) {c i j : Nat} (h : x.OwnAt c i) (hji : j < i) {e : Ev}
    (he : x.event j = some e) (hc : e.ctx = c) (hh : e.ofHw = false) : x.po j i := by
  obtain ⟨e', h1, h2, h3⟩ := h
  rcases hx.poTotal j i e e' (Nat.ne_of_lt hji) he h1 (hc.trans h2.symm) hh h3 with h4 | h4
  · exact h4
  · exact absurd (hx.hbForward _ _ (.po h4)) (Nat.lt_asymm hji)

theorem Execution.OwnAt.hb {x : Execution} (hx : x.WellFormed) {c i j : Nat} (h : x.OwnAt c i) (hji : j < i) {e : Ev}
    (he : x.event j = some e) (hc : e.LeadsTo c) : Hb x j i := by
  rcases hc with ⟨h1, h2⟩ | hc | hc | ⟨c₀, d, hc⟩
  · exact .po (h.po hx hji he h1 h2)
  · obtain ⟨e', h1, _⟩ := h
    exact hx.crashOut j i (Or.inl (hc ▸ he)) ⟨e', h1⟩ hji
  · obtain ⟨e', h1, _⟩ := h
    exact hx.crashOut j i (Or.inr (hc ▸ he)) ⟨e', h1⟩ hji
  · obtain ⟨e', h1, h2, h3⟩ := h
    exact .sw (Or.inr (Or.inr (Or.inl ⟨c₀, c, d, e', hji, hc ▸ he, h1, h2, h3⟩)))

/-- `x` and `y` are the same below the event `i` of the context `c` in both, which records the same in both. -/
structure Into (x y : Execution) (c i : Nat) : Prop extends Below x y i where
  sx : Settled x
  sy : Settled y
  ox : x.OwnAt c i
  oy : y.OwnAt c i
  free : ∀ k, k ≤ i → y.free k = x.free k

namespace Into

variable {x y : Execution} {c i : Nat}

theorem symm (R : Into x y c i) : Into y x c i :=
  { R.toBelow.symm with sx := R.sy, sy := R.sx, ox := R.oy, oy := R.ox, free := fun k h => (R.free k h).symm }

variable (R : Into x y c i)
include R

theorem ltx {j : Nat} (h : Hb x j i) : j < i := R.sx.wf.hbForward _ _ h

theorem old {j : Nat} {e : Ev} (hj : j < i) (h : x.event j = some e) : y.event j = some e := (R.event j hj).trans h

theorem hby {j : Nat} {e : Ev} (hj : j < i) (h : x.event j = some e) (hc : e.LeadsTo c) : Hb y j i :=
  R.oy.hb R.sy.wf hj (R.old hj h) hc

theorem poy {j : Nat} {e : Ev} (h1 : x.po j i) (h : x.event j = some e) (hc : e.ctx = c) (hh : e.ofHw = false) :
    y.po j i :=
  R.oy.po R.sy.wf (R.ltx (.po h1)) (R.old (R.ltx (.po h1)) h) hc hh

theorem crashBetween {j : Nat} (h : x.CrashBetween j i) : y.CrashBetween j i := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have hk := R.ltx h3
  refine ⟨k, R.crash hk h1, (R.hb j k hk).mpr h2, ?_⟩
  rcases h1 with h1 | h1
  · exact R.hby hk h1 (Or.inr (Or.inl rfl))
  · exact R.hby hk h1 (Or.inr (Or.inr (Or.inl rfl)))

theorem startDomainAt {d : Nat} (h : x.StartDomainAt c i d) : y.StartDomainAt c i d := by
  have R' := R.symm
  have hs : ∀ c₀ d, Ev.LeadsTo c (.spawn c₀ c d) := fun c₀ d => Or.inr (Or.inr (Or.inr ⟨c₀, d, rfl⟩))
  rcases h with ⟨s, c0, h1, h2, h3⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨s, c0, R.old (R.ltx h2) h1, R.hby (R.ltx h2) h1 (hs _ _), fun t c1 d' h4 h5 h6 => ?_⟩
    have ht := R'.ltx h6
    exact h3 t c1 d' (R'.old ht h4) ((R.hb s t ht).mp h5) (R'.hby ht h4 (hs _ _))
  · refine Or.inr ⟨fun s c0 d' h3 h4 => ?_, by rw [R.domain0]; exact h2⟩
    have ht := R'.ltx h4
    exact h1 s c0 d' (R'.old ht h3) (R'.hby ht h3 (hs _ _))

theorem domainAt {d : Nat} (h : x.DomainAt c i d) : y.DomainAt c i d := by
  have R' := R.symm
  rcases h with ⟨s, shp, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · have hs := R.ltx (.po h1)
    refine Or.inl ⟨s, shp, R.poy h1 h2 rfl rfl, R.old hs h2, fun h5 => h3 (R'.crashBetween h5),
      fun t d' shp h5 h6 h7 => ?_⟩
    have ht := R'.ltx (.po h6)
    exact h4 t d' shp ((R.po s t hs ht).mp h5) (R'.poy h6 h7 rfl rfl) (R'.old ht h7)
  · refine Or.inr ⟨fun s d' shp h3 h4 => ?_, R.startDomainAt h2⟩
    have hs := R'.ltx (.po h3)
    exact R.crashBetween (h1 s d' shp (R'.poy h3 h4 rfl rfl) (R'.old hs h4))

/-- The context has one domain at the event. -/
theorem domain {d d' : Nat} (h : x.DomainAt c i d) (h' : y.DomainAt c i d') : d = d' := R.sy.domain (R.domainAt h) h'

theorem domainDet : y.domainAtDet c i = x.domainAtDet c i :=
  R.sy.domainDet (R.domainAt (domainAtDet_domainAt R.sx.wf c i))

/-- Every event of a context before the event stands so too. -/
theorem prior {k : Nat} {e : Ev} (hk : k < i) (h : x.event k = some e) (hh : e.ofHw = false) : Into x y e.ctx k :=
  { R.toBelow.mono (Nat.le_of_lt hk) with
    sx := R.sx
    sy := R.sy
    ox := ⟨e, h, rfl, hh⟩
    oy := ⟨e, R.old hk h, rfl, hh⟩
    free := fun j h => R.free j (Nat.le_trans h (Nat.le_of_lt hk)) }

/-- The clock of the context goes by the same ticks in both. -/
theorem clockTicks (isolated : Nat → Bool) : y.clockTicks isolated c i = x.clockTicks isolated c i := by
  rw [clockTicks_eq, clockTicks_eq, R.domainDet]
  refine R.ticksBy (Nat.le_refl i) fun k p hk hp => ?_
  obtain ⟨e, he, hp⟩ := Option.bind_eq_some_iff.mp hp
  have he' : e.ofHw = false ∧ e.ctx = p.1 := by cases e <;> cases hp <;> exact ⟨rfl, rfl⟩
  rw [← he'.2, (R.prior hk he he'.1).domainDet]

/-- The cell of a handle has one label at the event. -/
theorem cellLabel {h : Handle} {a b : Nat} (h1 : x.CellLabel i h a) (h2 : y.CellLabel i h b) : a = b := by
  rcases h1 with ⟨p, s, o, k, u, st, h3, h4, h5, h6⟩ | ⟨h3, rfl⟩
  · rcases h2 with ⟨p', s', o', k', u', st', h3', h4', h5', h6'⟩ | ⟨h3', _⟩
    · exact (R.sy.created (R.created h3 h4) h4').2
    · exact (h3' p s o a k u st ⟨h3, R.created h3 h4, by rw [R.cellsAt (Nat.le_refl i)]; exact h5, h6⟩).elim
  · rcases h2 with ⟨p', s', o', k', u', st', h3', h4', h5', h6'⟩ | ⟨h3', rfl⟩
    · exact (h3 p' s' o' b k' u' st' ⟨h3', R.symm.created h3' h4', by
        rw [← R.cellsAt (Nat.le_refl i)]; exact h5', h6'⟩).elim
    · rfl

theorem value {l v v' : Nat} {rf : Option Nat} (hr : ∀ w, rf = some w → w < i) (h : ReadValue x l rf v)
    (h' : ReadValue y l rf v') : v = v' := by
  have h := R.readValue hr h
  cases rf with
  | none => exact Eq.trans h (Eq.symm h')
  | some w => exact Execution.UpdateValue.unique h h'

omit R in
theorem intoWhole {l old old' : Nat} {p : Bytes} {b b' : Option Nat} (hp : p = {}) (h : x.IntoWord i l p b old)
    (h' : y.IntoWord i l p b' old') : b = none ∧ b' = none := by
  unfold Execution.IntoWord at h h'
  rw [if_pos hp] at h h'
  exact ⟨h, h'⟩

theorem intoWord {l old old' : Nat} {p : Bytes} {b b' : Option Nat} (hp : p ≠ {}) (hb : b = b')
    (h : x.IntoWord i l p b old) (h' : y.IntoWord i l p b' old') : b = b' ∧ old = old' := by
  subst hb
  unfold Execution.IntoWord at h h'
  rw [if_neg hp] at h h'
  exact ⟨rfl, R.value h.2 h.1 h'.1⟩

theorem readsAt {l v v' : Nat} {rf : Option Nat} (h : ReadsAt x i l rf v) (h' : ReadsAt y i l rf v') : v = v' := by
  cases rf with
  | none => exact h.1.trans ((R.seedVal l).symm.trans h'.1.symm)
  | some w => exact (R.updateValue h.2.2.1 h.2.1).unique h'.2.1

theorem recvLeads (m : Message) : Ev.LeadsTo c (.recv c m) := Or.inl ⟨rfl, rfl⟩

/-- The authority the event may cite is one answer. -/
theorem authIdx {t : TCtl} {a : Option Reg} {j j' : Option Nat} (h : AuthIdx x c i t a j) (h' : AuthIdx y c i t a j') :
    j = j' := by
  have R' := R.symm
  cases a with
  | none => exact h.trans h'.symm
  | some q =>
      rcases h with ⟨k, m, rfl, h1, h2, h3, h4, h5⟩ | ⟨rfl, h1⟩ <;>
        rcases h' with ⟨k', m', rfl, h1', h2', h3', h4', h5'⟩ | ⟨rfl, h1'⟩
      · have hk := R.ltx h3
        have hk' := R'.ltx h3'
        rcases h5 k' m' (R'.old hk' h1') h2' (R'.hby hk' h1' (R'.recvLeads _)) fun h => h4' (R.crashBetween h) with h6
            | h6
        · rw [h6]
        · rcases h5' k m (R.old hk h1) h2 (R.hby hk h1 (R.recvLeads _)) fun h => h4 (R'.crashBetween h) with h7 | h7
          · rw [h7]
          · exact (R.sy.irr k (Hb.trans h7 ((R.hb _ _ hk).mpr h6))).elim
      · have hk := R.ltx h3
        exact (h4 (R'.crashBetween (h1' k m (R.old hk h1) h2 (R.hby hk h1 (R.recvLeads _))))).elim
      · have hk' := R'.ltx h3'
        exact (h4' (R.crashBetween (h1 k' m' (R'.old hk' h1') h2' (R'.hby hk' h1' (R'.recvLeads _))))).elim
      · rfl

omit R in
/-- An instruction that reads what arrived runs at its tick, where no answer comes. -/
theorem _root_.Gabbro.Core.Axiomatic.Silent.atTick {f : Nat → Nat → Nat} {n : Nat} {t t' : TCtl} {ins : Instr}
    (h : Silent x f c n t ins t') (hr : ins.readsArrival = true) : AtTick x c n := by
  cases h with
  | take _ _ _ _ _ _ _ _ _ _ h | takeNone _ _ _ h | pick _ _ h => exact h
  | _ => cases hr

omit R in
/-- Where an answer comes next, no instruction that reads what arrived runs: the events before its tick decide whether
    it takes the answer. -/
theorem _root_.Gabbro.Core.Axiomatic.Silent.not_answer {f : Nat → Nat → Nat} {n : Nat} {t t' : TCtl} {ins : Instr}
    {m : Message} (he : x.event n = some (.recv c m)) (hr : ins.readsArrival = true) : ¬ Silent x f c n t ins t' :=
  fun h => h.atTick hr m he

theorem openAsk {q : Nat} : y.OpenAsk i c q ↔ x.OpenAsk i c q :=
  openAsk_congr R.event fun j k _ hk => R.hb j k hk

/-- An instruction without an event does the same in both. -/
theorem silent {f : Nat → Nat → Nat} {t t' : TCtl} {ins : Instr} (h : Silent x f c i t ins t')
    (hy : ins.readsArrival = true → AtTick y c i) : Silent y f c i t ins t' := by
  have R' := R.symm
  cases h with
  | const r v => exact .const r v
  | arith o r a b => exact .arith o r a b
  | jump k => exact .jump k
  | branchTaken r k h1 => exact .branchTaken r k h1
  | branchNext r k h1 => exact .branchNext r k h1
  | hash r a b => exact .hash r a b
  | msgPresent r m => exact .msgPresent r m
  | msgPayload r m => exact .msgPayload r m
  | flushTiming => exact .flushTiming
  | pick k j _ =>
      rw [← R.heldList c (Nat.le_refl i), ← R.shapeAt (Nat.le_refl i)]
      exact .pick k j (hy rfl)
  | take m q j msg h1 h2 h3 h4 h5 ho _ =>
      have hj := R.ltx h3
      refine .take m q j msg (R.old hj h1) h2 (R.hby hj h1 (R.recvLeads _)) (fun h => h4 (R'.crashBetween h))
        (fun j' msg' h6 h7 h8 h9 => ?_) (fun h => ho (R.openAsk.mp h)) (hy rfl)
      have hj' := R'.ltx h8
      exact (h5 j' msg' (R'.old hj' h6) h7 (R'.hby hj' h6 (R'.recvLeads _)) fun h => h9 (R.crashBetween h)).imp_right
        (R.hb j' j hj).mpr
  | takeNone m q h1 _ =>
      refine .takeNone m q (h1.imp R.openAsk.mpr fun h1 j msg h2 h3 h4 => ?_) (hy rfl)
      have hj := R'.ltx h4
      exact R.crashBetween (h1 j msg (R'.old hj h2) h3 (R'.hby hj h2 (R'.recvLeads _)))

end Into

end Gabbro.Core.Axiomatic
