module

public import Core.Trusted.Proofs.Ideal.MoveB.SoleMeets

/-
  The positions an event of B names (`Ev.Sourced`): a source stands before the reader and updates the word read, an
  authorising answer stands before the event that cites it, or the event names the position after its own.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution}

/-- What the event at `i` reads from, and the answer it cites, stand before it. -/
def Ev.Sourced (x : Execution) (i : Nat) : Ev → Prop
  | .access _ e a _ => (∀ w, e.rf = some w → w < i) ∧
      (∀ w, e.base = some w → w < i ∧ e.kind.writes = true ∧ e.part ≠ {}) ∧ ∀ k, a = some k → k < i ∨ k = i + 1
  | .send _ _ _ _ a | .grant _ _ _ a _ => ∀ k, a = some k → k < i ∨ k = i + 1
  | .crypto _ _ n _ a _ nf => (∀ k, a = some k → k < i ∨ k = i + 1) ∧
      ∀ w, nf = some w → w < i ∧ ∃ p, n = some p ∧ x.Updates w p.1
  | .ctEq _ a b _ fa fb _ => (∀ w, fa = some w → w < i ∧ x.Updates w a.base) ∧
      ∀ w, fb = some w → w < i ∧ x.Updates w b.base
  | _ => True

theorem AuthIdx.sourced (hx : x.WellFormed) {c i : Nat} {t : TCtl} {a : Option Reg} {ai : Option Nat}
    (h : AuthIdx x c i t a ai) : ∀ k, ai = some k → k < i ∨ k = i + 1 := by
  intro k hk
  subst hk
  cases a with
  | none => cases h
  | some q =>
      rcases h with ⟨k', msg, h1, h2, h3, h4, -⟩ | ⟨h1, -⟩
      · cases h1; exact Or.inl (hx.hbForward _ _ h4)
      · cases h1; exact Or.inr rfl

theorem Execution.IntoWord.sourced {i l old : Nat} {p : Bytes} {b : Option Nat} (h : x.IntoWord i l p b old) :
    ∀ w, b = some w → w < i ∧ p ≠ {} := by
  intro w hw
  unfold Execution.IntoWord at h
  split at h
  · rw [h] at hw; cases hw
  · next hp => exact ⟨h.2 w hw, hp⟩

theorem Emits.sourced (hx : x.WellFormed) {hw : Hw} {dur : Instr → Nat} {c i : Nat} {t t' : TCtl} {ins : Instr} {e : Ev}
    (h : Emits x hw dur c i t ins e t') : e.Sourced x i := by
  cases h with
  | load r k off order ty width rf v lb h1 h2 h3 => exact ⟨h2, fun _ h => (by cases h), fun _ h => by cases h⟩
  | store k off v order ty width auth ai b old h1 h2 =>
      exact ⟨fun _ h => (by cases h), fun w h => ⟨(h2.sourced w h).1, rfl, (h2.sourced w h).2⟩, h1.sourced hx⟩
  | rmwFail op r k off v order ty width rf old lb g h1 h2 h3 h4 =>
      exact ⟨h2, fun _ h => (by cases h), fun _ h => by cases h⟩
  | rmw op r k off v order ty width rf old lb b into n h1 h2 h3 h4 =>
      exact ⟨h2, fun w h => ⟨(h4.sourced w h).1, rfl, (h4.sourced w h).2⟩, fun _ h => by cases h⟩
  | send q p label channel released auth ai h1 => exact h1.sourced hx
  | grant k dst auth ai h1 => exact h1.sourced hx
  | crypto key nonce purpose algo nv ai nf h1 h2 =>
      refine ⟨h1.sourced hx, fun w hw => ?_⟩
      subst hw
      cases nonce with
      | none => cases nv with
        | none => cases h2
        | some p => cases h2
      | some r => cases nv with
        | none => cases h2
        | some p => exact ⟨h2.2.2.2.1, p, rfl, h2.2.1⟩
  | ctEq r a b va vb la lb v fa fb h0 h0' h1 h2 h3 h4 =>
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · subst hw; exact ⟨h3.2.2.1, h3.1⟩
      · subst hw; exact ⟨h4.2.2.1, h4.1⟩
  | mac r key data purpose => exact ⟨fun _ h => (by cases h), fun _ h => by cases h⟩
  | _ => exact True.intro

theorem ThreadAny.sourced (hx : x.WellFormed) {code : Code} {hw : Hw} {c : Ctx} {t : TCtl} {evs : List (Nat × Ev)}
    (h : ThreadAny x code hw c t evs) : ∀ p ∈ evs, p.2.Sourced x p.1 := by
  have tail : ∀ {evs}, TailAny hw c evs → ∀ p ∈ evs, p.2.Sourced x p.1 := fun h p hp => by
    rcases h.1 p hp with ⟨m, h⟩ | ⟨w, v, h⟩ | ⟨a, w, b, h⟩ <;> (rw [h]; exact True.intro)
  have again : ∀ {e : Ev} {i : Nat} {A B : Prop}, (e = .crash ∨ e = .crashWarm) ∧ A ∨ e = .resetDev c ∧ B →
      e.Sourced x i := fun h => by
    rcases h with ⟨rfl | rfl, -⟩ | ⟨rfl, -⟩ <;> exact True.intro
  induction h with
  | done t => intro p hp; cases hp
  | silent p _ _ _ _ _ _ _ ih => exact ih
  | emit p dur w _ _ h3 _ _ _ ih => exact List.forall_mem_cons.mpr ⟨h3.sourced hx, ih⟩
  | stop _ _ h3 => exact List.forall_mem_cons.mpr ⟨True.intro, tail h3⟩
  | stopAgain _ _ h3 h4 _ ih =>
      exact List.forall_mem_cons.mpr ⟨True.intro, List.forall_mem_append.mpr ⟨tail h3,
        List.forall_mem_cons.mpr ⟨again h4, ih⟩⟩⟩
  | again h1 _ ih => exact List.forall_mem_cons.mpr ⟨again h1, ih⟩
  | tick _ _ _ ih | touch _ _ _ _ ih | spec _ _ _ _ ih | answer _ ih | glitch _ _ _ ih | glitchPc _ _ _ _ ih
    | undSet _ _ _ ih => exact List.forall_mem_cons.mpr ⟨True.intro, ih⟩

/-- Every event of an execution names positions as `Ev.Sourced` says. -/
theorem ExecutionButTime.sourced {code : Code} {hw : Hw} {outside device : Ctx → Bool} {clearance dom0 : Ctx → Nat}
    {t0 : Ctx → TCtl} {img : Nat → Nat} (E : ExecutionButTime code hw outside device clearance dom0 t0 img x) {i : Nat}
    {e : Ev} (he : x.event i = some e) : e.Sourced x i := by
  cases hh : e.ofHw with
  | true => cases e <;> first | exact True.intro | cases hh
  | false =>
      obtain ⟨evs, h1, h2, h3⟩ := E.contexts e.ctx
      have hm := h1.1 i e he (Or.inl ⟨rfl, hh⟩)
      cases ho : outside e.ctx with
      | false => exact (h2 ho).thread.sourced E.wf _ hm
      | true =>
          generalize e.ctx = d at h3 ho hm
          rcases h3 ho _ hm with ⟨m, h⟩ | ⟨h', ev, h, -, -, -, -, hb, -⟩ | ⟨h', ev, h, -⟩ | h | h |
            ⟨_, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ |
            ⟨_, _, _, h, -⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> dsimp only at h <;> subst h
          · exact True.intro
          · exact ⟨fun w hw => read_before E.runtime.readsFrom he hw, fun _ h => (by rw [hb.1] at h; cases h),
              fun _ h => by cases h⟩
          all_goals first | exact True.intro | exact fun _ h => by cases h

/-- What an event names stands before it, or right after. -/
theorem Ev.Sourced.named {i j : Nat} {e : Ev} (h : e.Sourced x i) (hj : e.Refers j) : j < i ∨ j = i + 1 := by
  cases e with
  | access hd e a d => exact hj.elim (fun h1 => Or.inl (h1.elim (h.1 _) fun h2 => (h.2.1 _ h2).1)) (h.2.2 _)
  | send c m ch r a => exact h _ hj
  | grant c d hd a shp => exact h _ hj
  | crypto c k n p a d nf => exact hj.elim (h.1 _) fun h1 => Or.inl (h.2 _ h1).1
  | ctEq c a b d fa fb told => exact hj.elim (fun h1 => Or.inl (h.1 _ h1).1) fun h1 => Or.inl (h.2 _ h1).1
  | _ => cases hj

/-- What a quiet event names meets a word with it. -/
theorem Ev.Sourced.meet {i j : Nat} {e : Ev} (h : e.Sourced x i) (hr : ReadsFromReal x) (hp : x.PartsInLine) (he :
    x.event i = some e)
    (hs : e.still = true) (hj : e.Refers j) : ∃ l e', e.Meets x l ∧ x.event j = some e' ∧ e'.Meets x l := by
  cases e with
  | access hd e a d =>
      have h1 : (!e.order.atomic && a.isNone) = true := hs
      cases a with
      | some k => rw [show (some k).isNone = false from rfl, Bool.and_false] at h1; cases h1
      | none =>
          rcases hj with (hj | hj) | hj
          · obtain ⟨e', h2, h3⟩ := updates_of_real hr he hj
            exact ⟨_, e', Or.inl rfl, h2, h3⟩
          · obtain ⟨-, h2, h3⟩ := h.2.1 _ hj
            obtain ⟨old, h4, -⟩ := hp.into _ _ _ _ _ he h2 h3
            rw [hj] at h4
            obtain ⟨e', h5, h6⟩ := h4.1.meets
            exact ⟨_, e', Or.inl rfl, h5, h6⟩
          · cases hj
  | crypto c k n p a d nf =>
      cases a with
      | some k => cases hs
      | none =>
          rcases hj with hj | hj
          · cases hj
          · obtain ⟨-, p', rfl, h2⟩ := h.2 _ hj
            obtain ⟨e', h3, h4⟩ := h2.meets
            exact ⟨p'.1, e', rfl, h3, h4⟩
  | ctEq c a b d fa fb told =>
      rcases hj with hj | hj
      · obtain ⟨e', h3, h4⟩ := (h.1 _ hj).2.meets
        exact ⟨_, e', Or.inl rfl, h3, h4⟩
      · obtain ⟨e', h3, h4⟩ := (h.2 _ hj).2.meets
        exact ⟨_, e', Or.inr rfl, h3, h4⟩
  | _ => first | (cases hj; done) | cases hs

end Gabbro.Core.Axiomatic
