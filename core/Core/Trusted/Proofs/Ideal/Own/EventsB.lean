module

public import Core.Trusted.Proofs.Ideal.Own.KeptB
public import Core.Trusted.Axiomatic.IdealB

/-
  What the refinement of machine B reads of a list of events holds of the execution the list was taken from, although
  the list is read without times and sources (`Agree`); and what the program contexts of an execution of a code never
  do: post a device write, or force a context out with other handles than it holds (`Thread.emitsOnly`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution}

/-! ### Reading without times -/

theorem Ev.untimed_ctx (e : Ev) : e.untimed.ctx = e.ctx := by cases e <;> rfl
theorem Ev.untimed_ofHw (e : Ev) : e.untimed.ofHw = e.ofHw := by cases e <;> rfl
theorem Ev.untimed_passesOn (b : Nat) (e : Ev) : e.untimed.passesOn b = e.passesOn b := by cases e <;> rfl
theorem Ev.untimed_loud (c : Ctx) (e : Ev) : e.untimed.loud c = e.loud c := by cases e <;> rfl
theorem Ev.untimed_allocSize (h : Handle) (e : Ev) : allocSize h e.untimed = allocSize h e := by cases e <;> rfl
theorem Ev.untimed_touchesAt (evs : List Ev) (t : Nat) (e : Ev) :
    Ev.touchesAt evs e.untimed t = Ev.touchesAt evs e t := by cases e <;> rfl

/-- What is hidden is hidden without its times and sources. -/
theorem Ev.untimed_hidden {dur : Option (Nat × Nat)} {evs : List Ev} {e : Ev} (h : visibleAfter dur evs e = false) :
    visibleAfter dur evs e.untimed = false := by
  cases e with
  | access hd ev au d =>
      cases au with
      | none => exact h
      | some a => cases h
  | crypto c k n p au d f =>
      cases au with
      | none => exact h
      | some a => cases h
  | _ => exact h

/-- The list `evs` is the start of `x`, read untimed. -/
def Agree (x : Execution) (evs : List Ev) : Prop :=
  ∀ i (e : Ev), evs[i]? = some e → ∃ e', x.event i = some e' ∧ e'.untimed = e.untimed

theorem Execution.StartsWithUntimed.agree {evs : List Ev} (h : x.StartsWithUntimed evs) : Agree x evs := by
  intro i e he
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp he
  have h1 := h i hi
  rw [he] at h1
  cases h2 : x.event i with
  | none => rw [h2] at h1; cases h1
  | some e' => rw [h2] at h1; exact ⟨e', rfl, Option.some.inj h1⟩

theorem Agree.take {evs : List Ev} (h : Agree x evs) (n : Nat) : Agree x (evs.take n) := by
  intro i e he
  rw [List.getElem?_take] at he
  split at he
  · exact h i e he
  · cases he

theorem sharedIn_any (evs : List Ev) (b : Nat) : sharedIn evs b = evs.any (Ev.passesOn b) := by
  unfold sharedIn
  congr 1

/-- A cell none of the events passed on is passed on by none of the execution's. -/
theorem Agree.kept {evs : List Ev} (h : Agree x evs) {b : Nat} (hs : sharedIn evs b = false) :
    ∀ p e, p < evs.length → x.event p = some e → e.passesOn b = false := by
  intro p e hp he
  obtain ⟨e', h1, h2⟩ := h p _ (List.getElem?_eq_getElem hp)
  cases he.symm.trans h1
  rw [sharedIn_any] at hs
  have h3 := List.any_eq_false.mp hs _ (List.getElem_mem hp)
  rw [← Ev.untimed_passesOn, h2, Ev.untimed_passesOn]
  exact Bool.eq_false_iff.mpr h3

/-- A cell no event of a list revokes is not revoked at the event after the list. -/
theorem Agree.unrevoked {evs : List Ev} (h : Agree x evs) (hw : x.WellFormed) {b : Handle}
    (hs : (evs.any fun e => match e with
      | .revoke _ h' _ => h'.base == b.base && h'.gen == b.gen | _ => false) = false) : ¬ x.Revoked evs.length b := by
  rintro ⟨-, -, r, c, h', shp, h1, h2, h3, h4, -⟩
  have hr := hw.hbForward _ _ h4
  obtain ⟨e', h5, h6⟩ := h r _ (List.getElem?_eq_getElem hr)
  cases h1.symm.trans h5
  refine List.any_eq_false.mp hs _ (List.getElem_mem hr) ?_
  cases he : evs[r] <;> rw [he] at h6 <;> cases h6
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr h2, beq_iff_eq.mpr h3⟩

/-- The cell a list of events says covers a word was created in the execution. -/
theorem Agree.covers {evs : List Ev} (h : Agree x evs) {hd : Handle} {t : Nat} (hc : coversIn evs hd t = true) :
    ∃ d b s, x.Makes d b hd.base s hd.gen ∧ hd.base ≤ t ∧ t < hd.base + s := by
  unfold coversIn at hc
  cases hs : cellSizeIn evs hd with
  | none => rw [hs] at hc; cases hc
  | some s =>
      rw [hs] at hc
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨e, h3, h4⟩ := List.exists_of_findSome?_eq_some hs
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem h3
      obtain ⟨e', h5, h6⟩ := h b _ (List.getElem?_eq_getElem hb)
      rw [← Ev.untimed_allocSize, ← h6, Ev.untimed_allocSize] at h4
      refine ⟨e'.ctx, b, s, ?_, decide_eq_true_iff.mp h1, decide_eq_true_iff.mp h2⟩
      cases e' with
      | alloc c b' s' g o l k p d y sh =>
          change (if b' = hd.base ∧ g = hd.gen then some s' else none) = some s at h4
          split at h4
          · rename_i h7
            cases h4
            rw [← h7.1, ← h7.2]
            exact Or.inl ⟨o, l, k, p, d, y, sh, h5⟩
          · cases h4
      | allocFresh c b' s' g o l k p d y sh n =>
          change (if b' = hd.base ∧ g = hd.gen then some s' else none) = some s at h4
          split at h4
          · rename_i h7
            cases h4
            rw [← h7.1, ← h7.2]
            exact Or.inr ⟨o, l, k, p, d, y, sh, n, h5⟩
          · cases h4
      | _ => cases h4

/-! ### What the contexts of the program do -/

/-- The event `e` at `i` is no device write, and forces nobody out without passing exactly the handles it held. -/
def Ev.emittable (x : Execution) (i : Nat) (e : Ev) : Prop :=
  match e with
  | .devWrite _ _ => False
  | .preempt _ c hs _ => hs = x.heldList c i
  | _ => True

theorem Emits.emittable {hw : Hw} {dur : Instr → Nat} {c : Ctx} {i : Nat} {t t' : TCtl} {ins : Instr} {e : Ev}
    (h : Emits x hw dur c i t ins e t') : e.emittable x i := by
  cases h <;> first | exact True.intro | rfl

theorem Ended.emittable {hw : Hw} {c : Ctx} {dm n : Nat} {t : TCtl} {evs : List (Nat × Ev)} (h : Ended x hw c dm n t evs) :
    ∀ p ∈ evs, p.2.emittable x p.1 := by
  intro p hp
  rcases h.1 p hp with ⟨m, hm⟩ | hm | hm <;> (rw [hm]; exact True.intro)

theorem Thread.emitsOnly {code : Code} {hw : Hw} {c : Ctx} {t : TCtl} {evs : List (Nat × Ev)}
    (h : Thread x code hw c t evs) : ∀ p ∈ evs, p.2.emittable x p.1 := by
  have two : ∀ {evs rest : List (Nat × Ev)} {i k : Nat} {e e' : Ev}, e.emittable x i → e'.emittable x k →
      (∀ p ∈ evs, p.2.emittable x p.1) → (∀ p ∈ rest, p.2.emittable x p.1) →
      ∀ p ∈ (i, e) :: (evs ++ (k, e') :: rest), p.2.emittable x p.1 := fun h1 h2 h3 h4 =>
    List.forall_mem_cons.mpr ⟨h1, List.forall_mem_append.mpr ⟨h3, List.forall_mem_cons.mpr ⟨h2, h4⟩⟩⟩
  induction h with
  | done t => intro p hp; cases hp
  | silent dm w h1 h2 h3 h4 h5 _ h6 ih => exact ih
  | emit dm w h1 h2 h3 h4 h5 h6 ih => exact List.forall_mem_cons.mpr ⟨h3.emittable, ih⟩
  | stop dm h1 h2 h3 h4 => exact List.forall_mem_cons.mpr ⟨True.intro, h4.emittable⟩
  | stopCrash dm h1 h2 h3 h4 h5 h6 ih => exact two True.intro True.intro h4.emittable ih
  | stopResetDev dm h1 h2 h3 h4 h5 ih => exact two True.intro True.intro h4.emittable ih
  | stopCrashWarm dm h1 h2 h3 h4 h5 h6 ih => exact two True.intro True.intro h4.emittable ih
  | _ => exact List.forall_mem_cons.mpr ⟨True.intro, by assumption⟩

end Gabbro.Core.Axiomatic
