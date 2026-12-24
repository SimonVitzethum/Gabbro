module

public import Core.Lang.M0a.Proofs.Keep.Blocks

/-
  The looks for an answer: the loop of the lines makes at most the looks the source allows, and leaves at the first
  that finds the answer.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem looks_zero {ω : Type} {cut : ω} {q : Nat} {A : Nat → List Exchange → ω → Prop}
    {B : List Exchange → ω → Prop} (tr : List Exchange) (o : ω) :
    Looks cut q 0 A B tr o ↔ (tr = [] ∧ o = cut) ∨ B tr o := by
  constructor
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨j, w, t, hj, _⟩ | ⟨t, rfl, h⟩)
    · rw [Nat.le_zero.mp hj]
      exact .inl ⟨rfl, rfl⟩
    · exact absurd hj (Nat.not_lt_zero j)
    · exact .inr h
  · rintro (⟨rfl, rfl⟩ | h)
    · exact .inl ⟨0, Nat.le_refl 0, rfl, rfl⟩
    · exact .inr (.inr ⟨tr, rfl, h⟩)

theorem looks_succ {ω : Type} {cut : ω} {q m : Nat} {A : Nat → List Exchange → ω → Prop}
    {B : List Exchange → ω → Prop} (tr : List Exchange) (o : ω) :
    Looks cut q (m + 1) A B tr o ↔ (tr = [] ∧ o = cut) ∨
      (∃ w t, w < wordBound ∧ tr = .look q (some w) :: t ∧ A w t o) ∨
        ∃ t, tr = .look q none :: t ∧ Looks cut q m A B t o := by
  constructor
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨j, w, t, hj, hw, rfl, h⟩ | ⟨t, rfl, h⟩)
    · cases j with
      | zero => exact .inl ⟨rfl, rfl⟩
      | succ j => exact .inr (.inr ⟨missed q j, rfl, .inl ⟨j, Nat.le_of_succ_le_succ hj, rfl, rfl⟩⟩)
    · cases j with
      | zero => exact .inr (.inl ⟨w, t, hw, rfl, h⟩)
      | succ j => exact .inr (.inr ⟨_, rfl, .inr (.inl ⟨j, w, t, Nat.lt_of_succ_lt_succ hj, hw, rfl, h⟩)⟩)
    · exact .inr (.inr ⟨_, rfl, .inr (.inr ⟨t, rfl, h⟩)⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨w, t, hw, rfl, h⟩ | ⟨t, rfl, ⟨j, hj, rfl, rfl⟩ | ⟨j, w, t, hj, hw, rfl, h⟩ | ⟨t, rfl, h⟩⟩)
    · exact .inl ⟨0, Nat.zero_le _, rfl, rfl⟩
    · exact .inr (.inl ⟨0, w, t, Nat.succ_pos m, hw, rfl, h⟩)
    · exact .inl ⟨j + 1, Nat.succ_le_succ hj, rfl, rfl⟩
    · exact .inr (.inl ⟨j + 1, w, t, Nat.succ_lt_succ hj, hw, rfl, h⟩)
    · exact .inr (.inr ⟨t, rfl, h⟩)

theorem onto_over {R : Regs} {r : Nat} (h : R.num r = 0) (x k : KCode) : Onto R (.loop r x k) R k := by
  intro tr o
  constructor
  · intro hl
    cases hl with
    | cut => exact .cut _ _
    | loopEnd _ hl => exact hl
    | loopPass h1 => exact absurd h h1
    | loopStop h1 => exact absurd h h1
  · exact .loopEnd h

/-- A loop whose pass is one look. -/
theorem lines_pass {R : Regs} {r q : Nat} {x k : KCode} {T : Option Nat → Regs} (hr : R.num r ≠ 0)
    (hx : ∀ tr e, Lines R x tr e ↔ (tr = [] ∧ e = .cut) ∨
      ∃ w t, (∀ x ∈ w, x < wordBound) ∧ tr = .look q w :: t ∧ Lines (T w) .done t e) (tr : List Exchange) (e : End) :
    Lines R (.loop r x k) tr e ↔ (tr = [] ∧ e = .cut) ∨
      ∃ w t, (∀ x ∈ w, x < wordBound) ∧ tr = .look q w :: t ∧ Lines (T w) (.loop r x k) t e := by
  constructor
  · intro hl
    cases hl with
    | cut => exact .inl ⟨rfl, rfl⟩
    | loopEnd h => exact absurd h hr
    | loopPass _ h1 h2 =>
      rcases (hx _ _).mp h1 with ⟨_, h⟩ | ⟨w, t, hw, rfl, h⟩
      · cases h
      · cases h
        exact .inr ⟨w, _, hw, rfl, h2⟩
    | loopStop _ h1 h2 =>
      rcases (hx _ _).mp h1 with ⟨rfl, rfl⟩ | ⟨w, t, hw, rfl, h⟩
      · exact .inl ⟨rfl, rfl⟩
      · cases h with
        | cut => exact .inr ⟨w, _, hw, rfl, .cut _ _⟩
        | done => cases h2
  · rintro (⟨rfl, rfl⟩ | ⟨w, t, hw, rfl, h⟩)
    · exact .cut _ _
    · exact .loopPass (tr := [.look q w]) hr ((hx _ _).mpr (.inr ⟨w, [], hw, rfl, .done _⟩)) h

/-- The registers after a look that found `w`, with `j` looks left before it. -/
def looked (R : Regs) (n j : Nat) (w : Option Nat) : Regs :=
  (((R.setMsg (n + 3) w).set (n + 1) (bit w.isSome)).set n (j - 1)).set (n + 2) (bit (!w.isSome && decide (0 < j - 1)))

theorem Regs.Words.setMsg {R : Regs} (h : R.Words) (m : Nat) {w : Option Nat} (hw : ∀ x ∈ w, x < wordBound) :
    (R.setMsg m w).Words := by
  refine ⟨h.num, h.arr, fun l x hx => ?_⟩
  by_cases hq : l = m
  · exact hw x ((show (R.setMsg m w).msg l = w from if_pos hq) ▸ hx)
  · exact h.msg l x ((show (R.setMsg m w).msg l = R.msg l from if_neg hq) ▸ hx)

theorem land_bit (a b : Bool) : Nat.land (bit a) (bit b) = bit (a && b) := by
  cases a <;> cases b <;> rfl

/-- The body of the loop of `looks`. -/
def lookLines (p n : Nat) : KCode :=
  .atom (.take (n + 3) p) (.atom (.present (n + 1) (n + 3)) (.set n (.bin .sub (.reg n) (.lit 1))
    (.set (n + 2) (.bin .land (KExpr.reg (n + 1)).isZero (.bin .lt (.lit 0) (.reg n))) .done)))

theorem look_lines {R : Regs} {n p q j : Nat} (hp : R.num p = q) (hj : R.num n = j) (h0 : 0 < j) (hb : j < wordBound)
    (tr : List Exchange) (e : End) : Lines R (lookLines p n) tr e ↔ (tr = [] ∧ e = .cut) ∨
      ∃ w t, (∀ x ∈ w, x < wordBound) ∧ tr = .look q w :: t ∧ Lines (looked R n j w) .done t e := by
  have hs : ∀ w, Onto (R.setMsg (n + 3) w) (.atom (.present (n + 1) (n + 3)) (.set n (.bin .sub (.reg n) (.lit 1))
      (.set (n + 2) (.bin .land (KExpr.reg (n + 1)).isZero (.bin .lt (.lit 0) (.reg n))) .done)))
      (looked R n j w) .done := by
    intro w
    have o1 := onto_present (R.setMsg (n + 3) w) (n + 1) (n + 3) (.set n (.bin .sub (.reg n) (.lit 1))
      (.set (n + 2) (.bin .land (KExpr.reg (n + 1)).isZero (.bin .lt (.lit 0) (.reg n))) .done))
    rw [show (R.setMsg (n + 3) w).msg (n + 3) = w from if_pos rfl] at o1
    have o2 := onto_set ((R.setMsg (n + 3) w).set (n + 1) (bit w.isSome)) n (.bin .sub (.reg n) (.lit 1))
      (.set (n + 2) (.bin .land (KExpr.reg (n + 1)).isZero (.bin .lt (.lit 0) (.reg n))) .done)
    have hn : ((R.setMsg (n + 3) w).set (n + 1) (bit w.isSome)).num n = j :=
      (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self n))).trans hj
    have v2 : (KExpr.bin .sub (.reg n) (.lit 1)).val ((R.setMsg (n + 3) w).set (n + 1) (bit w.isSome)) = j - 1 := by
      show (((R.setMsg (n + 3) w).set (n + 1) (bit w.isSome)).num n + wordBound - 1 % wordBound % wordBound) %
        wordBound = j - 1
      rw [hn, Nat.mod_mod, sub_word h0 hb]
    rw [v2] at o2
    have o3 := onto_set (((R.setMsg (n + 3) w).set (n + 1) (bit w.isSome)).set n (j - 1)) (n + 2)
      (.bin .land (KExpr.reg (n + 1)).isZero (.bin .lt (.lit 0) (.reg n))) .done
    have v3 : (KExpr.bin .land (KExpr.reg (n + 1)).isZero (.bin .lt (.lit 0) (.reg n))).val
        (((R.setMsg (n + 3) w).set (n + 1) (bit w.isSome)).set n (j - 1)) =
          bit (!w.isSome && decide (0 < j - 1)) := by
      have e1 : (KExpr.reg (n + 1)).isZero.val (((R.setMsg (n + 3) w).set (n + 1) (bit w.isSome)).set n (j - 1)) =
          bit (!w.isSome) := isZero_val ((set_num_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_self n))).trans
            (set_val _ (bit_lt _)))
      have e2 : (KExpr.bin .lt (.lit 0) (.reg n)).val (((R.setMsg (n + 3) w).set (n + 1)
        (bit w.isSome)).set n (j - 1)) =
          bit (decide (0 < j - 1)) := by
        rw [lt_val]
        refine congrArg bit ?_
        show decide (0 % wordBound < (((R.setMsg (n + 3) w).set (n + 1) (bit w.isSome)).set n (j - 1)).num n) = _
        rw [Nat.zero_mod, set_val _ (Nat.lt_of_le_of_lt (Nat.sub_le j 1) hb)]
      show Nat.land _ _ % wordBound = _
      rw [e1, e2, land_bit, bit_mod]
    rw [v3] at o3
    exact (o1.trans o2).trans o3
  constructor
  · intro hl
    cases hl with
    | cut => exact .inl ⟨rfl, rfl⟩
    | atom hd hl =>
      cases hd with
      | @take _ _ w hw => exact .inr ⟨w, _, hw, by rw [hp]; rfl, (hs w _ _).mp hl⟩
    | breaks hb => exact hb.elim
  · rintro (⟨rfl, rfl⟩ | ⟨w, t, hw, rfl, h⟩)
    · exact .cut _ _
    · exact hp ▸ Lines.atom (.take hw) ((hs w _ _).mpr h)

theorem looked_num (R : Regs) (n : Nat) {j : Nat} (w : Option Nat) (hb : j < wordBound) :
    (looked R n j w).num n = j - 1 ∧ (looked R n j w).num (n + 1) = bit w.isSome ∧
      (looked R n j w).num (n + 2) = bit (!w.isSome && decide (0 < j - 1)) ∧ (looked R n j w).msg (n + 3) = w :=
  ⟨(set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.succ_pos 1)))).trans
      (set_val _ (Nat.lt_of_le_of_lt (Nat.sub_le j 1) hb)),
    (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self (n + 1)))).trans ((set_num_ne _ _
      (Nat.ne_of_gt (Nat.lt_succ_self n))).trans (set_val _ (bit_lt _))), set_val _ (bit_lt _), if_pos rfl⟩

theorem looked_past {R : Regs} (n j : Nat) {w : Option Nat} (hw : ∀ x ∈ w, x < wordBound) : Past n R (looked R n j w) :=
  (((⟨fun _ _ => rfl, rfl, rfl, rfl, fun h => h.setMsg _ hw⟩ : Past n R (R.setMsg (n + 3) w)).trans
    (past_set _ _ (Nat.le_succ n))).trans (past_set _ _ (Nat.le_refl n))).trans (past_set _ _ (Nat.le_add_right n 2))

/-- The loop of `looks` with `j` looks left. -/
theorem loop_looks {A : Nat → List Exchange → Outcome → Prop} {B : List Exchange → Outcome → Prop}
    {J : Vals → Regs → Prop} {R : Regs} {n p q : Nat} {k : KCode} {s : Vals} (hpn : p < n) (hp : R.num p = q)
    (hR : R.Words)
    (ha : ∀ w S, w < wordBound → Past n R S → S.num (n + 1) = bit true → S.msg (n + 3) = some w →
      Both (A w) (Lines S k) J)
    (hb : ∀ S, Past n R S → S.num (n + 1) = bit false → Both B (Lines S k) J) : ∀ j S, Past n R S → S.num n = j →
      S.num (n + 1) = bit false → S.num (n + 2) = bit (decide (0 < j)) →
      Both (Looks (.cut s) q j A B) (Lines S (.loop (n + 2) (lookLines p n) k)) J := by
  intro j
  induction j with
  | zero =>
    intro S hS _ h1 h2
    exact (hb S hS h1).step (.cut _ _) looks_zero (onto_over h2 _ _)
  | succ j ih =>
    intro S hS h0 h1 h2
    have hw : j + 1 < wordBound := h0 ▸ (hS.words hR).num n
    have hne : S.num (n + 2) ≠ 0 := by
      rw [h2, decide_eq_true (Nat.succ_pos j)]
      exact Nat.one_ne_zero
    have hq := lines_pass (k := k) hne (look_lines ((hS.num p hpn).trans hp) h0 (Nat.succ_pos j) hw)
    have some_ok : ∀ w, w < wordBound → Both (A w)
        (Lines (looked S n (j + 1) (some w)) (.loop (n + 2) (lookLines p n) k)) J := by
      intro w hww
      have hx : ∀ x ∈ some w, x < wordBound := fun x hx => by cases hx; exact hww
      obtain ⟨_, e1, e2, e3⟩ := looked_num S n (some w) hw
      exact (ha w _ hww (hS.trans (looked_past n (j + 1) hx)) e1 e3).congr (fun _ _ => Iff.rfl) (onto_over e2 _ _)
    have none_ok : Both (Looks (.cut s) q j A B)
        (Lines (looked S n (j + 1) none) (.loop (n + 2) (lookLines p n) k)) J := by
      obtain ⟨e0, e1, e2, _⟩ := looked_num S n none hw
      exact ih _ (hS.trans (looked_past n (j + 1) fun x hx => by cases hx)) e0 e1 e2
    constructor
    · intro tr o h
      rcases (looks_succ tr o).mp h with ⟨rfl, rfl⟩ | ⟨w, t, hww, rfl, h'⟩ | ⟨t, rfl, h'⟩
      · exact ⟨.cut, .cut _ _, trivial⟩
      · obtain ⟨e, h1, h2⟩ := (some_ok w hww).there t o h'
        exact ⟨e, (hq _ _).mpr (.inr ⟨some w, t, fun x hx => by cases hx; exact hww, rfl, h1⟩), h2⟩
      · obtain ⟨e, h1, h2⟩ := none_ok.there t o h'
        exact ⟨e, (hq _ _).mpr (.inr ⟨none, t, fun x hx => (by cases hx), rfl, h1⟩), h2⟩
    · intro tr e h
      rcases (hq tr e).mp h with ⟨rfl, rfl⟩ | ⟨w, t, hww, rfl, h'⟩
      · exact ⟨.cut _, (looks_succ _ _).mpr (.inl ⟨rfl, rfl⟩), trivial⟩
      · cases w with
        | some w =>
          have hww := hww w rfl
          obtain ⟨o, h1, h2⟩ := (some_ok w hww).back t e h'
          exact ⟨o, (looks_succ _ _).mpr (.inr (.inl ⟨w, t, hww, rfl, h1⟩)), h2⟩
        | none =>
          obtain ⟨o, h1, h2⟩ := none_ok.back t e h'
          exact ⟨o, (looks_succ _ _).mpr (.inr (.inr ⟨t, rfl, h1⟩)), h2⟩

theorem keeps_poll {num : Numbers} {x p : Name} {mu : Bool} {i : Nat} {b k : Body} (ihb : Keeps num b)
    (ih : Keeps num k) : Keeps num (.poll x mu p i b k) := by
  intro vs n s R hf hs
  have hs' := not_or.mp hs.ok
  obtain ⟨q, hq⟩ := of_none hs'.1
  have hi0 := (not_or.mp hs'.2).1
  have hib := Nat.not_le.mp (not_or.mp hs'.2).2
  have hnf : ∀ tr s', ¬ Run num (s.put p .gone) b tr (.fin s') := fun tr s' h => hs _ (.lateOn hq h)
  obtain ⟨hx, hqr⟩ := hf.hold.quest hq
  have hpn : vs.quest p < n := by
    obtain ⟨u, hu, hc⟩ := find_mem hx
    exact hf.below u hu (false, vs.quest p) (by rw [hc]; exact List.mem_cons_self)
  have hf' : Fit num vs n (s.put p .gone) R := hf.put hx (v := .gone) trivial (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩)
    hf.words hf.keys
  have hlow := low_le num b vs (n + 5)
  have hn5 : n ≤ (b.low num vs (n + 5)).2 := Nat.le_trans (Nat.le_add_right n 5) hlow
  have h4 : ∀ {S : Regs} {st : Bool}, S.num (n + 1) = bit st → ∀ k', Onto S
      (.set (n + 4) (KExpr.reg (n + 1)).isZero k') (S.set (n + 4) (bit (!st))) k' := by
    intro S st h k'
    have := onto_set S (n + 4) (KExpr.reg (n + 1)).isZero k'
    rwa [isZero_val (e := .reg (n + 1)) h] at this
  refine Both.congr (P := Looks (.cut s) q i (fun w => Run num ((x, .word w) :: s.put p .gone) k)
    (Run num (s.put p .gone) b)) (Q := Lines (((R.set n i).set (n + 1) (bit false)).set (n + 2) (bit true))
      (.loop (n + 2) (lookLines (vs.quest p) n) (.set (n + 4) (KExpr.reg (n + 1)).isZero (.cond (n + 4)
        (b.low num vs (n + 5)).1 (.atom (.payload (b.low num vs (n + 5)).2 (n + 3))
          (k.low num ((x, .word (b.low num vs (n + 5)).2) :: vs) ((b.low num vs (n + 5)).2 + 1)).1))))) ?_
    (fun tr o => run_poll hq hi0 hib hnf) ?_
  · refine loop_looks (R := R) hpn hqr hf.words ?_ ?_ i _ (((past_set R i (Nat.le_refl n)).trans
      (past_set _ _ (Nat.le_succ n))).trans (past_set _ _ (Nat.le_add_right n 2))) ?_ ?_ ?_
    · intro w S hw hS h1 hm
      have hS4 : Past n R (S.set (n + 4) (bit false)) := hS.trans (past_set _ _ (Nat.le_add_right n 4))
      have hT := hS4.trans (past_set (S.set (n + 4) (bit false)) w hn5)
      have hfk := (hf'.past hT hn5).cons (x := x) (v := .word w) (o := .word (b.low num vs (n + 5)).2)
        (m := (b.low num vs (n + 5)).2 + 1) (set_val _ hw) (Nat.le_succ _) fun c hc => by
          rw [List.mem_singleton.mp hc]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      have hp := onto_payload (S.set (n + 4) (bit false)) (b.low num vs (n + 5)).2 (n + 3)
        (k.low num ((x, .word (b.low num vs (n + 5)).2) :: vs) ((b.low num vs (n + 5)).2 + 1)).1
      rw [show (S.set (n + 4) (bit false)).msg (n + 3) = some w from hm] at hp
      refine ((ih _ _ _ _ hfk fun tr h => hs _ (.answered (j := 0) hq (Nat.pos_of_ne_zero hi0) hw h)).mono
        fun s' S' h => ?_).congr (fun _ _ => Iff.rfl) (((h4 h1 _).trans (onto_skip (set_false_eq _ _) _ _)).trans hp)
      exact h.tail (Nat.le_trans hn5 (Nat.le_succ _)) (fun c hc => by rw [List.mem_singleton.mp hc]; exact hn5)
        fun r hr _ => hT.num r hr
    · intro S hS h1
      have hS4 : Past n R (S.set (n + 4) (bit true)) := hS.trans (past_set _ _ (Nat.le_add_right n 4))
      refine ((ihb _ _ _ _ (hf'.past hS4 (Nat.le_add_right n 5)) fun tr h => hs _ (.late hq h trivial)).never hnf
        fun T => Lines T (.atom (.payload (b.low num vs (n + 5)).2 (n + 3))
          (k.low num ((x, .word (b.low num vs (n + 5)).2) :: vs) ((b.low num vs (n + 5)).2 + 1)).1)).congr
        (fun _ _ => Iff.rfl) fun tr o => (h4 h1 _ tr o).trans ?_
      have hz : (S.set (n + 4) (bit (!false))).num (n + 4) ≠ 0 := set_true_ne S (n + 4)
      rw [lines_cond, if_neg hz]
      exact Iff.rfl
    · exact (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.succ_pos 1)))).trans
        ((set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self n))).trans (set_val n hib))
    · exact (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self _))).trans (set_val _ (bit_lt _))
    · rw [decide_eq_true (Nat.pos_of_ne_zero hi0)]
      exact set_val _ (bit_lt _)
  · have o1 := onto_set R n (.lit i)
    have o2 := onto_set (R.set n i) (n + 1) (.lit 0)
    have o3 := onto_set ((R.set n i).set (n + 1) (bit false)) (n + 2) (.lit 1)
    rw [show (KExpr.lit i).val R = i from Nat.mod_eq_of_lt hib] at o1
    rw [show (KExpr.lit 0).val (R.set n i) = bit false from bit_mod false] at o2
    rw [show (KExpr.lit 1).val ((R.set n i).set (n + 1) (bit false)) = bit true from bit_mod true] at o3
    exact ((o1 _).trans (o2 _)).trans (o3 _)

end Gabbro.Core.Lang.M0a
