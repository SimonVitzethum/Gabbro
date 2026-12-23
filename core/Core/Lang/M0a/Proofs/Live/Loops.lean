module

public import Core.Lang.M0a.Proofs.Live.Stops
public import Core.Lang.M0a.Proofs.Run.Expr

/-
  The two loops of the lines end: the looks for an answer count down, and the measure of a loop of the source becomes
  smaller with every pass, since its lines check it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {R S T : Regs} {vs : Homes} {tr : List Exchange} {n g l x : Nat} {m : Num}

/-- The looks left at the test of `looks`, from any registers. -/
def lookSize (n : Nat) (R : Regs) : Nat :=
  if R.num (n + 2) = 0 then 0 else if 0 < R.num n ∧ R.num n ≤ wordBound then R.num n else wordBound + 1

theorem look_pass {p : Nat} (h : Pass (n + 2) (lookLines p n) T S) : lookSize n T < lookSize n S := by
  obtain ⟨h0, tr, h⟩ := h
  rw [lookLines] at h
  cases h with
  | atom hd h =>
    cases hd with
    | @take _ _ _ w =>
      cases h with
      | atom hd h =>
        cases hd
        cases h with
        | set h =>
          cases h with
          | set h =>
            cases h
            generalize hU : Regs.set _ (n + 1) _ = U
            have hUn : U.num n = S.num n := by
              rw [← hU]
              exact set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self n))
            generalize hV : U.set n _ = V
            have hVn : V.num n = (S.num n + wordBound - 1) % wordBound := by
              rw [← hV, set_num, ← hUn]
              show (_ + _ - 1 % wordBound % wordBound) % wordBound % wordBound = _
              rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt one_lt_word]
              rfl
            rw [lookSize]
            split
            · rw [lookSize, if_neg h0]
              split
              · rename_i h1
                exact h1.1
              · exact Nat.succ_pos _
            · rename_i h1
              have h2 : (V.set (n + 2) (KExpr.val V
                  (.bin .land (KExpr.reg (n + 1)).isZero (.bin .lt (.lit 0) (.reg n))))).num n
                  = V.num n := set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_add_of_pos_right Nat.two_pos))
              have h3 : 0 < V.num n := by
                by_contra hz
                refine h1 ?_
                rw [set_num]
                show Nat.land _ (KExpr.val V (.bin .lt (.lit 0) (.reg n))) % _ % _ = 0
                rw [lt_val, show (KExpr.lit 0).val V = 0 from Nat.zero_mod _,
                  show (KExpr.reg n).val V = V.num n from rfl, decide_eq_false hz]
                show Nat.land _ 0 % _ % _ = 0
                rw [show ∀ z, Nat.land z 0 = 0 from Nat.and_zero]
                rfl
              have h4 : V.num n < wordBound := by rw [hVn]; exact Nat.mod_lt _ word_pos
              rw [h2, if_pos ⟨h3, Nat.le_of_lt h4⟩, lookSize, if_neg h0]
              split
              · rename_i h5
                have h6 : S.num n + wordBound - 1 = (S.num n - 1) + wordBound := by omega
                rw [hVn, h6, Nat.add_mod_right]
                exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.sub_lt h5.1 Nat.one_pos)
              · exact Nat.lt_succ_of_lt h4

theorem looks_fall (p n : Nat) : Falls (n + 2) (lookLines p n) :=
  ⟨lookSize n, wordBound + 1, fun S _ => by
    unfold lookSize
    split
    · exact Nat.zero_le _
    · split
      · rename_i h; exact Nat.le_succ_of_le h.2
      · exact Nat.le_refl _, fun _ _ h => look_pass h⟩

/-- The measure as one expression. -/
def Num.mark (vs : Homes) (m : Num) : KExpr := match m.measure.2 with
  | none => m.measure.1.low vs
  | some b => .bin .sub (m.measure.1.low vs) (b.low vs)

/-- The measure kept in the registers `x` and `x + 1`. -/
def Num.kept (m : Num) (x : Nat) : KExpr := match m.measure.2 with
  | none => .reg x
  | some _ => .bin .sub (.reg x) (.reg (x + 1))

/-- The registers of the measure lie below `n`. -/
def Num.Under (vs : Homes) (n : Nat) (m : Num) : Prop :=
  (∀ r ∈ (m.measure.1.low vs).regs, r < n) ∧ ∀ b, m.measure.2 = some b → ∀ r ∈ (b.low vs).regs, r < n

theorem Num.Under.mark (h : m.Under vs n) (hs : ∀ r, r < n → S.num r = R.num r) :
    (m.mark vs).val S = (m.mark vs).val R := by
  refine val_same fun r hr => hs r ?_
  rw [Num.mark] at hr
  split at hr
  · exact h.1 r hr
  · rename_i b hb
    exact (List.mem_append.mp hr).elim (h.1 r) (h.2 b hb r)

theorem kept_same (hs : ∀ r, x ≤ r → r < x + m.measureRegs → S.num r = R.num r) :
    (m.kept x).val S = (m.kept x).val R := by
  refine val_same fun r hr => ?_
  rw [Num.kept] at hr
  rw [Num.measureRegs] at hs
  split at hr
  · rename_i h
    rw [h] at hs
    rw [List.mem_singleton.mp hr]
    exact hs x (Nat.le_refl x) (Nat.lt_succ_self x)
  · rename_i b h
    rw [h] at hs
    rcases List.mem_append.mp hr with hr | hr <;> rw [List.mem_singleton.mp hr]
    · exact hs x (Nat.le_refl x) (Nat.lt_add_of_pos_right Nat.two_pos)
    · exact hs (x + 1) (Nat.le_succ x) (Nat.lt_succ_self _)

/-- The start of a pass keeps the measure. -/
theorem start_kept {k : KCode} (hu : m.Under vs x) (h : Lines R (measureStart vs m x k) tr (.fin T)) :
    ∃ S tr', (m.kept x).val S ≤ (m.mark vs).val R ∧ (∀ r, r < x → S.num r = R.num r) ∧ Lines S k tr' (.fin T) := by
  rw [measureStart] at h
  rw [Num.kept, Num.mark]
  cases h with
  | set h =>
    split at h
    · rename_i hm
      rw [hm]
      exact ⟨_, _, by dsimp only [KExpr.val]; rw [set_num]; exact Nat.mod_le _ _, fun r hr => set_num_ne _ _
          (Nat.ne_of_lt hr), h⟩
    · rename_i b hm
      rw [hm]
      cases h with
      | set h =>
        refine ⟨_, _, Nat.le_of_eq ?_, fun r hr => (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hr))).trans
          (set_num_ne _ _ (Nat.ne_of_lt hr)), h⟩
        have h1 : (b.low vs).val (R.set x ((m.measure.1.low vs).val R)) = (b.low vs).val R :=
          val_same fun r hr => set_num_ne _ _ (Nat.ne_of_lt (hu.2 b hm r hr))
        dsimp only [KExpr.val]
        rw [set_num, set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self x)),
          set_num, h1]
        show (_ % wordBound + wordBound - _ % wordBound % wordBound) % wordBound =
          (_ + wordBound - _ % wordBound) % wordBound
        rw [Nat.mod_mod, Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt _ word_pos)),
          Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt _ word_pos)), Nat.mod_add_mod]

/-- The end of a pass goes on only with a smaller measure. -/
theorem end_smaller {k : KCode} (hu : m.Under vs n) (hx : x + m.measureRegs ≤ n)
    (h : Lines R (measureEnd vs m x n k) tr (.fin T)) :
    ∃ S tr', (m.mark vs).val R < (m.kept x).val R ∧ (∀ r, r < n → S.num r = R.num r) ∧ Lines S k tr' (.fin T) := by
  have hk := fun S => kept_same (m := m) (x := x) (R := R) (S := S)
  have hq := fun S => hu.mark (R := R) (S := S)
  rw [measureEnd] at h
  split at h
  · rename_i hm
    rw [Num.kept, Num.mark, hm]
    obtain ⟨h1, v, _, h2⟩ := assert_lt h
    exact ⟨_, _, h1, fun r hr => set_num_ne _ _ (Nat.ne_of_lt hr), h2⟩
  · rename_i b hm
    have e1 : m.kept x = .bin .sub (.reg x) (.reg (x + 1)) := by rw [Num.kept, hm]
    have e2 : m.mark vs = .bin .sub (m.measure.1.low vs) (b.low vs) := by rw [Num.mark, hm]
    obtain ⟨v, _, h⟩ := set_assert h
    obtain ⟨h1, w, _, h2⟩ := assert_lt h
    have h3 : ∀ r, r < n → (R.set n v).num r = R.num r := fun r hr => set_num_ne _ _ (Nat.ne_of_lt hr)
    rw [← e1, ← e2, hk _ fun r _ hr => h3 r (Nat.lt_of_lt_of_le hr hx), hq _ h3] at h1
    exact ⟨_, _, h1, fun r hr => (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hr))).trans (h3 r hr), h2⟩

/-- A pass of a loop of the source makes its measure smaller. -/
theorem measure_pass {c : Cond} {invs : List Cond} {y tl : KCode} {ends : Bool} (hu : m.Under vs n) (hn : n ≤ g)
    (hl : g + 1 + m.measureRegs ≤ l) (hy : y.Leaves fun r => g + 1 ≤ r ∧ r < g + 1 + m.measureRegs)
    (he : ends = true → y.Never) (ht : tl = if ends then .done else loopTail vs c invs m g l)
    (h : Pass g (measureStart vs m (g + 1) (y.app tl)) T S) : (m.mark vs).val T < (m.mark vs).val S := by
  obtain ⟨_, tr, h⟩ := h
  have hug : m.Under vs (g + 1) := ⟨fun r hr => Nat.lt_of_lt_of_le (hu.1 r hr) (Nat.le_succ_of_le hn),
    fun b hb r hr => Nat.lt_of_lt_of_le (hu.2 b hb r hr) (Nat.le_succ_of_le hn)⟩
  obtain ⟨S1, _, h1, _, h⟩ := start_kept hug h
  refine Nat.lt_of_lt_of_le ?_ h1
  rcases (lines_app _ _ _ _ _).mp h with ⟨_, _, S2, _, h2, h⟩ | ⟨_, h⟩
  · cases ends with
    | true => exact (he rfl _ _ _ h2).elim
    | false =>
      subst ht
      rw [if_neg Bool.false_ne_true, loopTail, assertAll_app] at h
      rcases (lines_app _ _ _ _ _).mp h with ⟨_, _, S3, _, h3, h⟩ | ⟨_, h⟩
      · have p3 := KCode.Soft.past h3 (assertAll_soft invs (Nat.le_refl l)) _ rfl
        have hli : l ≤ l + invs.length := Nat.le_add_right _ _
        obtain ⟨S4, _, h5, h6, h7⟩ := end_smaller (n := l + invs.length)
          ⟨fun r hr => Nat.lt_of_lt_of_le (hug.1 r hr) (by omega), fun b hb r hr =>
            Nat.lt_of_lt_of_le (hug.2 b hb r hr) (by omega)⟩ (Nat.le_trans hl hli) h
        have p8 := KCode.Soft.past h7 (test_soft c (Nat.le_refl g)) _ rfl
        rw [hu.mark fun r hr => (p8.num r (Nat.lt_of_lt_of_le hr hn)).trans (h6 r (by omega))]
        refine Nat.lt_of_lt_of_eq h5 (kept_same fun r h9 h10 => ?_)
        exact (p3.num r (Nat.lt_of_lt_of_le h10 hl)).trans (KCode.Leaves.num h2 ⟨h9, h10⟩ hy _ rfl)
      · exact h.elim
  · exact h.elim

theorem measure_falls {c : Cond} {invs : List Cond} {y tl : KCode} {ends : Bool} (hu : m.Under vs n) (hn : n ≤ g)
    (hl : g + 1 + m.measureRegs ≤ l) (hy : y.Leaves fun r => g + 1 ≤ r ∧ r < g + 1 + m.measureRegs)
    (he : ends = true → y.Never) (ht : tl = if ends then .done else loopTail vs c invs m g l) :
    Falls g (measureStart vs m (g + 1) (y.app tl)) :=
  ⟨(m.mark vs).val, wordBound, fun _ hS => Nat.le_of_lt (val_lt hS _), fun _ _ h => measure_pass hu hn hl hy he ht h⟩

end Gabbro.Core.Lang.M0a
