module

public import Core.Lang.M0a.Check
public import Core.Lang.M0a.Meaning
public import Core.Lang.M0a.Proofs.Sound.Facts

/-
  The table of the operators: where its condition follows, the operator has a result, and the facts about it hold.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

theorem maxWord_eq : maxWord = (wordBound : Int) - 1 := rfl

theorem word_le {n : Nat} (h : n < wordBound) : 0 ≤ (n : Int) ∧ (n : Int) ≤ maxWord := by
  rw [maxWord_eq]
  have := Int.ofNat_lt.mpr h
  omega

theorem lt_word {n : Nat} (h : (n : Int) ≤ maxWord) : n < wordBound := by
  rw [maxWord_eq] at h
  exact Int.ofNat_lt.mp (by omega)

variable {f : Facts} {σ : Nat → Int} {a b : Term} {x y : Nat}

/-- The operands of a rule: their terms stand for the words `x` and `y`. -/
structure Sides (f : Facts) (σ : Nat → Int) (a b : Term) (x y : Nat) : Prop where
  sat : f.Sat σ
  left : a.den σ = x
  right : b.den σ = y
  leftIn : a.v < f.tab.size
  rightIn : b.v < f.tab.size
  leftWord : x < wordBound
  rightWord : y < wordBound

theorem Op.run_word {o : Op} {z : Nat} (h : o.run x y = some z) (hx : x < wordBound) : z < wordBound := by
  have h0 : 0 < wordBound := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
  cases o with
  | add | mul =>
    rw [Op.run] at h
    split at h
    · cases h; assumption
    · cases h
  | sub =>
    rw [Op.run] at h
    split at h
    · cases h; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx
    · cases h
  | div =>
    rw [Op.run] at h
    split at h
    · cases h
    · cases h; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  | mod =>
    rw [Op.run] at h
    split at h
    · cases h
    · cases h; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
  | addW | subW | mulW => cases h; exact Nat.mod_lt _ h0

/-- The plain result of an operator. -/
def Op.plain : Op → Nat → Nat → Nat
  | .add, x, y | .addW, x, y => x + y
  | .sub, x, y | .subW, x, y => x - y
  | .mul, x, y | .mulW, x, y => x * y
  | .div, x, y => x / y
  | .mod, x, y => x % y

theorem Op.fits_run {o : Op} (h : Sides f σ a b x y) (hf : o.fits f a b = true) :
    o.run x y = some (o.plain x y) ∧ (o = .sub ∨ o = .subW → y ≤ x) ∧ (o = .div ∨ o = .mod → 0 < y) := by
  have ha := h.sat.high a
  have hb := h.sat.high b
  have hl := h.sat.low b
  rw [h.left] at ha
  rw [h.right] at hb hl
  have add : f.high a + f.high b ≤ maxWord → x + y < wordBound := fun h => lt_word (by rw [Int.natCast_add]; omega)
  have sub : f.diff b a ≤ 0 → y ≤ x := fun hd => by
    have := h.sat.diff b a
    rw [h.left, h.right] at this
    omega
  have mul : f.high a * f.high b ≤ maxWord → x * y < wordBound := fun h => by
    have h0 : (0 : Int) ≤ x := Int.natCast_nonneg x
    have h1 : (0 : Int) ≤ y := Int.natCast_nonneg y
    refine lt_word ?_
    rw [Int.natCast_mul]
    exact Int.le_trans (Int.mul_le_mul ha hb h1 (Int.le_trans h0 ha)) h
  have pos : 1 ≤ f.low b → 0 < y := fun h => by omega
  cases o with
  | add => exact ⟨if_pos (add (decide_eq_true_eq.mp hf)), nofun, nofun⟩
  | addW =>
    exact ⟨congrArg some (Nat.mod_eq_of_lt (add (decide_eq_true_eq.mp hf))), nofun, nofun⟩
  | sub => exact ⟨if_pos (sub (decide_eq_true_eq.mp hf)), fun _ => sub (decide_eq_true_eq.mp hf), nofun⟩
  | subW =>
    have h1 := sub (decide_eq_true_eq.mp hf)
    refine ⟨congrArg some ?_, fun _ => h1, nofun⟩
    have h2 := h.rightWord
    have h3 := h.leftWord
    rw [show x + (wordBound - y) = x - y + wordBound by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h3)
  | mul => exact ⟨if_pos (mul (decide_eq_true_eq.mp hf)), nofun, nofun⟩
  | mulW => exact ⟨congrArg some (Nat.mod_eq_of_lt (mul (decide_eq_true_eq.mp hf))), nofun, nofun⟩
  | div =>
    have h1 := pos (decide_eq_true_eq.mp hf)
    exact ⟨if_neg (Nat.ne_of_gt h1), nofun, fun _ => h1⟩
  | mod =>
    have h1 := pos (decide_eq_true_eq.mp hf)
    exact ⟨if_neg (Nat.ne_of_gt h1), nofun, fun _ => h1⟩

theorem const_den (hs : f.Sat σ) (h : a.isConst = true) : a.den σ = a.k := by
  rw [Term.den, beq_iff_eq.mp h, hs.zero, Int.zero_add]

/-- A term already known for the result. -/
theorem Op.known_den {o : Op} {t : Term} (h : Sides f σ a b x y) (hk : o.known a b = some t)
    (hs : o = .sub ∨ o = .subW → y ≤ x) (h0 : 0 < f.tab.size) :
    t.den σ = (o.plain x y : Nat) ∧ t.v < f.tab.size := by
  have h1 := h.left
  have h2 := h.right
  have hz := h.sat.zero
  have hc : ∀ n : Int, (Term.const n).den σ = n := fun n => by rw [Term.den, Term.const, hz, Int.zero_add]
  rw [Op.known.eq_def] at hk
  by_cases hc' : (a.isConst && b.isConst) = true
  · rw [if_pos hc'] at hk
    rw [Bool.and_eq_true] at hc'
    cases hk
    rw [const_den h.sat hc'.1] at h1
    rw [const_den h.sat hc'.2] at h2
    refine ⟨?_, h0⟩
    rw [hc, h1, h2]
    cases o with
    | add | addW => exact (Int.natCast_add _ _).symm
    | sub => exact (Int.ofNat_sub (hs (.inl rfl))).symm
    | subW => exact (Int.ofNat_sub (hs (.inr rfl))).symm
    | mul | mulW => exact (Int.natCast_mul _ _).symm
    | div => exact (Int.natCast_ediv _ _).symm
    | mod => exact (Int.natCast_emod _ _).symm
  · rw [if_neg hc'] at hk
    have add : (if b.isConst then some (⟨a.v, a.k + b.k⟩ : Term) else if a.isConst then some ⟨b.v, b.k + a.k⟩ else none) =
        some t → t.den σ = ((x + y : Nat) : Int) ∧ t.v < f.tab.size := fun hk => by
      rw [Int.natCast_add, ← h1, ← h2]
      split at hk
      · rename_i hb
        cases hk
        rw [const_den h.sat hb]
        exact ⟨(Int.add_assoc _ _ _).symm, h.leftIn⟩
      · split at hk
        · rename_i ha
          cases hk
          rw [const_den h.sat ha, Int.add_comm a.k]
          exact ⟨(Int.add_assoc _ _ _).symm, h.rightIn⟩
        · cases hk
    have sub : y ≤ x → (if b.isConst then some (⟨a.v, a.k - b.k⟩ : Term) else if a.v = b.v then
        some (.const (a.k - b.k)) else none) = some t → t.den σ = ((x - y : Nat) : Int) ∧ t.v < f.tab.size :=
      fun hle hk => by
      rw [Int.ofNat_sub hle, ← h1, ← h2]
      split at hk
      · rename_i hb
        cases hk
        rw [const_den h.sat hb]
        exact ⟨(Int.add_sub_assoc _ _ _).symm, h.leftIn⟩
      · split at hk
        · rename_i hv
          cases hk
          rw [hc, Term.den, Term.den, hv]
          exact ⟨by omega, h0⟩
        · cases hk
    cases o with
    | add | addW => exact add hk
    | sub => exact sub (hs (.inl rfl)) hk
    | subW => exact sub (hs (.inr rfl)) hk
    | _ => cases hk

/-- The facts of the table hold of a term that stands for the result. -/
theorem Op.facts_hold {o : Op} {r : Term} {τ : Nat → Int} (h : Sides f σ a b x y) (hl : a.den τ = x)
    (hb : b.den τ = y) (hz : (Term.const 0).den τ = 0) (hr : r.den τ = (o.plain x y : Nat))
    (h1 : o = .sub ∨ o = .subW → y ≤ x) (h2 : o = .div ∨ o = .mod → 1 ≤ f.low b ∧ 0 < y) :
    ∀ e ∈ o.facts f a b r, e.1.den τ ≤ e.2.1.den τ + e.2.2 := by
  have la := h.sat.low a
  have ua := h.sat.high a
  have lb := h.sat.low b
  have ub := h.sat.high b
  have dab := h.sat.diff a b
  have dba := h.sat.diff b a
  rw [h.left] at la ua
  rw [h.right] at lb ub
  rw [h.left, h.right] at dab dba
  have x0 : (0 : Int) ≤ x := Int.natCast_nonneg x
  have y0 : (0 : Int) ≤ y := Int.natCast_nonneg y
  have a0 : max 0 (f.low a) ≤ (x : Int) := Int.max_le.mpr ⟨x0, la⟩
  have b0 : max 0 (f.low b) ≤ (y : Int) := Int.max_le.mpr ⟨y0, lb⟩
  have a0' : 0 ≤ max 0 (f.low a) := Int.le_max_left _ _
  have b0' : 0 ≤ max 0 (f.low b) := Int.le_max_left _ _
  have add : r.den τ = (x : Int) + y → ∀ e ∈ [(a, r, -max 0 (f.low b)), (r, a, f.high b), (b, r, -max 0 (f.low a)),
      (r, b, f.high a)], e.1.den τ ≤ e.2.1.den τ + e.2.2 := fun hr e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> dsimp only <;> rw [hr] <;> (first | rw [hl] | rw [hb]) <;> omega
  have sub : r.den τ = (x : Int) - y → ∀ e ∈ [(Term.const 0, r, f.diff b a), (r, Term.const 0, f.diff a b),
      (a, r, f.high b), (r, a, -max 0 (f.low b))], e.1.den τ ≤ e.2.1.den τ + e.2.2 := fun hr e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> dsimp only <;> rw [hr] <;> (first | rw [hl] | rw [hz]) <;> omega
  have mul : r.den τ = (x : Int) * y → ∀ e ∈ [(Term.const 0, r, -(max 0 (f.low a) * max 0 (f.low b))),
      (r, Term.const 0, f.high a * f.high b)] ++ (if 1 ≤ max 0 (f.low b) then [(a, r, 0)] else []) ++
      (if 1 ≤ max 0 (f.low a) then [(b, r, 0)] else []), e.1.den τ ≤ e.2.1.den τ + e.2.2 := fun hr e he => by
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · rcases List.mem_cons.mp he with rfl | he
        · have := Int.mul_le_mul a0 b0 b0' x0
          dsimp only
          rw [hr, hz]
          omega
        · rw [List.mem_singleton.mp he]
          have := Int.mul_le_mul ua ub y0 (Int.le_trans x0 ua)
          dsimp only
          rw [hr, hz]
          omega
      · split at he
        · rw [List.mem_singleton.mp he]
          have : (1 : Int) ≤ y := by omega
          have := Int.mul_le_mul_of_nonneg_left this x0
          rw [Int.mul_one] at this
          dsimp only
          rw [hr, hl]
          omega
        · cases he
    · split at he
      · rw [List.mem_singleton.mp he]
        have : (1 : Int) ≤ x := by omega
        have := Int.mul_le_mul_of_nonneg_right this y0
        rw [Int.one_mul] at this
        dsimp only
        rw [hr, hb]
        omega
      · cases he
  cases o with
  | add | addW => exact add (hr.trans (Int.natCast_add _ _))
  | sub => exact sub (hr.trans (Int.ofNat_sub (h1 (.inl rfl))))
  | subW => exact sub (hr.trans (Int.ofNat_sub (h1 (.inr rfl))))
  | mul | mulW => exact mul (hr.trans (Int.natCast_mul _ _))
  | div =>
    obtain ⟨h3, h4⟩ := h2 (.inl rfl)
    replace hr : r.den τ = (x : Int) / y := hr.trans (Int.natCast_ediv _ _)
    have h4 : (0 : Int) < y := Int.ofNat_lt.mpr h4
    intro e he
    replace he : e ∈ [(Term.const 0, r, -(max 0 (f.low a) / f.high b)), (r, Term.const 0, f.high a / max 0 (f.low b)),
      (r, a, 0)] := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> dsimp only <;> rw [hr]
    · have h5 : max 0 (f.low a) / f.high b ≤ (x : Int) / y :=
        Int.le_ediv_of_mul_le h4 (Int.le_trans (Int.mul_le_mul_of_nonneg_left ub (Int.ediv_nonneg a0' (Int.le_trans y0 ub)))
          (Int.le_trans (Int.ediv_mul_le _ (Int.ne_of_gt (Int.lt_of_lt_of_le h4 ub))) a0))
      rw [hz]
      omega
    · have h5 : (0 : Int) < max 0 (f.low b) := by omega
      have h6 : (x : Int) / y ≤ f.high a / max 0 (f.low b) :=
        Int.le_ediv_of_mul_le h5 (Int.le_trans (Int.mul_le_mul_of_nonneg_left b0 (Int.ediv_nonneg x0 y0))
          (Int.le_trans (Int.ediv_mul_le _ (Int.ne_of_gt h4)) ua))
      rw [hz]
      omega
    · have := Int.ediv_le_self (y : Int) x0
      rw [hl]
      omega
  | mod =>
    obtain ⟨_, h4⟩ := h2 (.inr rfl)
    replace hr : r.den τ = (x : Int) % y := hr.trans (Int.natCast_emod _ _)
    have h4 : (0 : Int) < y := Int.ofNat_lt.mpr h4
    intro e he
    replace he : e ∈ [(r, a, 0), (r, b, -1)] := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> dsimp only <;> rw [hr]
    · have : x % y ≤ x := Nat.mod_le _ _
      rw [hl, ← Int.natCast_emod]
      omega
    · have := Int.emod_lt_of_pos (x : Int) h4
      rw [hb]
      omega

/-- What the evaluation of a number leaves: it has a value, and the term stands for it. -/
structure Valued (f : Facts) (σ : Nat → Int) (z : Option Nat) (t : Term) (g : Facts) (τ : Nat → Int) (w : Nat) :
    Prop where
  grows : Grows f σ g τ
  runs : z = some w
  den : t.den τ = w
  known : t.v < g.tab.size
  word : w < wordBound

/-- A new value for a word. -/
theorem fresh_valued {w : Nat} (h : f.Sat σ) (h0 : 0 < f.tab.size) (hw : w < wordBound) :
    ∃ τ, Valued f σ (some w) f.fresh.1 f.fresh.2 τ w := by
  obtain ⟨τ, h1, h2, h3⟩ := sat_fresh h h0 (word_le hw)
  exact ⟨τ, h1, rfl, h2, h3, hw⟩

theorem Op.eval_sound {cl : Bool} {o : Op} {t : Term} {g : Facts} (h : Sides f σ a b x y)
    (he : o.eval cl f a b = .ok (t, g)) : ∃ τ w, Valued f σ (o.run x y) t g τ w := by
  have h0 : 0 < f.tab.size := Nat.lt_of_le_of_lt (Nat.zero_le _) h.leftIn
  rw [Op.eval, h.sat.ok, Bool.false_and, if_neg Bool.false_ne_true] at he
  split at he
  · rename_i hf
    obtain ⟨h1, h2, h3⟩ := Op.fits_run h hf
    have hw := Op.run_word h1 h.leftWord
    split at he
    · rename_i t' hk
      cases he
      obtain ⟨h4, h5⟩ := Op.known_den h hk h2 h0
      exact ⟨σ, _, .refl h.sat, h1, h4, h5, hw⟩
    · split at he
      · cases he
      · cases he
        obtain ⟨τ, h4⟩ := fresh_valued h.sat h0 hw
        have h5 : Sides f.fresh.2 τ a b x y := ⟨h4.grows.sat, (h4.grows.agree.den h.leftIn).trans h.left,
          (h4.grows.agree.den h.rightIn).trans h.right, Nat.lt_of_lt_of_le h.leftIn h4.grows.size,
          Nat.lt_of_lt_of_le h.rightIn h4.grows.size, h.leftWord, h.rightWord⟩
        have h6 := Op.facts_hold (r := f.fresh.1) h h5.left h5.right (by
          rw [Term.den, Term.const, h5.sat.zero]; rfl) h4.den h2 fun ho => ⟨by
            rcases ho with rfl | rfl <;> exact decide_eq_true_eq.mp hf, h3 ho⟩
        have h7 := sat_addAll h4.grows.sat h6
        exact ⟨τ, _, h4.grows.trans h7, h1, h4.den, Nat.lt_of_lt_of_le h4.known h7.size, hw⟩
  · split at he
    · cases he
    · split at he
      · rename_i hwr
        cases he
        have : ∃ w, o.run x y = some w := by
          cases o <;> first | exact ⟨_, rfl⟩ | cases hwr
        obtain ⟨w, hw⟩ := this
        obtain ⟨τ, h4⟩ := fresh_valued h.sat h0 (Op.run_word hw h.leftWord)
        exact ⟨τ, w, hw ▸ h4⟩
      · cases he

end Gabbro.Core.Lang.M0a
