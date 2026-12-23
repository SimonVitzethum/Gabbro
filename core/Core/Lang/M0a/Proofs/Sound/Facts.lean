module

public import Core.Lang.M0a.Facts

/-
  What the facts of a place say of the values: the checker adds a fact only where it holds, and what it reads off holds.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

theorem maxWord_nonneg : (0 : Int) ≤ maxWord :=
  Int.sub_nonneg_of_le (Int.pow_pos (Int.ofNat_lt.mpr Nat.zero_lt_two))

/-- The number a term stands for. -/
def Term.den (σ : Nat → Int) (t : Term) : Int := σ t.v + t.k

/-- The facts hold of the values `σ`, all of them words. -/
structure Facts.Sat (f : Facts) (σ : Nat → Int) : Prop where
  ok : f.bot = false
  zero : σ 0 = 0
  word : ∀ v, 0 ≤ σ v ∧ σ v ≤ maxWord
  le : ∀ v w, σ v ≤ σ w + f.get v w

theorem Facts.Sat_erfuellbar : ∃ f : Facts, ∃ σ, f.Sat σ := by
  refine ⟨⟨false, #[]⟩, fun _ => 0, rfl, rfl, fun _ => ⟨Int.le_refl 0, ?_⟩, fun v w => ?_⟩
  · exact maxWord_nonneg
  · have : Facts.get ⟨false, #[]⟩ v w = maxWord := by
      rw [Facts.get, Array.getElem?_empty]
      rfl
    rw [this, Int.zero_add]
    exact maxWord_nonneg

theorem get_table (b : Bool) (n : Nat) (g : Nat → Nat → Int) (v w : Nat) :
    Facts.get ⟨b, table n g⟩ v w = if v < n ∧ w < n then g v w else maxWord := by
  rw [Facts.get, table]
  by_cases hv : v < n
  · rw [Array.getElem?_ofFn, dif_pos hv, Option.bind_some]
    by_cases hw : w < n
    · rw [Array.getElem?_ofFn, dif_pos hw, if_pos ⟨hv, hw⟩]
      rfl
    · rw [Array.getElem?_ofFn, dif_neg hw, if_neg fun h => hw h.2]
      rfl
  · rw [Array.getElem?_ofFn, dif_neg hv, if_neg fun h => hv h.1]
    rfl

theorem size_table (n : Nat) (g : Nat → Nat → Int) : (table n g).size = n := Array.size_ofFn

variable {f g : Facts} {σ τ : Nat → Int}

/-- A table whose entries hold. -/
theorem sat_table {n : Nat} {b : Bool} {t : Nat → Nat → Int} (h0 : b = false) (h1 : σ 0 = 0)
    (h2 : ∀ v, 0 ≤ σ v ∧ σ v ≤ maxWord) (h3 : ∀ v w, v < n → w < n → σ v ≤ σ w + t v w) :
    Facts.Sat ⟨b, table n t⟩ σ := by
  refine ⟨h0, h1, h2, fun v w => ?_⟩
  rw [get_table]
  split
  · rename_i h
    exact h3 v w h.1 h.2
  · have := h2 v
    have := h2 w
    omega

theorem sat_start : Facts.start.Sat fun _ => 0 := by
  exact sat_table rfl rfl (fun _ => ⟨Int.le_refl 0, maxWord_nonneg⟩) fun _ _ _ _ => Int.le_refl 0

/-- The values `τ` go on from `σ` for the values the facts `f` know. -/
def Agree (f : Facts) (σ τ : Nat → Int) : Prop := ∀ v, v < f.tab.size → τ v = σ v

theorem Agree.den {t : Term} (h : Agree f σ τ) (ht : t.v < f.tab.size) : t.den τ = t.den σ := by
  rw [Term.den, Term.den, h _ ht]

/-- What a check of a number leaves: more values, and every old one as it was. -/
structure Grows (f : Facts) (σ : Nat → Int) (g : Facts) (τ : Nat → Int) : Prop where
  size : f.tab.size ≤ g.tab.size
  agree : Agree f σ τ
  sat : g.Sat τ

theorem Grows.refl (h : f.Sat σ) : Grows f σ f σ := ⟨Nat.le_refl _, fun _ _ => rfl, h⟩

theorem Grows.trans {h : Facts} {υ : Nat → Int} (h1 : Grows f σ g τ) (h2 : Grows g τ h υ) : Grows f σ h υ :=
  ⟨Nat.le_trans h1.size h2.size, fun v hv => (h2.agree v (Nat.lt_of_lt_of_le hv h1.size)).trans (h1.agree v hv), h2.sat⟩

theorem sat_fresh {x : Int} (h : f.Sat σ) (hs : 0 < f.tab.size) (hx : 0 ≤ x ∧ x ≤ maxWord) :
    ∃ τ, Grows f σ f.fresh.2 τ ∧ f.fresh.1.den τ = x ∧ f.fresh.1.v < f.fresh.2.tab.size := by
  have hne : ∀ v, v < f.tab.size → (if v = f.tab.size then x else σ v) = σ v := fun v hv => if_neg (Nat.ne_of_lt hv)
  refine ⟨fun v => if v = f.tab.size then x else σ v, ⟨?_, hne, sat_table h.ok ?_ (fun v => ?_) fun v w _ _ => ?_⟩, ?_, ?_⟩
  · rw [Facts.fresh, size_table]
    exact Nat.le_succ _
  · exact (hne 0 hs).trans h.zero
  · split
    · exact hx
    · exact h.word v
  · have h0 := h.zero
    split
    · split
      · omega
      · have := h.le 0 w
        omega
    · split
      · have := h.le v 0
        omega
      · exact h.le v w
  · rw [Term.den, Facts.fresh, if_pos rfl, Int.add_zero]
  · rw [Facts.fresh, size_table]
    exact Nat.lt_succ_self _

theorem sat_add {s t : Term} {k : Int} (h : f.Sat σ) (hk : s.den σ ≤ t.den σ + k) : Grows f σ (f.add s t k) σ := by
  rw [Term.den, Term.den] at hk
  rw [Facts.add]
  split
  · exact .refl h
  · split
    · have := h.le t.v s.v
      omega
    · refine ⟨Nat.le_of_eq (size_table _ _).symm, fun _ _ => rfl, sat_table h.ok h.zero h.word fun v w _ _ => ?_⟩
      have h1 := h.le v w
      have h2 := h.le v s.v
      have h3 := h.le t.v w
      omega

theorem Facts.Sat.diff (h : f.Sat σ) (s t : Term) : s.den σ ≤ t.den σ + f.diff s t := by
  have := h.le s.v t.v
  rw [Term.den, Term.den, Facts.diff]
  omega

theorem Facts.Sat.follows {s t : Term} {k : Int} (h : f.Sat σ) (hf : f.follows s t k = true) :
    s.den σ ≤ t.den σ + k := by
  rw [Facts.follows, h.ok, Bool.false_or, decide_eq_true_eq] at hf
  have := h.diff s t
  omega

theorem Facts.Sat.low (h : f.Sat σ) (t : Term) : f.low t ≤ t.den σ := by
  have := h.le 0 t.v
  have := h.zero
  rw [Facts.low, Term.den]
  omega

theorem Facts.Sat.high (h : f.Sat σ) (t : Term) : t.den σ ≤ f.high t := by
  have := h.le t.v 0
  have := h.zero
  rw [Facts.high, Term.den]
  omega

theorem sat_addAll : ∀ {l : List (Term × Term × Int)} {f : Facts}, f.Sat σ →
    (∀ x ∈ l, x.1.den σ ≤ x.2.1.den σ + x.2.2) → Grows f σ (l.foldl (fun f x => f.add x.1 x.2.1 x.2.2) f) σ
  | [], _, h, _ => .refl h
  | x :: _, _, h, hl =>
    have h1 := sat_add h (hl x List.mem_cons_self)
    h1.trans (sat_addAll h1.sat fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-- What holds of one of two is what both have in common. -/
theorem sat_join (h : f.Sat σ ∨ g.Sat σ) : (f.join g).Sat σ := by
  rw [Facts.join]
  split
  · rename_i hf
    rcases h with h | h
    · rw [h.ok] at hf
      cases hf
    · exact h
  · split
    · rename_i hg
      rcases h with h | h
      · exact h
      · rw [h.ok] at hg
        cases hg
    · rcases h with h | h
      · refine sat_table rfl h.zero h.word fun v w _ _ => ?_
        have := h.le v w
        omega
      · refine sat_table rfl h.zero h.word fun v w _ _ => ?_
        have := h.le v w
        omega

theorem size_join (h : f.tab.size = g.tab.size) : (f.join g).tab.size = f.tab.size := by
  rw [Facts.join]
  split
  · exact h.symm
  · split
    · rfl
    · exact size_table _ _

theorem size_view (ts : List Term) : (f.view ts).tab.size = ts.length + 1 := by
  rw [Facts.view, size_table, List.size_toArray, List.length_cons]

/-- The facts among some terms hold of what the terms stand for. -/
theorem sat_view {ts : List Term} (h : f.Sat σ) (hw : ∀ t ∈ ts, 0 ≤ t.den σ ∧ t.den σ ≤ maxWord) :
    (f.view ts).Sat fun v => ((Term.const 0 :: ts).toArray.getD v (.const 0)).den σ := by
  have h0 : (Term.const 0).den σ = 0 := by
    rw [Term.den, Term.const, h.zero]
    rfl
  have hm := h.word 0
  refine sat_table h.ok h0 (fun v => ?_) fun v w _ _ => h.diff _ _
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  cases he : (Term.const 0 :: ts)[v]? with
  | none =>
    rw [Option.getD_none, h0]
    omega
  | some t =>
    rw [Option.getD_some]
    rcases List.mem_cons.mp (List.mem_of_getElem? he) with rfl | ht
    · rw [h0]
      omega
    · exact hw t ht

end Gabbro.Core.Lang.M0a
