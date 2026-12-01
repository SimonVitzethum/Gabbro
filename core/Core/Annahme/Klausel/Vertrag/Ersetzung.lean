module

public import Core.Annahme.Klausel.Vertrag.Daten

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core.Ast
open Vc

theorem getAt_setAt_same : ∀ (i : Nat) (l : List Val) (v w : Val),
    getAt i l = some w → getAt i (setAt i v l) = some v := by
  intro i l
  induction i generalizing l with
  | zero =>
      intro v w h
      cases l with
      | nil => cases h
      | cons _ _ => exact rfl
  | succ i ih =>
      intro v w h
      cases l with
      | nil => cases h
      | cons _ _ => exact ih _ _ _ h

/-- Reading any other slot is unaffected by the replacement. -/
theorem getAt_setAt_ne : ∀ (i j : Nat) (l : List Val) (v x : Val),
    i ≠ j → getAt j l = some x → getAt j (setAt i v l) = some x := by
  intro i j l
  induction i generalizing j l with
  | zero =>
      intro v x hne h
      cases j with
      | zero => exact (hne rfl).elim
      | succ j =>
          cases l with
          | nil => cases h
          | cons _ _ => exact h
  | succ i ih =>
      intro v x hne h
      cases j with
      | zero =>
          cases l with
          | nil => cases h
          | cons _ _ => exact rfl
      | succ j =>
          cases l with
          | nil => cases h
          | cons _ _ => exact ih _ _ _ _ (fun same => hne (congrArg Nat.succ same)) h

/-- Reading any slot of a replacement within bounds recovers the stored list entry. -/
theorem getAt_setAt_eq : ∀ (i j : Nat) (l : List Val) (v : Val),
    i < l.length → i ≠ j → getAt j (setAt i v l) = getAt j l := by
  intro i j l v hlt hne
  cases h : getAt j l with
  | none =>
      have hnone : getAt j (setAt i v l) = none := by
        induction i generalizing j l with
        | zero =>
            cases l with
            | nil => exact (Nat.not_lt_zero _ hlt).elim
            | cons x xs =>
                cases j with
                | zero => cases h
                | succ j => exact h
        | succ i ih =>
            cases l with
            | nil => exact (Nat.not_lt_zero _ hlt).elim
            | cons x xs =>
                cases j with
                | zero =>
                    cases h
                | succ j =>
                    simp only [setAt, getAt] at h ⊢
                    exact ih _ _ (by simp only [List.length_cons, Nat.succ_lt_succ] at hlt ⊢; exact hlt)
                      (fun same => hne (congrArg Nat.succ same)) h
      rw [hnone, h]
  | some x =>
      rw [getAt_setAt_ne i j l v x hne h, h]

/-- A present slot index exists. -/
theorem getAt_of_lt : ∀ (i : Nat) (l : List α), i < l.length → ∃ w, getAt i l = some w := by
  intro i l
  induction i generalizing l with
  | zero =>
      intro h
      cases l with
      | nil => exact (Nat.not_lt_zero _ h).elim
      | cons x _ => exact ⟨x, rfl⟩
  | succ i ih =>
      intro h
      cases l with
      | nil => exact (Nat.not_lt_zero _ h).elim
      | cons _ xs => exact ih xs (by simp only [List.length_cons, Nat.succ_lt_succ] at h ⊢; exact h)

/-- Replacing a slot preserves the length within bounds. -/
theorem length_setAt_of_lt (i : Nat) (l : List Val) (v : Val) (hi : i < l.length) :
    (setAt i v l).length = l.length := by
  induction i generalizing l with
  | zero =>
      cases l with
      | nil => exact (Nat.not_lt_zero _ hi).elim
      | cons _ _ => exact rfl
  | succ i ih =>
      cases l with
      | nil => exact (Nat.not_lt_zero _ hi).elim
      | cons _ xs =>
          simp only [setAt, List.length_cons]
          exact congrArg (· + 1)
            (ih xs (by simp only [List.length_cons, Nat.succ_lt_succ] at hi ⊢; exact hi))

/-- Replacements at distinct slots commute. -/
theorem setAt_commute (i j : Nat) (l : List Val) (v w : Val) (hne : i ≠ j) :
    setAt i v (setAt j w l) = setAt j w (setAt i v l) := by
  induction i generalizing j l with
  | zero =>
      cases j with
      | zero => exact (hne rfl).elim
      | succ j =>
          cases l with
          | nil => exact rfl
          | cons _ _ => exact rfl
  | succ i ih =>
      cases j with
      | zero =>
          cases l with
          | nil => exact rfl
          | cons _ _ => exact rfl
      | succ j =>
          cases l with
          | nil => exact rfl
          | cons x xs =>
              simp only [setAt]
              exact congrArg (x :: ·) (ih j xs (fun same => hne (congrArg Nat.succ same)))

/-- Evaluation commutes with substitution on integer-precise terms. -/
theorem evalTerm_subst (env : Env) (i : Nat) (t : Term) (v : Val)
    (hv : evalTerm env t = v) (hvInt : ∃ z : Int, v = .int z)
    (hi : i < env.now.length) :
    ∀ (u : Term), intTermOk u → evalTerm (setEnv env i v) u = evalTerm env (substTerm i t u) := by
  obtain ⟨z, rfl⟩ := hvInt
  intro u
  induction u with
  | intLit _ => intro; exact rfl
  | intVar j =>
      intro hok
      by_cases same : j = i
      · subst same
        obtain ⟨w, hw⟩ := getAt_of_lt i env.now hi
        have hget := getAt_setAt_same i env.now (.int z) w hw
        have hsubst : substTerm i t (intVar i) = t := by
          simp only [substTerm, eq_self_iff_true, if_true]
        rw [hsubst, hv]
        simp only [evalTerm, setEnv, hget]
      · have hne : i ≠ j := fun h => same h.symm
        have hsubst : substTerm i t (intVar j) = intVar j := by
          simp only [substTerm, if_neg same]
        rw [hsubst]
        simp only [evalTerm, setEnv]
        exact congrArg _ (getAt_setAt_eq i j env.now (.int z) hi hne)
  | oldIntVar j =>
      intro
      simp only [evalTerm, substTerm, setEnv]
  | intAdd a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [evalTerm, substTerm]
      rw [iha ha, ihb hb]
  | intNeg a ih =>
      intro hok
      simp only [evalTerm, substTerm]
      rw [ih hok]
  | intMulConst k a ih =>
      intro hok
      simp only [evalTerm, substTerm]
      rw [ih hok]
  | boolLit _ => intro; exact rfl
  | boolVar _ => intro hok; exact hok.elim
  | bitLit _ _ => intro; exact rfl
  | bitVar _ => intro hok; exact hok.elim
  | bitAdd _ _ => intro hok; exact hok.elim
  | bitNot _ => intro hok; exact hok.elim
  | arrVar _ => intro hok; exact hok.elim
  | arrSelect _ _ _ => intro hok; exact hok.elim
  | arrStore _ _ _ _ => intro hok; exact hok.elim
  | ufApp _ _ _ => intro hok; exact hok.elim
  | setVar _ => intro hok; exact hok.elim
  | setEmpty => intro; exact rfl
  | setInsert _ _ => intro hok; exact hok.elim
  | setCard _ => intro hok; exact hok.elim
  | intMul a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [evalTerm, substTerm]
      rw [iha ha, ihb hb]

/-- Satisfaction commutes with substitution on integer-precise formulas. -/
theorem holdsBool_subst (env : Env) (i : Nat) (t : Term) (v : Val)
    (hv : evalTerm env t = v) (hvInt : ∃ z : Int, v = .int z)
    (hi : i < env.now.length) :
    ∀ (f : Form), intFormOk f → holdsBool (setEnv env i v) f = holdsBool env (substForm i t f) := by
  obtain ⟨z, rfl⟩ := hvInt
  intro f
  induction f with
  | truth => intro; exact rfl
  | falsity => intro; exact rfl
  | notF f ih =>
      intro hok
      simp only [holdsBool, substForm]
      rw [ih hok]
  | andF a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, substForm]
      rw [iha ha, ihb hb]
  | orF a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, substForm]
      rw [iha ha, ihb hb]
  | impF a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, substForm]
      rw [iha ha, ihb hb]
  | eqF a b =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, substForm]
      rw [evalTerm_subst env i t (.int z) hv ⟨z, rfl⟩ hi a ha,
        evalTerm_subst env i t (.int z) hv ⟨z, rfl⟩ hi b hb]
  | leF a b =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, substForm]
      rw [evalTerm_subst env i t (.int z) hv ⟨z, rfl⟩ hi a ha,
        evalTerm_subst env i t (.int z) hv ⟨z, rfl⟩ hi b hb]
  | ltF a b =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, substForm]
      rw [evalTerm_subst env i t (.int z) hv ⟨z, rfl⟩ hi a ha,
        evalTerm_subst env i t (.int z) hv ⟨z, rfl⟩ hi b hb]
  | memF _ _ => intro hok; exact hok.elim
  | forallIntF _ _ _ _ => intro hok; exact hok.elim
  | forallIndexF _ _ _ => intro hok; exact hok.elim
  | forallSetF _ _ _ => intro hok; exact hok.elim


end Gabbro.Core.Annahme.Klausel.Vertrag
