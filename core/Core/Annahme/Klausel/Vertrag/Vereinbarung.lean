module

public import Core.Annahme.Klausel.Vertrag.Daten
public import Core.Annahme.Klausel.Vertrag.Ersetzung

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core.Ast
open Vc

/-- Free variable slots of a term. -/
def fVT : Term → List Nat
  | .intLit _ => []
  | .intVar j => [j]
  | .oldIntVar j => [j]
  | .intAdd a b => fVT a ++ fVT b
  | .intNeg a => fVT a
  | .intMulConst _ a => fVT a
  | .boolLit _ => []
  | .boolVar j => [j]
  | .bitLit _ _ => []
  | .bitVar j => [j]
  | .bitAdd a b => fVT a ++ fVT b
  | .bitNot a => fVT a
  | .arrVar j => [j]
  | .arrSelect a b => fVT a ++ fVT b
  | .arrStore a b c => fVT a ++ fVT b ++ fVT c
  | .ufApp _ _ a => fVT a
  | .setVar j => [j]
  | .setEmpty => []
  | .setInsert a b => fVT a ++ fVT b
  | .setCard a => fVT a
  | .intMul a b => fVT a ++ fVT b

/-- Free variable slots of a formula. -/
def fVForm : Form → List Nat
  | .truth => []
  | .falsity => []
  | .notF f => fVForm f
  | .andF a b => fVForm a ++ fVForm b
  | .orF a b => fVForm a ++ fVForm b
  | .impF a b => fVForm a ++ fVForm b
  | .eqF a b => fVT a ++ fVT b
  | .leF a b => fVT a ++ fVT b
  | .ltF a b => fVT a ++ fVT b
  | .memF a b => fVT a ++ fVT b
  | .forallIntF j _ _ f => fVForm f |>.erase j
  | .forallIndexF j a f => (fVT a ++ fVForm f) |>.erase j
  | .forallSetF j a f => (fVT a ++ fVForm f) |>.erase j

/-- Evaluation only reads agreement slots on integer-precise terms. -/
theorem evalTerm_agree (E1 E2 : Env) (u : Term) (hok : intTermOk u)
    (hagree : ∀ j ∈ fVT u, getAt j E1.now = getAt j E2.now) :
    evalTerm E1 u = evalTerm E2 u := by
  induction u with
  | intLit _ => exact rfl
  | intVar j =>
      simp only [evalTerm, fVT] at hagree ⊢
      have hmem : j ∈ [j] := List.mem_singleton.mpr rfl
      rw [hagree j hmem]
  | oldIntVar _ => exact hok.elim
  | intAdd a b iha ihb =>
      obtain ⟨ha, hb⟩ := hok
      simp only [evalTerm, fVT] at hagree ⊢
      rw [iha ha (fun j mem => hagree j (List.mem_append_left _ mem)),
        ihb hb (fun j mem => hagree j (List.mem_append_right _ mem))]
  | intNeg a ih =>
      simp only [evalTerm, fVT] at hagree ⊢
      rw [ih hok hagree]
  | intMulConst _ a ih =>
      simp only [evalTerm, fVT] at hagree ⊢
      rw [ih hok hagree]
  | boolLit _ => exact rfl
  | boolVar _ => exact hok.elim
  | bitLit _ _ => exact rfl
  | bitVar _ => exact hok.elim
  | bitAdd _ _ => exact hok.elim
  | bitNot _ => exact hok.elim
  | arrVar _ => exact hok.elim
  | arrSelect _ _ _ => exact hok.elim
  | arrStore _ _ _ _ => exact hok.elim
  | ufApp _ _ _ => exact hok.elim
  | setVar _ => exact hok.elim
  | setEmpty => exact rfl
  | setInsert _ _ => exact hok.elim
  | setCard _ => exact hok.elim
  | intMul a b iha ihb =>
      obtain ⟨ha, hb⟩ := hok
      simp only [evalTerm, fVT] at hagree ⊢
      rw [iha ha (fun j mem => hagree j (List.mem_append_left _ mem)),
        ihb hb (fun j mem => hagree j (List.mem_append_right _ mem))]

/-- Integer projection only reads agreement slots on integer-precise terms. -/
theorem evalInt_agree (E1 E2 : Env) (u : Term) (hok : intTermOk u)
    (hagree : ∀ j ∈ fVT u, getAt j E1.now = getAt j E2.now) :
    evalInt E1 u = evalInt E2 u := by
  have h := evalTerm_agree E1 E2 u hok hagree
  simp only [evalInt, h]

/-- Satisfaction only reads agreement slots on integer-precise formulas. -/
theorem holdsBool_agree (E1 E2 : Env) (φ : Form) (hok : intFormOk φ)
    (hagree : ∀ j ∈ fVForm φ, getAt j E1.now = getAt j E2.now) :
    holdsBool E1 φ = holdsBool E2 φ := by
  induction φ with
  | truth => exact rfl
  | falsity => exact rfl
  | notF f ih =>
      simp only [holdsBool, fVForm] at hagree ⊢
      rw [ih hok hagree]
  | andF a b iha ihb =>
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, fVForm] at hagree ⊢
      rw [iha ha (fun j mem => hagree j (List.mem_append_left _ mem)),
        ihb hb (fun j mem => hagree j (List.mem_append_right _ mem))]
  | orF a b iha ihb =>
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, fVForm] at hagree ⊢
      rw [iha ha (fun j mem => hagree j (List.mem_append_left _ mem)),
        ihb hb (fun j mem => hagree j (List.mem_append_right _ mem))]
  | impF a b iha ihb =>
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, fVForm] at hagree ⊢
      rw [iha ha (fun j mem => hagree j (List.mem_append_left _ mem)),
        ihb hb (fun j mem => hagree j (List.mem_append_right _ mem))]
  | eqF a b =>
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, fVForm] at hagree ⊢
      rw [evalTerm_agree E1 E2 a ha (fun j mem => hagree j (List.mem_append_left _ mem)),
        evalTerm_agree E1 E2 b hb (fun j mem => hagree j (List.mem_append_right _ mem))]
  | leF a b =>
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, fVForm] at hagree ⊢
      rw [evalInt_agree E1 E2 a ha (fun j mem => hagree j (List.mem_append_left _ mem)),
        evalInt_agree E1 E2 b hb (fun j mem => hagree j (List.mem_append_right _ mem))]
  | ltF a b =>
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, fVForm] at hagree ⊢
      rw [evalInt_agree E1 E2 a ha (fun j mem => hagree j (List.mem_append_left _ mem)),
        evalInt_agree E1 E2 b hb (fun j mem => hagree j (List.mem_append_right _ mem))]
  | memF _ _ => exact hok.elim
  | forallIntF _ _ _ _ => exact hok.elim
  | forallIndexF _ _ _ => exact hok.elim
  | forallSetF _ _ _ => exact hok.elim

/-- Reading past a dropped prefix recovers the shifted slot. -/
theorem getAt_drop : ∀ (m : Nat) (l : List α) (j : Nat),
    getAt j (List.drop m l) = getAt (j + m) l := by
  intro m l
  induction m generalizing l with
  | zero =>
      intro j
      simp only [List.drop_zero, Nat.add_zero]
  | succ m ih =>
      intro j
      cases l with
      | nil => cases j <;> rfl
      | cons _ xs =>
          simp only [Nat.succ_eq_add_one, List.drop_succ_cons, ← Nat.add_assoc, getAt, ih] <;> rfl

/-- Reading the left part of an appended list. -/
theorem getAt_append_left : ∀ (l₁ : List α) (l₂ : List α) (j : Nat),
    j < l₁.length → getAt j (l₁ ++ l₂) = getAt j l₁ := by
  intro l₁ l₂ j
  induction l₁ generalizing j with
  | nil =>
      intro h
      exact (Nat.not_lt_zero _ h).elim
  | cons x xs ih =>
      intro h
      cases j with
      | zero => exact rfl
      | succ j =>
          simp only [List.cons_append, getAt] at h ⊢
          exact ih j (by simp only [List.length_cons] at h; omega)

/-- Replacing a slot within bounds preserves the length. -/
theorem length_setAt_ge (i : Nat) (l : List Val) (v : Val) :
    l.length ≤ (setAt i v l).length := by
  induction i generalizing l with
  | zero =>
      cases l with
      | nil => simp only [setAt, List.length_cons, List.length_nil, Nat.zero_le]
      | cons _ _ => simp only [setAt, List.length_cons, Nat.le_refl]
  | succ i ih =>
      cases l with
      | nil => simp only [setAt, List.length_nil, Nat.le_refl]
      | cons _ xs =>
          simp only [setAt, List.length_cons]
          exact Nat.succ_le_succ (ih xs)

/-- Integer-precision survives shifting. -/
theorem intTermOk_verschiebe (k : Nat) : ∀ (u : Term), intTermOk u → intTermOk (verschiebeTerm k u) := by
  intro u
  induction u with
  | intLit _ => intro; exact trivial
  | intVar _ => intro; exact trivial
  | oldIntVar _ => intro hok; exact hok.elim
  | intAdd a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨iha ha, ihb hb⟩
  | intNeg a ih => intro hok; exact ih hok
  | intMulConst _ a ih => intro hok; exact ih hok
  | boolLit _ => intro; exact trivial
  | boolVar _ => intro hok; exact hok.elim
  | bitLit _ _ => intro; exact trivial
  | bitVar _ => intro hok; exact hok.elim
  | bitAdd _ _ => intro hok; exact hok.elim
  | bitNot _ => intro hok; exact hok.elim
  | arrVar _ => intro hok; exact hok.elim
  | arrSelect _ _ _ => intro hok; exact hok.elim
  | arrStore _ _ _ _ => intro hok; exact hok.elim
  | ufApp _ _ _ => intro hok; exact hok.elim
  | setVar _ => intro hok; exact hok.elim
  | setEmpty => intro; exact trivial
  | setInsert _ _ => intro hok; exact hok.elim
  | setCard _ => intro hok; exact hok.elim
  | intMul a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨iha ha, ihb hb⟩

/-- Integer-precision survives shifting of formulas. -/
theorem intFormOk_verschiebe (k : Nat) : ∀ (f : Form), intFormOk f → intFormOk (verschiebeForm k f) := by
  intro f
  induction f with
  | truth => intro; exact trivial
  | falsity => intro; exact trivial
  | notF f ih => intro hok; exact ih hok
  | andF a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨iha ha, ihb hb⟩
  | orF a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨iha ha, ihb hb⟩
  | impF a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨iha ha, ihb hb⟩
  | eqF a b =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨intTermOk_verschiebe k a ha, intTermOk_verschiebe k b hb⟩
  | leF a b =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨intTermOk_verschiebe k a ha, intTermOk_verschiebe k b hb⟩
  | ltF a b =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨intTermOk_verschiebe k a ha, intTermOk_verschiebe k b hb⟩
  | memF _ _ => intro hok; exact hok.elim
  | forallIntF _ _ _ _ => intro hok; exact hok.elim
  | forallIndexF _ _ _ => intro hok; exact hok.elim
  | forallSetF _ _ _ => intro hok; exact hok.elim

/-- Evaluation commutes with shifting under slot agreement. -/
theorem evalTerm_verschiebe (E' E : Env) (k : Nat)
    (hagree : ∀ j, getAt (j + k) E'.now = getAt j E.now) :
    ∀ (u : Term), intTermOk u → evalTerm E' (verschiebeTerm k u) = evalTerm E u := by
  intro u
  induction u with
  | intLit _ => intro; exact rfl
  | intVar j =>
      intro
      simp only [evalTerm, verschiebeTerm]
      rw [hagree j]
  | oldIntVar _ => intro hok; exact hok.elim
  | intAdd a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [evalTerm, verschiebeTerm]
      rw [iha ha, ihb hb]
  | intNeg a ih =>
      intro hok
      simp only [evalTerm, verschiebeTerm]
      rw [ih hok]
  | intMulConst c a ih =>
      intro hok
      simp only [evalTerm, verschiebeTerm]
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
      simp only [evalTerm, verschiebeTerm]
      rw [iha ha, ihb hb]

/-- Integer projection commutes with shifting under slot agreement. -/
theorem evalInt_verschiebe (E' E : Env) (k : Nat)
    (hagree : ∀ j, getAt (j + k) E'.now = getAt j E.now) :
    ∀ (u : Term), intTermOk u → evalInt E' (verschiebeTerm k u) = evalInt E u := by
  intro u hok
  have h := evalTerm_verschiebe E' E k hagree u hok
  simp only [evalInt, h]

/-- Satisfaction commutes with shifting under slot agreement. -/
theorem holdsBool_verschiebe (E' E : Env) (k : Nat)
    (hagree : ∀ j, getAt (j + k) E'.now = getAt j E.now) :
    ∀ (f : Form), intFormOk f → holdsBool E' (verschiebeForm k f) = holdsBool E f := by
  intro f
  induction f with
  | truth => intro; exact rfl
  | falsity => intro; exact rfl
  | notF f ih =>
      intro hok
      simp only [holdsBool, verschiebeForm]
      rw [ih hok]
  | andF a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, verschiebeForm]
      rw [iha ha, ihb hb]
  | orF a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, verschiebeForm]
      rw [iha ha, ihb hb]
  | impF a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, verschiebeForm]
      rw [iha ha, ihb hb]
  | eqF a b =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, verschiebeForm]
      rw [evalTerm_verschiebe E' E k hagree a ha, evalTerm_verschiebe E' E k hagree b hb]
  | leF a b =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, verschiebeForm]
      rw [evalInt_verschiebe E' E k hagree a ha, evalInt_verschiebe E' E k hagree b hb]
  | ltF a b =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [holdsBool, verschiebeForm]
      rw [evalInt_verschiebe E' E k hagree a ha, evalInt_verschiebe E' E k hagree b hb]
  | memF _ _ => intro hok; exact hok.elim
  | forallIntF _ _ _ _ => intro hok; exact hok.elim
  | forallIndexF _ _ _ => intro hok; exact hok.elim
  | forallSetF _ _ _ => intro hok; exact hok.elim

end Gabbro.Core.Annahme.Klausel.Vertrag
