module

public import Core.Annahme.Klausel.Vc.Wp

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core.Ast
open Vc

/-- The clause sort of a program type, when the clause language carries it. -/
def sortOfTy : Ty .value → Option ClauseSort
  | .int lo hi => some (.int lo hi)
  | .bool => some .bool
  | .array element count =>
      match sortOfTy element with
      | some elem => some (.array 0 ((count : Int) - 1) elem)
      | none => none
  | _ => none

/-- The signature over a scope: one sort per binding, no uninterpreted functions. -/
def sigOfScope : (scope : Scope) → Option Signature
  | [] => some ⟨[], []⟩
  | binding :: rest =>
      match sortOfTy binding.type, sigOfScope rest with
      | some sort, some sig => some ⟨sort :: sig.vars, []⟩
      | _, _ => none

/-- Translate a contract condition over the parameter scope into a closed
    clause formula. Only the decidable fragment translates; anything outside
    is refused. -/
def bedingungFormel {scope : Scope} (parameters : List (Parameter scope))
    (e : Expr (functionScope scope parameters) .bool) : Option Formula :=
  match sigOfScope (functionScope scope parameters), formOfExprLayer false e with
  | some sig, some body => some ⟨sig, body⟩
  | _, _ => none

/-- Shift every variable index of a term by `k` (scope extension by consing). -/
def verschiebeTerm (k : Nat) : Term → Term
  | .intLit z => .intLit z
  | .intVar j => .intVar (j + k)
  | .oldIntVar j => .oldIntVar (j + k)
  | .intAdd a b => .intAdd (verschiebeTerm k a) (verschiebeTerm k b)
  | .intNeg a => .intNeg (verschiebeTerm k a)
  | .intMulConst c a => .intMulConst c (verschiebeTerm k a)
  | .boolLit b => .boolLit b
  | .boolVar j => .boolVar (j + k)
  | .bitLit w v => .bitLit w v
  | .bitVar j => .bitVar (j + k)
  | .bitAdd a b => .bitAdd (verschiebeTerm k a) (verschiebeTerm k b)
  | .bitNot a => .bitNot (verschiebeTerm k a)
  | .arrVar j => .arrVar (j + k)
  | .arrSelect a b => .arrSelect (verschiebeTerm k a) (verschiebeTerm k b)
  | .arrStore a b c => .arrStore (verschiebeTerm k a) (verschiebeTerm k b) (verschiebeTerm k c)
  | .ufApp f n a => .ufApp f n (verschiebeTerm k a)
  | .setVar j => .setVar (j + k)
  | .setEmpty => .setEmpty
  | .setInsert a b => .setInsert (verschiebeTerm k a) (verschiebeTerm k b)
  | .setCard a => .setCard (verschiebeTerm k a)
  | .intMul a b => .intMul (verschiebeTerm k a) (verschiebeTerm k b)

/-- Shift every variable index of a formula body by `k`. -/
def verschiebeForm (k : Nat) : Form → Form
  | .truth => .truth
  | .falsity => .falsity
  | .notF f => .notF (verschiebeForm k f)
  | .andF a b => .andF (verschiebeForm k a) (verschiebeForm k b)
  | .orF a b => .orF (verschiebeForm k a) (verschiebeForm k b)
  | .impF a b => .impF (verschiebeForm k a) (verschiebeForm k b)
  | .eqF a b => .eqF (verschiebeTerm k a) (verschiebeTerm k b)
  | .leF a b => .leF (verschiebeTerm k a) (verschiebeTerm k b)
  | .ltF a b => .ltF (verschiebeTerm k a) (verschiebeTerm k b)
  | .memF a b => .memF (verschiebeTerm k a) (verschiebeTerm k b)
  | .forallIntF j lo hi f => .forallIntF (j + k) lo hi (verschiebeForm k f)
  | .forallIndexF j a f => .forallIndexF (j + k) (verschiebeTerm k a) (verschiebeForm k f)
  | .forallSetF j a f => .forallSetF (j + k) (verschiebeTerm k a) (verschiebeForm k f)

/-- Shift a closed formula to an extended scope. -/
def verschiebeFormula (k : Nat) (φ : Formula) : Formula :=
  ⟨φ.sig, verschiebeForm k φ.body⟩

/-- Substitution pairs in application order (outermost first): slot `m + k`
    takes the `(n - 1 - k)`-th argument, built by recursing over the reversed
    argument list. -/
def ersetzPaareAux (m : Nat) : List Term → List (Nat × Term)
  | [] => []
  | t :: ts => (m, t) :: ersetzPaareAux (m + 1) ts

def ersetzPaare (m n : Nat) (argTerms : List Term) (h : argTerms.length = n) :
    List (Nat × Term) :=
  ersetzPaareAux m argTerms.reverse

/-- The slot interval `[m, m + n)`, in increasing order. -/
def slotsAb (m : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => m :: slotsAb (m + 1) n

theorem slotsAb_length (m n : Nat) : (slotsAb m n).length = n := by
  induction n generalizing m with
  | zero => exact rfl
  | succ n ih => simp only [slotsAb, List.length_cons, ih, Nat.succ_eq_add_one]

theorem slotsAb_mem (m n k : Nat) : k ∈ slotsAb m n ↔ m ≤ k ∧ k < m + n := by
  induction n generalizing m k with
  | zero =>
      simp only [slotsAb, List.not_mem_nil, Nat.add_zero]
      exact iff_of_false (fun h => h) (by rintro ⟨hle, hlt⟩; omega)
  | succ n ih =>
      simp only [slotsAb, List.mem_cons]
      constructor
      · rintro (rfl | mem)
        · exact ⟨Nat.le_refl _, by omega⟩
        · obtain ⟨hle, hlt⟩ := (ih (m + 1) k).mp mem
          exact ⟨by omega, by omega⟩
      · intro h
        rcases Nat.eq_or_lt_of_le h.1 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ((ih (m + 1) k).mpr ⟨hlt, by omega⟩)

/-- The slots covered by the auxiliary builder. -/
theorem ersetzPaareAux_slots (m : Nat) (ts : List Term) :
    ((ersetzPaareAux m ts).map Prod.fst) = slotsAb m ts.length := by
  induction ts generalizing m with
  | nil => simp only [ersetzPaareAux, List.length_nil, slotsAb, List.map_nil]
  | cons t ts ih =>
      simp only [ersetzPaareAux, List.length_cons, List.map_cons, ih, slotsAb]

/-- The slots covered by the generated pairs. -/
theorem ersetzPaare_slots (m n : Nat) (argTerms : List Term) (h : argTerms.length = n) :
    (ersetzPaare m n argTerms h).map Prod.fst = slotsAb m n := by
  unfold ersetzPaare
  rw [ersetzPaareAux_slots, List.length_reverse, h]

/-- Every slot in range is covered. -/
theorem ersetzPaare_covers (m n : Nat) (argTerms : List Term)
    (h : argTerms.length = n) (k : Nat) (hk : k < n) :
    ∃ p ∈ ersetzPaare m n argTerms h, p.1 = m + k := by
  have hmem : m + k ∈ (ersetzPaare m n argTerms h).map Prod.fst := by
    rw [ersetzPaare_slots]
    exact (slotsAb_mem m n (m + k)).mpr ⟨Nat.le_add_right _ _, by omega⟩
  obtain ⟨p, hmem', heq⟩ := List.mem_map.mp hmem
  exact ⟨p, hmem', heq⟩

/-- Generated slots stay within bounds. -/
theorem ersetzPaare_bounded (m n : Nat) (argTerms : List Term)
    (h : argTerms.length = n) (p : Nat × Term) (hmem : p ∈ ersetzPaare m n argTerms h) :
    m ≤ p.1 ∧ p.1 < m + n := by
  have hmem' : p.1 ∈ (ersetzPaare m n argTerms h).map Prod.fst :=
    List.mem_map_of_mem hmem
  rw [ersetzPaare_slots] at hmem'
  exact (slotsAb_mem m n p.1).mp hmem'

/-- Apply substitution pairs head-first (outermost first). -/
def wendePaareAn (pairs : List (Nat × Term)) (φ : Formula) : Formula :=
  pairs.foldr (fun p acc => substFormula p.1 p.2 acc) φ

/-- Set premise slots to their evaluated values left to right. -/
def setzePaare (pairs : List (Nat × Term)) (env : Env) : Env :=
  pairs.foldl (fun acc p => setEnv acc p.1 (evalTerm acc p.2)) env

/-- Substitute the call arguments for the parameter slots of a requires formula,
    shifted by the caller length `m` so caller and callee slots never collide. -/
def ersetzeArgumente (m n : Nat) (argTerms : List Term) (φ : Formula) : Option Formula :=
  if h : argTerms.length = n then some (wendePaareAn (ersetzPaare m n argTerms h) (verschiebeFormula m φ))
  else none

/-- Integer-precise terms: no boolean, bit-vector, array or set variables and no
    uninterpreted functions. Only such terms flow through the substitution link. -/
def intTermOk : Term → Prop
  | .intLit _ => True
  | .intVar _ => True
  | .oldIntVar _ => False
  | .intAdd a b => intTermOk a ∧ intTermOk b
  | .intNeg a => intTermOk a
  | .intMulConst _ a => intTermOk a
  | .boolLit _ => True
  | .boolVar _ => False
  | .bitLit _ _ => True
  | .bitVar _ => False
  | .bitAdd _ _ => False
  | .bitNot _ => False
  | .arrVar _ => False
  | .arrSelect _ _ => False
  | .arrStore _ _ _ => False
  | .ufApp _ _ _ => False
  | .setVar _ => False
  | .setEmpty => True
  | .setInsert _ _ => False
  | .setCard _ => False
  | .intMul a b => intTermOk a ∧ intTermOk b

/-- Integer-precise formulas: comparisons and boolean connectives over
    integer-precise terms. Quantifiers and memory predicates are outside the
    substitution link; the generator never emits them. -/
def intFormOk : Form → Prop
  | .truth => True
  | .falsity => True
  | .notF f => intFormOk f
  | .andF a b => intFormOk a ∧ intFormOk b
  | .orF a b => intFormOk a ∧ intFormOk b
  | .impF a b => intFormOk a ∧ intFormOk b
  | .eqF a b => intTermOk a ∧ intTermOk b
  | .leF a b => intTermOk a ∧ intTermOk b
  | .ltF a b => intTermOk a ∧ intTermOk b
  | .memF _ _ => False
  | .forallIntF _ _ _ _ => False
  | .forallIndexF _ _ _ => False
  | .forallSetF _ _ _ => False

end Gabbro.Core.Annahme.Klausel.Vertrag
