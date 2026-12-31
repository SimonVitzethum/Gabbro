import Runs
import LowerLines
/-! # An expression and its Lean text have the same value -/
open Spec Prog Source Means Runs

namespace Same

section
variable {K V : Type} [DecidableEq K] (I : Sem K V) (key : Int → K) (here : (K × K) ⊕ K → List V → V × List V) (D : desk.Desk) (M : Lower.Me)

/-- The names of the program stand for the same values. -/
def Agree (ρ : Means.Store (Key K) V) (σ : Means.Store K V) : Prop := ∀ k, ρ (.named k) = σ k

/-- How the function `M` writes a call of `f`: one of its own group by its name there. -/
def called (key : Int → K) (D : desk.Desk) (M : Lower.Me) (f : Int) : (K × K) ⊕ K :=
  if Lower.isMember D M f then .inr (key D.t.item[f]!) else .inl (full key D f)

/-- A part of an expression as a piece of text. -/
def IsPart (m : Mean K V) (p : V ⊕ Fin 18) : Prop := m.part I = p ∧ (∀ q, m ≠ .path q) ∧ ∀ g, m ≠ .own g

variable {I key here D M}

theorem IsPart.val {m : Mean K V} {v : V} (h : IsPart I m (.inl v)) : m.v I = v := by
  obtain ⟨h, -⟩ := h
  cases m <;> first | exact Sum.inl.inj h | exact nomatch h
theorem isPart_val (v : V) : IsPart I (.val v : Mean K V) (.inl v) := ⟨rfl, (fun _ h => nomatch h), fun _ h => nomatch h⟩

theorem mean_node (ρ : Means.Store (Key K) V) {r : Int} (v : Int) (ks : List Tree) (h : r ≠ pattern.GLOBAL) :
    mean I key here ρ (.node r v ks) = rowMean I key here ρ r v (means I key here ρ ks) := by
  unfold mean; rw [ite_eq_right h]

theorem means_map (ρ : Means.Store (Key K) V) : ∀ ts : List Tree, means I key here ρ ts = ts.map (mean I key here ρ)
  | [] => by unfold means; rfl
  | t :: ts => by unfold means; rw [means_map ρ ts]; rfl

theorem global_path (ρ : Means.Store (Key K) V) (f : Int) : mean I key here ρ (Lower.global D f pattern.GLOBAL) = .path (full key D f) := by
  unfold Lower.global mean; rw [ite_eq_left rfl]; rfl

theorem callee_calls (ρ : Means.Store (Key K) V) (hm : ∀ f, here (called key D M f) = I.call (full key D f))
    (f : Int) (ms : List (Mean K V)) : applied I here (mean I key here ρ (Lower.callee D M f) :: ms) = I.call (full key D f) (ms.map (Mean.v I)) := by
  rw [← hm f]
  unfold Lower.callee called
  split
  case isFalse => rw [global_path ρ f]; rfl
  case isTrue h => unfold leaf; rw [mean_node ρ _ _ (by decide)]; rfl

/-- A claim and a value are read the same. -/
theorem group_val (ρ : Means.Store (Key K) V) (c : Bool) (v : Int) (ks : List Tree) :
    mean I key here ρ (.node (if c then pattern.DECIDED else pattern.GROUP) v ks) = .val (applied I here (means I key here ρ ks)).1 := by
  cases c <;> exact mean_node ρ _ _ (by decide)

/-- The same for several in turn. -/
def AreParts (ms : List (Mean K V)) (ps : List (V ⊕ Fin 18)) : Prop := ms.map (Mean.part I) = ps ∧ ∀ m ∈ ms, (∀ q, m ≠ .path q) ∧ ∀ g, m ≠ .own g

theorem AreParts.cons {m : Mean K V} {p : V ⊕ Fin 18} {ms : List (Mean K V)} {ps : List (V ⊕ Fin 18)} (h : IsPart I m p)
    (g : AreParts (I := I) ms ps) : AreParts (I := I) (m :: ms) (p :: ps) :=
  ⟨by rw [List.map_cons, h.1, g.1], fun _ hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h.2) (g.2 _)⟩
theorem AreParts.nil : AreParts (I := I) ([] : List (Mean K V)) [] := ⟨rfl, fun _ h => nomatch h⟩

theorem applied_parts {ms : List (Mean K V)} {ps : List (V ⊕ Fin 18)} (h : AreParts (I := I) ms ps) : (applied I here ms).1 = I.row ps := by
  unfold applied
  split
  · exact absurd rfl ((h.2 _ List.mem_cons_self).1 _)
  · exact absurd rfl ((h.2 _ List.mem_cons_self).2 _)
  · exact congrArg I.row h.1

section
variable {ρ : Means.Store (Key K) V} {σ : Means.Store K V} (ha : Agree ρ σ) (hm : ∀ f, here (called key D M f) = I.call (full key D f))
include ha hm

mutual
theorem plain_same : ∀ e : Expr, IsPart I (mean I key here ρ (Lower.plain D M e)) (.inl (expr I key D σ e))
  | .of ps => by
    unfold Lower.plain expr; rw [mean_node ρ _ _ (by decide)]
    show IsPart I (.val (I.row _)) _
    rw [(parts_same ps).1]; exact isPart_val _
theorem value_same : ∀ e : Expr, IsPart I (mean I key here ρ (Lower.value D M e)) (.inl (expr I key D σ e))
  | .of ps => by
    unfold Lower.value expr; rw [group_val, applied_parts (parts_same ps)]
    exact isPart_val _
theorem parts_same : ∀ ps : List Part, AreParts (I := I) (means I key here ρ (Lower.parts D M ps)) (parts I key D σ ps)
  | [] => by unfold Lower.parts means parts; exact .nil
  | p :: ps => by unfold Lower.parts means parts; exact .cons (part_same p) (parts_same ps)
theorem values_same : ∀ es : List Expr, (means I key here ρ (Lower.values D M es)).map (Mean.v I) = exprs I key D σ es
  | [] => by unfold Lower.values means exprs; rfl
  | e :: es => by unfold Lower.values means exprs; rw [List.map_cons, (value_same e).val, values_same es]
theorem part_same : ∀ p : Part, IsPart I (mean I key here ρ (Lower.part D M p)) (part I key D σ p)
  | .sign s => by
    unfold Lower.part part leaf
    obtain ⟨n, hn⟩ := s
    have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨
      n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [mean_node ρ _ _ (by decide +revert)]; exact ⟨rfl, (fun _ h => nomatch h), fun _ h => nomatch h⟩)
  | .number t => by unfold Lower.part part leaf; rw [mean_node ρ _ _ (by decide)]; exact isPart_val _
  | .code c => by unfold Lower.part part leaf; rw [mean_node ρ _ _ (by decide)]; exact isPart_val _
  | .yes => by unfold Lower.part part leaf; rw [mean_node ρ _ _ (by decide)]; exact isPart_val _
  | .no => by unfold Lower.part part leaf; rw [mean_node ρ _ _ (by decide)]; exact isPart_val _
  | .not p => by
    unfold Lower.part part; rw [mean_node ρ _ _ (by decide)]
    have h := part_same p
    unfold means means
    show IsPart I (.val (I.not ((mean I key here ρ (Lower.part D M p)).v I))) _
    have h1 : (mean I key here ρ (Lower.part D M p)).v I = (part I key D σ p).elim id fun _ => I.unit := by
      generalize mean I key here ρ (Lower.part D M p) = m at h
      generalize part I key D σ p = q at h
      cases q with
      | inl v => exact h.val
      | inr s => obtain ⟨h, -⟩ := h; cases m <;> first | rfl | exact nomatch h
    rw [h1]; exact isPart_val _
  | .group e => by
    unfold Lower.part part; rw [mean_node ρ _ _ (by decide)]
    unfold means means
    show IsPart I (.val (applied I here [mean I key here ρ (Lower.plain D M e)]).1) _
    have h := plain_same e
    have : (applied I here [mean I key here ρ (Lower.plain D M e)]).1 = I.row [.inl (expr I key D σ e)] := applied_parts (.cons h .nil)
    rw [this, I.row_one]; exact isPart_val _
  | .array xs => by
    unfold Lower.part part; rw [mean_node ρ _ _ (by decide)]
    show IsPart I (.val (I.list _)) _
    rw [values_same xs]; exact isPart_val _
  | .repeated x n => by
    unfold Lower.part part; rw [mean_node ρ _ _ (by decide)]
    unfold means means means
    show IsPart I (.val (I.repeated _ _)) _
    rw [(value_same x).val, (value_same n).val]; exact isPart_val _
  | .bytes cs => by
    unfold Lower.part part; rw [mean_node ρ _ _ (by decide)]
    show IsPart I (.val (I.list ((means I key here ρ (cs.map (leaf pattern.DECIMAL))).map _))) _
    have : (means I key here ρ (cs.map (leaf pattern.DECIMAL))).map (Mean.v I) = cs.map I.int := by
      rw [means_map, List.map_map, List.map_map]
      exact List.map_congr_left fun c _ => by
        show Mean.v I (mean I key here ρ (.node pattern.DECIMAL c [])) = _
        rw [mean_node ρ _ _ (by decide)]; rfl
    rw [this]; exact isPart_val _
  | .case c xs => by
    unfold Lower.part part; rw [mean_node ρ _ _ (by decide)]
    show IsPart I (.val (I.case _ _)) _
    rw [values_same xs]; exact isPart_val _
  | .place p => by unfold Lower.part part; exact place_same p
  | .call f args => by
    unfold Lower.part part; rw [mean_node ρ _ _ (by decide)]
    unfold means
    show IsPart I (.val (applied I here (mean I key here ρ (Lower.callee D M f) :: _)).1) _
    rw [callee_calls ρ hm]
    rw [values_same args]; exact isPart_val _
  | .made r fs => by
    unfold Lower.part part; rw [mean_node ρ _ _ (by decide)]
    unfold means means means; rw [global_path, mean_node ρ _ _ (by decide)]
    show IsPart I (.val (I.made _ _)) _
    rw [fields_same fs]; exact isPart_val _
theorem place_same : ∀ p : Place, IsPart I (mean I key here ρ (Lower.place D M p)) (.inl (place I key D σ p))
  | .of g x ss => by
    unfold Lower.place Lower.root; rw [mean_node ρ _ _ (by decide)]
    unfold means
    cases g with
    | true =>
      rw [ite_eq_left rfl, global_path]
      show IsPart I (.val _) _
      unfold place; rw [steps_same ss]; exact isPart_val _
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      unfold leaf; rw [mean_node ρ _ _ (by decide)]
      show IsPart I (.val _) _
      unfold place; rw [steps_same ss, ← ha (key x)]; exact isPart_val _
theorem steps_same : ∀ (ss : List Step) (v : V),
    (means I key here ρ (Lower.steps D M ss)).foldl (fun x s => s.apply x) v = steps I key D σ ss v
  | [], v => by unfold Lower.steps means steps; rfl
  | s :: ss, v => by
    unfold Lower.steps means steps
    rw [List.foldl_cons, step_same s v]; exact steps_same ss _
theorem step_same : ∀ (s : Step) (v : V), (mean I key here ρ (Lower.step D M s)).apply v = step I key D σ s v
  | .field f, v => by unfold Lower.step step leaf; rw [mean_node ρ _ _ (by decide)]; rfl
  | .index e, v => by
    unfold Lower.step step; rw [mean_node ρ _ _ (by decide)]
    unfold means means
    show I.index v ((mean I key here ρ (Lower.plain D M e)).v I) = _
    rw [(plain_same e).val]
  | .range a b, v => by
    unfold Lower.step step; rw [mean_node ρ _ _ (by decide)]
    unfold means means means
    show I.range v ((mean I key here ρ (Lower.plain D M a)).v I) ((mean I key here ρ (Lower.plain D M b)).v I) = _
    rw [(plain_same a).val, (plain_same b).val]
theorem fields_same : ∀ fs : List Field, (means I key here ρ (Lower.fields D M fs)).flatMap Mean.member? = fields I key D σ fs
  | [] => by unfold Lower.fields means fields; rfl
  | .of f e :: fs => by
    unfold Lower.fields means fields
    rw [List.flatMap_cons, fields_same fs, mean_node ρ _ _ (by decide)]
    unfold means means
    show [(key f, (mean I key here ρ (Lower.value D M e)).v I)] ++ _ = _
    rw [(value_same e).val]; rfl
end
end
end
end Same
