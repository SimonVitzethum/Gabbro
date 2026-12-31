import Same
/-!
# A function and its Lean definition compute the same

`function_same` is about one function whose calls are read in any way. `defined_same` is about definitions: a reading of
all calls that fits the Lean definitions gives for each function what the Gabbro text gives.
-/
open Spec Prog Source Means Runs

namespace Same
section
variable {K V : Type} [DecidableEq K] {I : Sem K V} {key : Int → K} {here : (K × K) ⊕ K → List V → V × List V} {D : desk.Desk}

theorem sets_named (d : V) : ∀ (xs : List K) (vs : List V) {ρ : Means.Store (Key K) V} {σ : Means.Store K V}, Agree ρ σ →
    Agree (ρ.sets d (xs.map .named) vs) (σ.sets d xs vs)
  | [], _, _, _, h => h
  | x :: xs, vs, ρ, σ, h => by
    rw [List.map_cons]; unfold Means.Store.sets; exact sets_named d xs vs.tail (set_agree h x _)

/-- What the grammar says of a function that was read. -/
def FitsF (key : Int → K) (f : Function) : Prop := FitsB key (f.params.map fun p => key p.name) f.body

theorem function_same (hk : Texts D key) (f : Function) (circle : Bool)
    (hm : ∀ g, here (called key D (Lower.self f circle) g) = I.call (full key D g))
    (hf : FitsF key f) (hc : CheckedB key f.body) (vs : List V) {r : V × List V} (h : Runs.function I key D f vs = some r) :
    bodyOf I key here (f.params.map fun p => key p.name) (Lower.body D f circle) vs = r := by
  unfold Runs.function at h; dsimp only at h
  unfold bodyOf Lower.body; dsimp only
  have ha : Agree (Means.Store.sets I.unit (fun _ => I.unit) ((f.params.map fun p => key p.name).map .named) vs)
      (Means.Store.sets I.unit (fun _ => I.unit) (f.params.map fun p => key p.name) vs) := sets_named I.unit _ vs fun _ => rfl
  have hL : ∀ p ∈ f.params.filter Param.lent, key p.name ∈ f.params.map fun p => key p.name :=
    fun p hp => List.mem_map_of_mem (f := fun p : Param => key p.name) (List.mem_filter.mp hp).1
  have hA : ∀ t, Stands key ⟨t, Lower.state D [] [], Lower.lentTo f.params⟩ (f.params.map fun p => key p.name) []
      ((f.params.filter Param.lent).map Param.name) := fun t =>
    ⟨rfl, by unfold Lower.lentTo; rw [List.map_map]; rfl, fun _ h => (nomatch h), fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hL p hp⟩
  have hb : ∀ σ : Means.Store K V, valuesOf key ((f.params.filter Param.lent).map Param.name) σ = (f.params.filter Param.lent).map fun p => σ (key p.name) :=
    fun σ => by unfold valuesOf; rw [List.map_map]; rfl
  have h1 := block_same (I := I) (here := here) (M := Lower.self f circle) hk hm f.body hf hc
    (hA (Lower.give (Lower.self f circle) (Lower.lentTo f.params) source.RETURN (leaf pattern.UNIT_VALUE 0))) ha
    (fun σ => close key (fun _ => .wrong) [] ((f.params.filter Param.lent).map Param.name) (.ret (given I f.fails.isSome I.unit) σ))
    (fun σ τ g => congrArg (fun v => Out.flow (.ret (_ :: v))) (values_eq fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact g _ (hL p hp)))
    (fun _ ρ' σ' g => by
      rw [run_cons, return_same (hA (leaf 0 0)) g fun _ => .wrong]
      have : val I key here ρ' (leaf pattern.UNIT_VALUE 0) = I.unit := by unfold leaf val; rw [mean_node ρ' _ _ (by decide)]; rfl
      rw [this]; rfl)
    (by
      intro e
      rw [show (Lower.self f circle).fails = f.fails.isSome from rfl] at e
      rw [e] at h; exact nomatch h) fun _ => .wrong
  rw [h1]
  rw [show (Lower.self f circle).fails = f.fails.isSome from rfl]
  generalize block I key D f.fails.isSome f.body _ = y at h ⊢
  cases y with
  | go σ =>
    obtain rfl := Option.some.inj h
    show (_, valuesOf key _ σ) = _; rw [hb]
  | ret v σ =>
    obtain rfl := Option.some.inj h
    show (_, valuesOf key _ σ) = _; rw [hb]
  | _ => exact nomatch h

end
end Same
