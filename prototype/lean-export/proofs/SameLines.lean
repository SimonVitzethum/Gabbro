import SameCall
import SameLoop
/-! # A statement and its Lean lines do the same -/
open Spec Prog Source Means Runs

namespace Same
section
variable {K V : Type} [DecidableEq K] (I : Sem K V) (key : Int → K) (here : (K × K) ⊕ K → List V → V × List V) (D : desk.Desk) (M : Lower.Me)

/-- The values of the variables `xs`. -/
def valuesOf (xs : List Name) (σ : Means.Store K V) : List V := xs.map fun x => σ (key x)

/-- What the lines give where the run ends so: `G` is what follows, `ls` go to the loop around, `bs` to the caller. -/
def close (G : Means.Store K V → Out V) (ls bs : List Name) : Done K V → Out V
  | .go σ => G σ
  | .stop σ => .flow (.stop (valuesOf key ls σ))
  | .again σ => .flow (.again (valuesOf key ls σ))
  | .ret v σ => .flow (.ret (v :: valuesOf key bs σ))
  | .lost => .wrong

/-- What stands around a statement is about variables in scope. -/
structure Stands (A : Lower.Around) (L : List K) (ls bs : List Name) : Prop where
  loop : A.loop = .node pattern.TUPLE 0 (ls.map Lower.name)
  backs : A.backs = bs.map Lower.name
  loop_in : ∀ x ∈ ls, key x ∈ L
  backs_in : ∀ x ∈ bs, key x ∈ L

/-- `G` asks only for the variables in `L`. -/
def Asks (L : List K) (G : Means.Store K V → Out V) : Prop := ∀ σ τ : Means.Store K V, (∀ k ∈ L, σ k = τ k) → G σ = G τ

variable {I key here D M}

theorem Stands.more {A : Lower.Around} {L L' : List K} {ls bs : List Name} (h : Stands key A L ls bs) (g : L ⊆ L') : Stands key A L' ls bs :=
  ⟨h.loop, h.backs, fun x hx => g (h.loop_in x hx), fun x hx => g (h.backs_in x hx)⟩

omit [DecidableEq K] in
theorem values_eq {xs : List Name} {σ τ : Means.Store K V} (h : ∀ x ∈ xs, σ (key x) = τ (key x)) : valuesOf key xs σ = valuesOf key xs τ :=
  List.map_congr_left h

theorem close_end {A : Lower.Around} {L : List K} {G : Means.Store K V → Out V} {ls bs : List Name} (hA : Stands key A L ls bs) (hG : Asks L G)
    {x : Option Name} (hx : New key L x) (y : Done K V) (ρ : Means.Store K V) :
    close key G ls bs (Done.end key y x ρ) = close key G ls bs y := by
  cases x with
  | none => rfl
  | some x =>
    have h1 : ∀ (σ : Means.Store K V), ∀ k ∈ L, (σ.set (key x) (ρ (key x))) k = σ k := by
      intro σ k hk; unfold Means.Store.set
      rw [ite_eq_right fun e : k = key x => (hx x rfl).2 (e ▸ hk)]
    cases y with
    | go σ => exact hG _ _ (h1 σ)
    | stop σ => exact congrArg (fun v => Out.flow (.stop v)) (values_eq fun x hx => h1 σ _ (hA.loop_in x hx))
    | again σ => exact congrArg (fun v => Out.flow (.again v)) (values_eq fun x hx => h1 σ _ (hA.loop_in x hx))
    | ret v σ => exact congrArg (fun w => Out.flow (.ret (v :: w))) (values_eq fun x hx => h1 σ _ (hA.backs_in x hx))
    | lost => rfl

theorem names_vals {ρ : Means.Store (Key K) V} {σ : Means.Store K V} (h : Agree ρ σ) (xs : List Name) :
    (xs.map Lower.name).map (val I key here ρ) = valuesOf key xs σ := by
  rw [List.map_map]; exact List.map_congr_left fun x _ => name_val I here h x

/-! ## Lines -/

theorem act_lines (v : Int) (ts : List Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.LINES v ts) ρ k = run (acts I key here ts) ρ := by unfold act; rfl
theorem act_go (t : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.GO 0 [t]) ρ k = .flow (.go ((kids t).map (val I key here ρ))) := by
  unfold act; show Out.flow (.go (([t].flatMap kids).map _)) = _
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
theorem act_stop (t : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.STOP 0 [t]) ρ k = .flow (.stop ((kids t).map (val I key here ρ))) := by
  unfold act; show Out.flow (.stop (([t].flatMap kids).map _)) = _
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
theorem act_again (t : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.AGAIN 0 [t]) ρ k = .flow (.again ((kids t).map (val I key here ρ))) := by
  unfold act; show Out.flow (.again (([t].flatMap kids).map _)) = _
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
theorem act_return (ts : List Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.RETURN 0 ts) ρ k = .flow (.ret (ts.map (val I key here ρ))) := by unfold act; rfl
theorem act_tuple (ts : List Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.TUPLE 0 ts) ρ k = .value (ts.map (val I key here ρ)) := by unfold act; rfl

/-- The end of a block: the variables that go on. -/
def onwardOf (leaves : Bool) (xs : List Name) (σ : Means.Store K V) : Out V :=
  if leaves then .flow (.go (valuesOf key xs σ)) else .value (valuesOf key xs σ)

theorem onward_same (leaves : Bool) (w m : List Name) {ρ : Means.Store (Key K) V} {σ : Means.Store K V} (h : Agree ρ σ) :
    run (acts I key here [Lower.onward leaves (Lower.state D w m)]) ρ = onwardOf (key := key) leaves (through_ D w m) σ := by
  rw [run_cons]
  cases leaves with
  | true =>
    show act I key here (.node pattern.GO 0 [_]) ρ _ = _
    rw [act_go, state_vals I here h]; rfl
  | false =>
    show act I key here (.node pattern.TUPLE 0 _) ρ _ = _
    rw [act_tuple]; exact congrArg Out.value (state_vals I here h w m)

theorem give_same {A : Lower.Around} {L : List K} {ls bs : List Name} (hA : Stands key A L ls bs) {ρ : Means.Store (Key K) V}
    {σ : Means.Store K V} (h : Agree ρ σ) (G : Means.Store K V → Out V) (row : Int) (new : Tree) (k : Means.Store (Key K) V → Out V) :
    act I key here (Lower.give M A.backs row new) ρ k =
      close key G ls bs (.ret (if M.fails then (if row = source.FAIL then I.error (val I key here ρ new) else I.ok (val I key here ρ new))
        else val I key here ρ new) σ) := by
  unfold Lower.give
  rw [act_return, List.map_cons, hA.backs, names_vals h]
  unfold close
  congr 3
  cases M.fails with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl]
    split
    · unfold val; rw [mean_node ρ _ _ (by decide)]; unfold means means; rfl
    · unfold val; rw [mean_node ρ _ _ (by decide)]; unfold means means; rfl

theorem return_same {A : Lower.Around} {L : List K} {ls bs : List Name} (hA : Stands key A L ls bs) {ρ : Means.Store (Key K) V}
    {σ : Means.Store K V} (h : Agree ρ σ) (G : Means.Store K V → Out V) (new : Tree) (k : Means.Store (Key K) V → Out V) :
    act I key here (Lower.give M A.backs source.RETURN new) ρ k = close key G ls bs (.ret (given I M.fails (val I key here ρ new)) σ) := by
  rw [give_same hA h G, ite_eq_right (by decide : (source.RETURN : Int) ≠ source.FAIL)]; rfl
theorem fail_same {A : Lower.Around} {L : List K} {ls bs : List Name} (hA : Stands key A L ls bs) {ρ : Means.Store (Key K) V}
    {σ : Means.Store K V} (h : Agree ρ σ) (G : Means.Store K V → Out V) (new : Tree) (k : Means.Store (Key K) V → Out V) :
    act I key here (Lower.give M A.backs source.FAIL new) ρ k = close key G ls bs (.ret (raised I M.fails (val I key here ρ new)) σ) := by
  rw [give_same hA h G, ite_eq_left (rfl : (source.FAIL : Int) = source.FAIL)]; rfl

/-! ## Calls -/

theorem not_lent : ∀ {as : List Arg}, as.any Arg.isLent = false → lentOf as = []
  | [], _ => rfl
  | .value _ :: as, h => not_lent (as := as) h
  | .lent _ :: as, h => nomatch h

section
variable (hm : ∀ f, here (called key D M f) = I.call (full key D f))
include hm

theorem lend_same {t : Target} {f : Item} {as : List Arg} (hl : Loose key t as) (rest : List Tree) {ρ : Means.Store (Key K) V}
    {σ : Means.Store K V} (h : Agree ρ σ) :
    ∃ ρ', run (acts I key here (.node pattern.LET 0 [.node pattern.TUPLE 0 (Lower.result :: Lower.givenBack 0 as), Lower.called D M f as] ::
          Lower.putBack D M 0 as ++ rest)) ρ = run (acts I key here rest) ρ' ∧
      Agree ρ' (writeAll I ((lentOf as).map (spot I key D σ)) (I.call (full key D f) (as.map (arg I key D σ))).2 σ) ∧
      ρ' .result = (I.call (full key D f) (as.map (arg I key D σ))).1 := by
  rw [List.cons_append, run_cons, act_let_tuple, called_same h hm]
  generalize I.call (full key D f) (as.map (arg I key D σ)) = got
  rw [List.map_cons]
  show ∃ ρ', run _ (Means.Store.sets I.unit (ρ.set .result got.1) ((Lower.givenBack 0 as).map (binds key)) got.2) = _ ∧ _
  obtain ⟨h1, h2⟩ := due_sets as 0 got.2 (ρ.set .result got.1) hl.once
  generalize Means.Store.sets I.unit (ρ.set .result got.1) ((Lower.givenBack 0 as).map (binds key)) got.2 = ρ1 at h1 h2 ⊢
  have h0 : ∀ k, ρ.set .result got.1 (.named k) = σ k := set_other (x := .result) h (fun _ h => nomatch h) _
  have hn : ∀ k, k ∉ (wholes as).map key → ρ1 (.named k) = σ k := fun k hk =>
    (h2 _ (fun x hx (e : Key.named k = .named (key x)) => hk ((Key.named.inj e).symm ▸ List.mem_map_of_mem hx)) fun _ _ e => nomatch e).trans (h0 k)
  obtain ⟨ρ', a, b, c⟩ := putBack_same (C := fun k => ∃ p ∈ lentOf as, key p.name = k) hm rest as 0 got.2 ρ1 σ hl.once
    (fun p hp => ⟨⟨p, hp, rfl⟩, fun x hx ⟨q, hq, e⟩ => hl.ways p (List.mem_append_right _ hp) x hx q (List.mem_append_right _ hq) e⟩) h1 hn
    (Keeps.refl _ σ) (fun k hk => hn k fun h => hk (by
      obtain ⟨x, hx, e⟩ := List.mem_map.mp h
      obtain ⟨A, B, p, rfl, -, rfl⟩ := wholes_mem hx
      exact ⟨p, List.mem_filterMap.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩, e⟩))
  refine ⟨ρ', a, b, c.trans ((h2 .result (fun _ _ e => nomatch e) fun _ _ e => nomatch e).trans ?_)⟩
  unfold Means.Store.set; rw [ite_eq_left rfl]

/-- What is done with the value of a call. -/
theorem finish_same {A : Lower.Around} {L : List K} {ls bs : List Name} (hA : Stands key A L ls bs) {p : Spot} {as : List Arg}
    (hl : Loose key (.to p) as) {ρ : Means.Store (Key K) V} {σ0 σ : Means.Store K V} (h : Agree ρ σ)
    (hk : Keeps (fun k => ∃ p ∈ lentOf as, key p.name = k) σ0 σ) (got : Tree) (k : Means.Store (Key K) V → Out V) :
    ∃ ρ', act I key here (Lower.put D M p got) ρ k = k ρ' ∧ Agree ρ' ((spot I key D σ0 p).write I (val I key here ρ got) σ) := by
  rw [put_same h hm]
  refine ⟨_, rfl, ?_⟩
  have : p.ways.map (way I key D σ) = p.ways.map (way I key D σ0) := ways_on I D _ fun x hx => hk _ fun ⟨q, hq, e⟩ =>
    hl.ways p List.mem_cons_self x hx q (List.mem_append_right _ hq) e
  rw [this]; exact set_agree h _ _
end
end
end Same
