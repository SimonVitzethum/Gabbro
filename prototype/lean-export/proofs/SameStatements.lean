import SameLines
/-! # Statements and blocks: the Lean lines do what the program does -/
open Spec Prog Source Means Runs

namespace Same
section
variable {K V : Type} [DecidableEq K] {I : Sem K V} {key : Int → K} {here : (K × K) ⊕ K → List V → V × List V} {D : desk.Desk} {M : Lower.Me}

theorem act_node (r v : Int) (ks : List Tree) : act I key here (.node r v ks) = rowAct I key here r ks (acts I key here ks) := by rw [act]
theorem acts_cons (t : Tree) (ts : List Tree) : acts I key here (t :: ts) = act I key here t :: acts I key here ts := by rw [acts]
theorem acts_nil : acts I key here [] = [] := by rw [acts]

theorem act_must (e x b y : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.MUST 0 [e, .node pattern.HANDLER 0 [x, b], y]) ρ k =
      Gab'.must (I.either (val I key here ρ e)) (fun e => act I key here b (ρ.set (binds key x) e) fun _ => .wrong)
        fun a => k (ρ.set (binds key y) a) := by
  simp only [act_node, acts_cons, acts_nil]; rfl

theorem act_if (c a b st : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.IF 0 [c, a, b, st]) ρ k = k (ρ.sets I.unit (tuple key st)
      (if I.isTrue (val I key here ρ c) then act I key here a ρ fun _ => .wrong else act I key here b ρ fun _ => .wrong).vals) := by
  simp only [act_node, acts_cons, acts_nil]; rfl
theorem act_if_next (c a b st : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.IF_NEXT 0 [c, a, b, st]) ρ k = after
      (if I.isTrue (val I key here ρ c) then act I key here a ρ fun _ => .wrong else act I key here b ρ fun _ => .wrong).flows
      fun vs => k (ρ.sets I.unit (tuple key st) vs) := by
  simp only [act_node, acts_cons, acts_nil]; rfl
theorem act_if_open (c a : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.IF_OPEN 0 [c, a]) ρ k =
      if I.isTrue (val I key here ρ c) then act I key here a ρ fun _ => .wrong else k ρ := by
  simp only [act_node, acts_cons, acts_nil]; rfl
theorem act_if_last (c a b : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.IF_LAST 0 [c, a, b]) ρ k =
      if I.isTrue (val I key here ρ c) then act I key here a ρ fun _ => .wrong else act I key here b ρ fun _ => .wrong := by
  simp only [act_node, acts_cons, acts_nil]; rfl

theorem act_while (c m b st : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.WHILE 0 [c, m, b, st]) ρ k = k (ρ.sets I.unit (tuple key st) (Gab'.while ((kids st).map (val I key here ρ))
      (fun s => I.toInt (val I key here (ρ.sets I.unit (tuple key st) s) m)) (fun s => I.isTrue (val I key here (ρ.sets I.unit (tuple key st) s) c))
      fun s => (act I key here b (ρ.sets I.unit (tuple key st) s) fun _ => .wrong).vals)) := by
  simp only [act_node, acts_cons, acts_nil]; rfl
theorem act_loop (c m b st : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.LOOP 0 [c, m, b, st]) ρ k = after (Gab'.loop ((kids st).map (val I key here ρ))
      (fun s => I.toInt (val I key here (ρ.sets I.unit (tuple key st) s) m)) (fun s => I.isTrue (val I key here (ρ.sets I.unit (tuple key st) s) c))
      fun s => (act I key here b (ρ.sets I.unit (tuple key st) s) fun _ => .wrong).flows) fun vs => k (ρ.sets I.unit (tuple key st) vs) := by
  simp only [act_node, acts_cons, acts_nil]; rfl
theorem act_for (x a z b st : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.FOR 0 [x, a, z, b, st]) ρ k = k (ρ.sets I.unit (tuple key st)
      (Gab'.each (I.toInt (val I key here ρ a)) (I.toInt (val I key here ρ z)) ((kids st).map (val I key here ρ)) fun i s =>
        (act I key here b ((ρ.set (binds key x) (I.int i)).sets I.unit (tuple key st) s) fun _ => .wrong).vals)) := by
  simp only [act_node, acts_cons, acts_nil]; rfl
theorem act_for_next (x a z b st : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.FOR_NEXT 0 [x, a, z, b, st]) ρ k = after
      (Gab'.eachFlow (I.toInt (val I key here ρ a)) (I.toInt (val I key here ρ z)) ((kids st).map (val I key here ρ)) fun i s =>
        (act I key here b ((ρ.set (binds key x) (I.int i)).sets I.unit (tuple key st) s) fun _ => .wrong).flows)
      fun vs => k (ρ.sets I.unit (tuple key st) vs) := by
  simp only [act_node, acts_cons, acts_nil]; rfl
theorem act_each (x xs b st : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.EACH 0 [x, xs, b, st]) ρ k = k (ρ.sets I.unit (tuple key st)
      (Gab'.every (I.elems (val I key here ρ xs)) ((kids st).map (val I key here ρ)) fun y s =>
        (act I key here b ((ρ.set (binds key x) y).sets I.unit (tuple key st) s) fun _ => .wrong).vals)) := by
  simp only [act_node, acts_cons, acts_nil]; rfl
theorem act_each_next (x xs b st : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.EACH_NEXT 0 [x, xs, b, st]) ρ k = after
      (Gab'.everyFlow (I.elems (val I key here ρ xs)) ((kids st).map (val I key here ρ)) fun y s =>
        (act I key here b ((ρ.set (binds key x) y).sets I.unit (tuple key st) s) fun _ => .wrong).flows)
      fun vs => k (ρ.sets I.unit (tuple key st) vs) := by
  simp only [act_node, acts_cons, acts_nil]; rfl

/-! ## What follows a block that writes variables -/

section
variable {L : List K} {ls bs st : List Name} {G : Means.Store K V → Out V} {ρ : Means.Store (Key K) V} {σ : Means.Store K V}
  {k : Means.Store (Key K) V → Out V}

/-- The block gives its variables as a value. -/
theorem value_next (h : Agree ρ σ) {y : Done K V} (hg : Goes y) (hy : y ≠ .lost) (hk : Every (Keeps (· ∈ st.map key) σ) y)
    (hG : ∀ ρ' σ', y = .go σ' → Agree ρ' σ' → k ρ' = G σ') (ls' bs' : List Name) :
    k (ρ.sets I.unit (st.map fun x => .named (key x)) (close key (onwardOf (key := key) false st) ls' bs' y).vals) = close key G ls bs y := by
  cases y with
  | go τ => exact hG _ τ rfl (sets_agree I.unit st h hk)
  | lost => exact absurd rfl hy
  | _ => exact hg.elim

/-- The block gives its variables or leaves. -/
theorem flow_next (h : Agree ρ σ) {y : Done K V} (hy : y ≠ .lost) (hk : Every (Keeps (· ∈ st.map key) σ) y)
    (hG : ∀ ρ' σ', y = .go σ' → Agree ρ' σ' → k ρ' = G σ') :
    after (close key (onwardOf (key := key) true st) ls bs y).flows (fun vs => k (ρ.sets I.unit (st.map fun x => .named (key x)) vs)) =
      close key G ls bs y := by
  cases y with
  | go τ => exact hG _ τ rfl (sets_agree I.unit st h hk)
  | lost => exact absurd rfl hy
  | _ => rfl

omit [DecidableEq K] in
/-- In a loop its variables go on in each way that leads to the next pass. -/
theorem flows_of {y : Done K V} (hy : y ≠ .lost) :
    (close key (onwardOf (key := key) true st) st bs y).flows = flowOf (valuesOf key st) (valuesOf key bs) y := by
  cases y with
  | lost => exact absurd rfl hy
  | _ => rfl

/-- Behind a loop. -/
theorem loop_next (h : Agree ρ σ) {y : Done K V} (hy : y ≠ .lost) (hp : Passes y) (hk : Every (Keeps (· ∈ st.map key) σ) y)
    (hG : ∀ ρ' σ', y = .go σ' → Agree ρ' σ' → k ρ' = G σ') :
    after (flowOf (valuesOf key st) (valuesOf key bs) y) (fun vs => k (ρ.sets I.unit (st.map fun x => .named (key x)) vs)) = close key G ls bs y := by
  cases y with
  | go τ => exact hG _ τ rfl (sets_agree I.unit st h hk)
  | lost => exact absurd rfl hy
  | ret v τ => rfl
  | _ => exact hp.elim
end
end
end Same
