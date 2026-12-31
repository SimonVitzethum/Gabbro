import SameState
import Framed
/-! # A call and the places that it writes -/
open Spec Prog Source Means Runs

namespace Same
section
variable {K V : Type} [DecidableEq K] (I : Sem K V) (key : Int → K) (here : (K × K) ⊕ K → List V → V × List V) (D : desk.Desk) (M : Lower.Me)

theorem name_row (x : Name) : rowOf (Lower.name x) ≠ pattern.TUPLE := by show pattern.NAME ≠ pattern.TUPLE; decide
theorem binder_row (x : Option Name) : rowOf (Lower.binder x) ≠ pattern.TUPLE := by
  cases x with
  | none => show pattern.UNUSED ≠ pattern.TUPLE; decide
  | some x => exact name_row x

theorem run_cons (t : Tree) (ts : List Tree) (ρ : Means.Store (Key K) V) :
    run (acts I key here (t :: ts)) ρ = act I key here t ρ (run (acts I key here ts)) := by
  rw [acts]; rfl

theorem act_let (x e : Tree) (h : rowOf x ≠ pattern.TUPLE) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.LET 0 [x, e]) ρ k = k (ρ.set (binds key x) (val I key here ρ e)) := by
  unfold act
  show (if rowOf x = pattern.TUPLE then _ else _) = _
  rw [ite_eq_right h]
theorem act_let_typed (x e t : Tree) (h : rowOf x ≠ pattern.TUPLE) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.LET_TYPED 0 [x, e, t]) ρ k = k (ρ.set (binds key x) (val I key here ρ e)) := by
  unfold act
  show (if rowOf x = pattern.TUPLE then _ else _) = _
  rw [ite_eq_right h]
theorem act_let_tuple (xs : List Tree) (e : Tree) (ρ : Means.Store (Key K) V) (k : Means.Store (Key K) V → Out V) :
    act I key here (.node pattern.LET 0 [.node pattern.TUPLE 0 xs, e]) ρ k =
      k (ρ.sets I.unit (xs.map (binds key)) ((results I key here ρ e).1 :: (results I key here ρ e).2)) := by
  unfold act; rfl

variable {I key here D M}

theorem steps_snoc {σ : Means.Store K V} (s : Step) : ∀ (ss : List Step) (v : V),
    steps I key D σ (ss ++ [s]) v = step I key D σ s (steps I key D σ ss v)
  | [], v => by rw [List.nil_append]; unfold steps steps; rfl
  | s' :: ss, v => by rw [List.cons_append]; unfold steps; exact steps_snoc s ss _

section
variable {ρ : Means.Store (Key K) V} {σ : Means.Store K V} (ha : Agree ρ σ) (hm : ∀ f, here (called key D M f) = I.call (full key D f))
include ha hm

theorem argument_same : ∀ a : Arg, (mean I key here ρ (Lower.argument D M a)).v I = arg I key D σ a
  | .value e => (value_same ha hm e).val
  | .lent p => by
    unfold Lower.argument; rw [mean_node ρ _ _ (by decide)]
    unfold means means
    show (applied I here [_]).1 = _
    rw [applied_parts (.cons (place_same ha hm p.place) .nil), I.row_one]; rfl

theorem called_same (f : Item) (as : List Arg) :
    results I key here ρ (Lower.called D M f as) = I.call (full key D f) (as.map (arg I key D σ)) := by
  unfold Lower.called results means
  show applied I here (mean I key here ρ (Lower.callee D M f) :: _) = _
  rw [callee_calls ρ hm]
  rw [means_map, List.map_map, List.map_map]
  exact congrArg _ (List.map_congr_left fun a _ => argument_same ha hm a)
theorem called_val (f : Item) (as : List Arg) :
    val I key here ρ (Lower.called D M f as) = (I.call (full key D f) (as.map (arg I key D σ))).1 := by
  rw [← called_same ha hm f as]
  unfold Lower.called val; rw [mean_node ρ _ _ (by decide)]; rfl

theorem changed_same (x : Name) (new : Tree) : ∀ (ws done : List Way),
    val I key here ρ (Lower.changed D M x new done ws) =
      updated I (val I key here ρ new) (ws.map (way I key D σ)) (place I key D σ (Spot.place ⟨x, done⟩))
  | [], done => by unfold Lower.changed updated; rfl
  | .field f :: ws, done => by
    have h1 : place I key D σ (Spot.place ⟨x, done ++ [.field f]⟩) = I.field (place I key D σ (Spot.place ⟨x, done⟩)) (key f) := by
      unfold Spot.place place; rw [List.map_append]; exact steps_snoc _ _ _
    unfold Lower.changed val; rw [mean_node ρ _ _ (by decide)]
    unfold means means means
    show I.setField (Mean.v I _) (key f) (val I key here ρ _) = _
    rw [changed_same x new ws, (place_same ha hm _).val, h1]; rfl
  | .index e :: ws, done => by
    have h1 : place I key D σ (Spot.place ⟨x, done ++ [.index e]⟩) = I.index (place I key D σ (Spot.place ⟨x, done⟩)) (expr I key D σ e) := by
      unfold Spot.place place; rw [List.map_append]; exact steps_snoc _ _ _
    unfold Lower.changed val; rw [mean_node ρ _ _ (by decide)]
    unfold means means means means
    show I.setIndex (Mean.v I _) (Mean.v I _) (val I key here ρ _) = _
    rw [changed_same x new ws, (place_same ha hm _).val, (plain_same ha hm e).val, h1]; rfl

/-- A place gets a value. -/
theorem put_same (p : Spot) (new : Tree) (k : Means.Store (Key K) V → Out V) :
    act I key here (Lower.put D M p new) ρ k =
      k (ρ.set (.named (key p.name)) (updated I (val I key here ρ new) (p.ways.map (way I key D σ)) (σ (key p.name)))) := by
  unfold Lower.put; rw [act_let _ _ _ _ _ (name_row _)]
  rw [changed_same ha hm]
  have : place I key D σ (Spot.place ⟨p.name, []⟩) = σ (key p.name) := by unfold Spot.place place; rfl
  rw [this]; rfl
end

/-- The variables that a call writes as a whole. -/
def wholes : List Arg → List Name
  | [] => []
  | .value _ :: as => wholes as
  | .lent p :: as => if p.ways.isEmpty then p.name :: wholes as else wholes as

/-- What the call gives back is known by the names that wait for it. -/
def Due (I : Sem K V) (key : Int → K) (ρ : Means.Store (Key K) V) : Nat → List Arg → List V → Prop
  | _, [], _ => True
  | n, .value _ :: as, vs => Due I key ρ (n + 1) as vs
  | n, .lent p :: as, vs => ρ (if p.ways.isEmpty then .named (key p.name) else .back n) = vs.headD I.unit ∧ Due I key ρ (n + 1) as vs.tail

theorem wholes_mem : ∀ {as : List Arg} {x : Name}, x ∈ wholes as → ∃ A B p, as = A ++ .lent p :: B ∧ p.ways = [] ∧ p.name = x
  | .value e :: as, x, h => by
    unfold wholes at h
    obtain ⟨A, B, p, rfl, h2⟩ := wholes_mem h
    exact ⟨.value e :: A, B, p, rfl, h2⟩
  | .lent q :: as, x, h => by
    unfold wholes at h
    split at h
    case isTrue h1 =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨[], as, q, rfl, List.isEmpty_iff.mp h1, rfl⟩
      · obtain ⟨A, B, p, rfl, h2⟩ := wholes_mem h
        exact ⟨.lent q :: A, B, p, rfl, h2⟩
    case isFalse =>
      obtain ⟨A, B, p, rfl, h2⟩ := wholes_mem h
      exact ⟨.lent q :: A, B, p, rfl, h2⟩

/-- Later names do not change what is due. -/
theorem due_set {ρ : Means.Store (Key K) V} {x : K} (v : V) : ∀ {n : Nat} {as : List Arg} {vs : List V}, x ∉ (wholes as).map key →
    Due I key ρ n as vs → Due I key (ρ.set (.named x) v) n as vs
  | _, [], _, _, _ => trivial
  | n, .value _ :: as, vs, h, g => by unfold Due at g ⊢; unfold wholes at h; exact due_set v h g
  | n, .lent p :: as, vs, h, g => by
    unfold Due at g ⊢; unfold wholes at h
    split at h
    case isTrue h1 =>
      rw [List.map_cons, List.mem_cons, not_or] at h
      refine ⟨?_, due_set v h.2 g.2⟩
      rw [ite_eq_left h1] at g ⊢
      unfold Means.Store.set; rw [ite_eq_right fun e => h.1 (Key.named.inj e).symm]; exact g.1
    case isFalse h1 =>
      refine ⟨?_, due_set v h g.2⟩
      rw [ite_eq_right h1] at g ⊢
      unfold Means.Store.set; rw [ite_eq_right fun e => nomatch e]; exact g.1

/-- Each name that waits is bound once. -/
theorem due_sets : ∀ (as : List Arg) (n : Nat) (vs : List V) (ρ : Means.Store (Key K) V),
    (∀ A B C p q, as = A ++ .lent p :: B ++ .lent q :: C → (p.ways = [] ∨ q.ways = []) → key p.name ≠ key q.name) →
    Due I key (ρ.sets I.unit ((Lower.givenBack n as).map (binds key)) vs) n as vs ∧
      (∀ y, (∀ x ∈ wholes as, y ≠ .named (key x)) → (∀ m, n ≤ m → y ≠ .back m) →
        ρ.sets I.unit ((Lower.givenBack n as).map (binds key)) vs y = ρ y)
  | [], n, vs, ρ, _ => ⟨trivial, fun _ _ _ => rfl⟩
  | .value e :: as, n, vs, ρ, h => by
    have := due_sets as (n + 1) vs ρ fun A B C p q e' => h (.value e :: A) B C p q (by rw [e']; rfl)
    unfold Lower.givenBack Due wholes
    exact ⟨this.1, fun y h1 h2 => this.2 y h1 fun m hm => h2 m (by omega)⟩
  | .lent p :: as, n, vs, ρ, h => by
    unfold Lower.givenBack Due wholes
    rw [List.map_cons]; unfold Means.Store.sets
    have h0 : binds key (if p.ways.isEmpty then Lower.name p.name else leaf pattern.BACK n) = if p.ways.isEmpty then .named (key p.name) else .back n := by
      split <;> rfl
    rw [h0]
    have := due_sets as (n + 1) vs.tail (ρ.set (if p.ways.isEmpty then .named (key p.name) else .back n) (vs.headD I.unit))
      fun A B C p' q e' => h (.lent p :: A) B C p' q (by rw [e']; rfl)
    refine ⟨⟨?_, this.1⟩, fun y h1 h2 => ?_⟩
    · rw [this.2 _ (fun x hx => ?_) (fun m hm => ?_)]
      · unfold Means.Store.set; rw [ite_eq_left rfl]
      · split
        case isFalse => exact fun e => nomatch e
        case isTrue hp =>
          obtain ⟨A, B, q, rfl, h3, rfl⟩ := wholes_mem hx
          exact fun e => h [] A B p q rfl (.inr h3) (Key.named.inj e)
      · split
        · exact fun e => nomatch e
        · intro e; have := Key.back.inj e; omega
    · split at h1
      case isTrue hp =>
        rw [this.2 y (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) fun m hm => h2 m (by omega), ite_eq_left hp]
        unfold Means.Store.set; rw [ite_eq_right (h1 _ List.mem_cons_self)]
      case isFalse hp =>
        rw [this.2 y h1 fun m hm => h2 m (by omega), ite_eq_right hp]
        unfold Means.Store.set; rw [ite_eq_right (h2 n (Nat.le_refl _))]

/-- The places get their values: at once where it is a whole variable, else line by line. -/
theorem putBack_same (hm : ∀ f, here (called key D M f) = I.call (full key D f)) {σ0 : Means.Store K V} {C : K → Prop} (rest : List Tree) :
    ∀ (as : List Arg) (n : Nat) (vs : List V) (ρ : Means.Store (Key K) V) (σ : Means.Store K V),
    (∀ A B C p q, as = A ++ .lent p :: B ++ .lent q :: C → (p.ways = [] ∨ q.ways = []) → key p.name ≠ key q.name) →
    (∀ p ∈ lentOf as, C (key p.name) ∧ ∀ x ∈ variablesOf (p.ways.map fun w => w.step.tree), ¬ C (key x)) →
    Due I key ρ n as vs → (∀ k, k ∉ (wholes as).map key → ρ (.named k) = σ k) → Keeps C σ0 σ → (∀ k, ¬ C k → ρ (.named k) = σ0 k) →
    ∃ ρ', run (acts I key here (Lower.putBack D M n as ++ rest)) ρ = run (acts I key here rest) ρ' ∧
      Agree ρ' (writeAll I ((lentOf as).map (spot I key D σ0)) vs σ) ∧ ρ' .result = ρ .result
  | [], n, vs, ρ, σ, _, _, _, h, _, _ => ⟨ρ, rfl, fun k => h k fun h => (nomatch h), rfl⟩
  | .value e :: as, n, vs, ρ, σ, h1, h2, h3, h4, h5, h6 => by
    unfold Due at h3; unfold wholes at h4; unfold Lower.putBack
    exact putBack_same hm rest as (n + 1) vs ρ σ (fun A B C p q e' => h1 (.value e :: A) B C p q (by rw [e']; rfl)) h2 h3 h4 h5 h6
  | .lent p :: as, n, vs, ρ, σ, h1, h2, h3, h4, h5, h6 => by
    unfold Due at h3; unfold wholes at h4; unfold Lower.putBack
    have h1' := fun A B C p' q (e' : as = A ++ .lent p' :: B ++ .lent q :: C) => h1 (.lent p :: A) B C p' q (by rw [e']; rfl)
    have h2' : ∀ p ∈ lentOf as, C (key p.name) ∧ ∀ x ∈ variablesOf (p.ways.map fun w => w.step.tree), ¬ C (key x) :=
      fun q hq => h2 q (List.mem_cons_of_mem _ hq)
    obtain ⟨hp, hx⟩ := h2 p List.mem_cons_self
    show ∃ ρ', _ ∧ Agree ρ' (writeAll I ((lentOf as).map _) vs.tail ((spot I key D σ0 p).write I (vs.headD I.unit) σ)) ∧ _
    have hw := h5.set hp (updated I (vs.headD I.unit) (p.ways.map (way I key D σ0)) (σ (key p.name)))
    split at h4
    case isTrue hi =>
      rw [ite_eq_left hi] at h3 ⊢
      have he := List.isEmpty_iff.mp hi
      refine putBack_same hm rest as (n + 1) vs.tail ρ _ h1' h2' h3.2 (fun k hk => ?_) hw h6
      unfold Where.write spot Means.Store.set; dsimp only
      by_cases e : k = key p.name
      · rw [ite_eq_left e, e, h3.1, he]; rfl
      · rw [ite_eq_right e]; exact h4 k fun h => (List.mem_cons.mp h).elim e hk
    case isFalse hi =>
      rw [ite_eq_right hi] at h3 ⊢
      have hn : key p.name ∉ (wholes as).map key := by
        intro h
        obtain ⟨x, hx, he⟩ := List.mem_map.mp h
        obtain ⟨A, B, q, rfl, h7, rfl⟩ := wholes_mem hx
        exact h1 [] A B p q rfl (.inr h7) he.symm
      -- the store of the text, seen from the program
      have ha : Agree ρ (fun k => ρ (.named k)) := fun _ => rfl
      rw [List.singleton_append, List.cons_append, run_cons, put_same ha hm]
      have hv : val I key here ρ (leaf pattern.BACK n) = vs.headD I.unit := by
        unfold leaf val; rw [mean_node ρ _ _ (by decide)]; exact h3.1
      have hy : p.ways.map (way I key D fun k => ρ (.named k)) = p.ways.map (way I key D σ0) := ways_on I D _ fun x h => h6 _ (hx x h)
      rw [hv, hy, h4 _ hn]
      obtain ⟨ρ', a, b, c⟩ := putBack_same hm rest as (n + 1) vs.tail
        (ρ.set (.named (key p.name)) (updated I (vs.headD I.unit) (p.ways.map (way I key D σ0)) (σ (key p.name)))) _ h1' h2' (due_set _ hn h3.2)
        (fun k hk => by
          unfold Means.Store.set
          by_cases e : k = key p.name
          · rw [ite_eq_left (congrArg Key.named e), ite_eq_left e]
          · rw [ite_eq_right fun h => e (Key.named.inj h), ite_eq_right e]; exact h4 k hk) hw
        (fun k hk => by
          unfold Means.Store.set; rw [ite_eq_right fun h : Key.named k = .named (key p.name) => hk ((Key.named.inj h).symm ▸ hp)]; exact h6 k hk)
      exact ⟨ρ', a, b, by rw [c]; unfold Means.Store.set; rw [ite_eq_right fun e => nomatch e]⟩
end
end Same
