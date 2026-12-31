import Kept
import SameValue
/-! # The variables that go through a statement -/
open Spec Prog Source Means Runs

namespace Same

/-- `key` is the text of a name: two names are the same where their texts are. -/
def Texts {K : Type} (D : desk.Desk) (key : Int → K) : Prop :=
  ∀ a b, a < desk.TOKENS → b < desk.TOKENS → (desk.same D.t a b = true ↔ key a = key b)

def Tokens (xs : List Name) : Prop := ∀ x ∈ xs, x < desk.TOKENS

section
variable {K V : Type} [DecidableEq K] (I : Sem K V) {key : Int → K} (here : (K × K) ⊕ K → List V → V × List V) {D : desk.Desk} (hk : Texts D key)

omit [DecidableEq K] in
include hk in
theorem any_same {xs : List Name} (h : Tokens xs) {x : Name} (hx : x < desk.TOKENS) :
    xs.any (Lower.same D · x) = true ↔ key x ∈ xs.map key := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, h1, h2⟩
    unfold Lower.same at h2
    rw [Bool.and_eq_true] at h2
    exact List.mem_map.mpr ⟨y, h1, (hk y x (h y h1) hx).mp h2.2⟩
  · intro h1
    obtain ⟨y, h1, h2⟩ := List.mem_map.mp h1
    refine ⟨y, h1, ?_⟩
    unfold Lower.same
    rw [decide_eq_true (h y h1), decide_eq_true hx, (hk y x (h y h1) hx).mpr h2]; rfl

omit [DecidableEq K] in
include hk in
theorem before_mem {makes : List Name} (hm : Tokens makes) : ∀ (xs seen : List Name), Tokens xs → Tokens seen → ∀ k,
    k ∈ (Lower.before D makes seen xs).map key ↔ k ∈ xs.map key ∧ k ∉ makes.map key ∧ k ∉ seen.map key
  | [], seen, _, _, k => by unfold Lower.before; exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | x :: xs, seen, h, hs, k => by
    have hx := h x List.mem_cons_self
    have hxs : Tokens xs := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h1 := any_same hk hm hx
    have h2 := any_same hk hs hx
    unfold Lower.before
    rw [decide_eq_true hx, Bool.not_true, Bool.or_false, List.map_cons]
    split
    case isTrue h3 =>
      rw [Bool.or_eq_true, h1, h2] at h3
      rw [before_mem hm xs seen hxs hs k]
      refine ⟨fun g => ⟨List.mem_cons_of_mem _ g.1, g.2⟩, fun g => ⟨(List.mem_cons.mp g.1).resolve_left ?_, g.2⟩⟩
      rintro rfl
      exact h3.elim g.2.1 g.2.2
    case isFalse h3 =>
      rw [Bool.or_eq_true, h1, h2, not_or] at h3
      have hs' : Tokens (seen ++ [x]) := fun y hy => (List.mem_append.mp hy).elim (hs y) fun e => (List.mem_singleton.mp e) ▸ hx
      rw [List.map_cons, List.mem_cons, before_mem hm xs _ hxs hs' k, List.mem_cons, List.map_append, List.mem_append]
      by_cases e : k = key x
      · subst e; exact ⟨fun _ => ⟨.inl rfl, h3⟩, fun _ => .inl rfl⟩
      · have : k ∉ List.map key [x] := fun h => e (List.mem_singleton.mp h)
        exact ⟨fun g => (g.resolve_left e).imp .inr fun g => ⟨g.1, fun h => g.2 (.inl h)⟩,
          fun g => .inr ⟨g.1.resolve_left e, g.2.1, fun h => h.elim g.2.2 this⟩⟩

theorem sets_agree (d : V) : ∀ (xs : List Name) {ρ : Means.Store (Key K) V} {τ σ : Means.Store K V}, Agree ρ τ → Keeps (· ∈ xs.map key) τ σ →
    Agree (ρ.sets d (xs.map fun x => .named (key x)) (xs.map fun x => σ (key x))) σ
  | [], ρ, τ, σ, h, g => fun k => (h k).trans (g k (fun h => nomatch h)).symm
  | x :: xs, ρ, τ, σ, h, g => by
    rw [List.map_cons, List.map_cons]; unfold Means.Store.sets
    refine sets_agree d xs (τ := τ.set (key x) (σ (key x))) (fun k => ?_) (fun k hk => ?_)
    · unfold Means.Store.set
      by_cases e : k = key x
      · rw [ite_eq_left (congrArg Key.named e), ite_eq_left e]; rfl
      · rw [ite_eq_right (fun h => e (Key.named.inj h)), ite_eq_right e]; exact h k
    · unfold Means.Store.set
      split
      case isTrue e => rw [e]
      case isFalse e => exact g k fun h => (List.mem_cons.mp h).elim e hk

theorem set_agree {ρ : Means.Store (Key K) V} {σ : Means.Store K V} (h : Agree ρ σ) (x : K) (v : V) : Agree (ρ.set (.named x) v) (σ.set x v) := by
  intro k; unfold Means.Store.set
  by_cases e : k = x
  · rw [ite_eq_left (congrArg Key.named e), ite_eq_left e]
  · rw [ite_eq_right (fun h => e (Key.named.inj h)), ite_eq_right e]; exact h k
theorem set_other {ρ : Means.Store (Key K) V} {σ : Means.Store K V} (h : Agree ρ σ) {x : Key K} (hx : ∀ k, x ≠ .named k) (v : V) :
    Agree (ρ.set x v) σ := by
  intro k; unfold Means.Store.set
  rw [ite_eq_right fun e => hx k e.symm]; exact h k

theorem binder_agree {ρ : Means.Store (Key K) V} {σ : Means.Store K V} (h : Agree ρ σ) (x : Option Name) (v : V) :
    Agree (ρ.set (binds key (Lower.binder x)) v) (Store.bind key σ x v) := by
  cases x with
  | none => exact set_other (x := .unused) h (fun _ h => nomatch h) v
  | some x => exact set_agree h _ v

theorem name_val {ρ : Means.Store (Key K) V} {σ : Means.Store K V} (h : Agree ρ σ) (x : Name) : val I key here ρ (Lower.name x) = σ (key x) := by
  unfold Lower.name leaf val; rw [mean_node ρ _ _ (by decide)]; exact h _

/-- The variables that go through what writes `w` and makes `m`. -/
def through_ (D : desk.Desk) (w m : List Name) : List Name := Lower.before D m [] w

omit [DecidableEq K] in
theorem state_tuple (w m : List Name) : tuple key (Lower.state D w m) = (through_ D w m).map fun x => .named (key x) := by
  unfold tuple Lower.state kids; rw [List.map_map]; rfl
theorem state_vals {ρ : Means.Store (Key K) V} {σ : Means.Store K V} (h : Agree ρ σ) (w m : List Name) :
    (kids (Lower.state D w m)).map (val I key here ρ) = (through_ D w m).map fun x => σ (key x) := by
  unfold Lower.state kids; rw [List.map_map]
  exact List.map_congr_left fun x _ => name_val I here h x
end

section
variable {K : Type} (key : Int → K)

/-- The names that it writes are tokens; those that it makes are tokens too and new. -/
def Named_ (L : List K) (w m : List Name) : Prop := Tokens w ∧ ∀ x ∈ m, x < desk.TOKENS ∧ key x ∉ L

variable {key}
theorem Named_.append {L : List K} {w m w' m' : List Name} (h : Named_ key L w m) (g : Named_ key L w' m') : Named_ key L (w ++ w') (m ++ m') :=
  ⟨fun x hx => (List.mem_append.mp hx).elim (h.1 x) (g.1 x), fun x hx => (List.mem_append.mp hx).elim (h.2 x) (g.2 x)⟩
theorem Named_.less {L L' : List K} {w m : List Name} (h : Named_ key L w m) (g : L' ⊆ L) : Named_ key L' w m :=
  ⟨h.1, fun x hx => ⟨(h.2 x hx).1, fun e => (h.2 x hx).2 (g e)⟩⟩
theorem new_names {L : List K} {x : Option Name} (h : New key L x) : Named_ key L [] x.toList :=
  ⟨(fun _ h => nomatch h), fun y hy => h y (Option.mem_toList.mp hy)⟩
theorem no_names (L : List K) : Named_ key L [] [] := ⟨(fun _ h => nomatch h), fun _ h => nomatch h⟩

mutual
theorem stmt_names : ∀ (s : Stmt) {L : List K}, FitsS key L s → Named_ key L s.writes s.makes
  | .bind x _ _, L, h => by unfold FitsS at h; unfold Stmt.writes Stmt.makes; exact new_names h
  | .set p _, L, h => by
    unfold FitsS at h; unfold Stmt.writes Stmt.makes
    exact ⟨fun x hx => List.mem_singleton.mp hx ▸ h.1, fun _ h => nomatch h⟩
  | .effect t f as h, L, hf => by
    unfold FitsS at hf; unfold Stmt.writes Stmt.makes
    obtain ⟨h1, -, h2, h3⟩ := hf
    refine Named_.append ⟨fun x hx => ?_, ?_⟩ (handler_names h h3)
    · rcases List.mem_append.mp hx with hx | hx
      · cases t with
        | «to» p => exact List.mem_singleton.mp hx ▸ (h1 p List.mem_cons_self).1
        | _ => exact nomatch hx
      · obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hx
        cases a with
        | value _ => exact nomatch hb
        | lent q =>
          obtain rfl := List.mem_singleton.mp hb
          exact (h1 q (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, ha, rfl⟩))).1
    · cases t with
      | bind x => exact (new_names h2).2
      | _ => exact fun _ h => nomatch h
  | .ret _, _, _ | .fail _, _, _ | .stop, _, _ | .again, _, _ => by unfold Stmt.writes Stmt.makes; exact no_names _
  | .when _ a, L, h => by unfold FitsS at h; unfold Stmt.writes Stmt.makes; exact block_names a h
  | .choose _ a b, L, h => by unfold FitsS at h; unfold Stmt.writes Stmt.makes; exact (block_names a h.1).append (block_names b h.2)
  | .while _ _ b, L, h => by unfold FitsS at h; unfold Stmt.writes Stmt.makes; exact block_names b h
  | .for x _ _ b, L, h | .each x _ b, L, h => by
    unfold FitsS at h; unfold Stmt.writes Stmt.makes
    exact (new_names h.1).append ((block_names b h.2).less (List.subset_append_left _ _))
theorem handler_names : ∀ (h : Handler) {L : List K}, FitsH key L h → Named_ key L h.writes h.makes
  | .none, _, _ | .pass, _, _ => by unfold Handler.writes Handler.makes; exact no_names _
  | .other x b, L, h => by
    unfold FitsH at h; unfold Handler.writes Handler.makes
    exact (new_names h.1).append ((block_names b h.2.2).less (List.subset_append_left _ _))
theorem block_names : ∀ (b : Block) {L : List K}, FitsB key L b → Named_ key L b.writes b.makes
  | .of ss, L, h => by
    unfold FitsB at h; unfold Block.writes Block.makes
    obtain ⟨E, h⟩ := h; exact stmts_names ss h
theorem stmts_names : ∀ (ss : List Stmt) {O L E : List K}, FitsL key O L ss E → Named_ key O (allWrites ss) (allMakes ss)
  | [], _, _, _, _ => by unfold allWrites allMakes; exact no_names _
  | s :: ss, O, L, E, h => by
    unfold FitsL at h; unfold allWrites allMakes
    obtain ⟨L', h0, -, h2, h3⟩ := h
    exact ((stmt_names s h2).less h0).append (stmts_names ss h3)
end
end

section
variable {K : Type} (key : Int → K)

/-- What is written is in scope, or made before. -/
def Known_ (L : List K) (w m : List Name) : Prop := ∀ k ∈ w.map key, k ∈ L ∨ k ∈ m.map key

variable {key}
theorem Known_.append {L : List K} {w m w' m' : List Name} (h : Known_ key L w m) (g : Known_ key (L ++ m.map key) w' m') :
    Known_ key L (w ++ w') (m ++ m') := by
  intro k hk
  rw [List.map_append] at hk ⊢
  rcases List.mem_append.mp hk with hk | hk
  · exact (h k hk).imp id (List.mem_append_left _)
  · rcases g k hk with g | g
    · exact (List.mem_append.mp g).imp id (List.mem_append_left _)
    · exact .inr (List.mem_append_right _ g)
theorem Known_.more {L L' : List K} {w m : List Name} (h : Known_ key L w m) (g : L ⊆ L') : Known_ key L' w m :=
  fun k hk => (h k hk).imp (fun h => g h) id
theorem known_none (L : List K) (m : List Name) : Known_ key L [] m := fun _ h => nomatch h

mutual
theorem stmt_known : ∀ (s : Stmt) {L : List K}, FitsS key L s → Known_ key L s.writes s.makes
  | .bind x _ _, L, h => by unfold Stmt.writes; exact known_none _ _
  | .set p _, L, h => by
    unfold FitsS at h; unfold Stmt.writes
    exact fun x hx => .inl (List.mem_singleton.mp hx ▸ h.2)
  | .effect t f as h, L, hf => by
    unfold FitsS at hf; unfold Stmt.writes Stmt.makes
    obtain ⟨h1, -, h2, h3⟩ := hf
    refine Known_.append (fun k hk => ?_) ((handler_known h h3).more (List.subset_append_left _ _))
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
    rcases List.mem_append.mp hx with hx | hx
    · cases t with
      | «to» p => exact .inl (List.mem_singleton.mp hx ▸ (h1 p List.mem_cons_self).2)
      | _ => exact nomatch hx
    · obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hx
      cases a with
      | value _ => exact nomatch hb
      | lent q =>
        obtain rfl := List.mem_singleton.mp hb
        exact .inl (h1 q (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, ha, rfl⟩))).2
  | .ret _, _, _ | .fail _, _, _ | .stop, _, _ | .again, _, _ => by unfold Stmt.writes; exact known_none _ _
  | .when _ a, L, h => by unfold FitsS at h; unfold Stmt.writes Stmt.makes; exact block_known a h
  | .choose _ a b, L, h => by
    unfold FitsS at h; unfold Stmt.writes Stmt.makes
    exact (block_known a h.1).append ((block_known b h.2).more (List.subset_append_left _ _))
  | .while _ _ b, L, h => by unfold FitsS at h; unfold Stmt.writes Stmt.makes; exact block_known b h
  | .for x _ _ b, L, h | .each x _ b, L, h => by
    unfold FitsS at h; unfold Stmt.writes Stmt.makes
    exact (known_none L x.toList).append (block_known b h.2)
theorem handler_known : ∀ (h : Handler) {L : List K}, FitsH key L h → Known_ key L h.writes h.makes
  | .none, _, _ | .pass, _, _ => by unfold Handler.writes; exact known_none _ _
  | .other x b, L, h => by
    unfold FitsH at h; unfold Handler.writes Handler.makes
    exact (known_none L x.toList).append (block_known b h.2.2)
theorem block_known : ∀ (b : Block) {L : List K}, FitsB key L b → Known_ key L b.writes b.makes
  | .of ss, L, h => by
    unfold FitsB at h; unfold Block.writes Block.makes
    obtain ⟨E, h⟩ := h; exact stmts_known ss h
theorem stmts_known : ∀ (ss : List Stmt) {O L E : List K}, FitsL key O L ss E → Known_ key L (allWrites ss) (allMakes ss)
  | [], _, _, _, _ => by unfold allWrites; exact known_none _ _
  | s :: ss, O, L, E, h => by
    unfold FitsL at h; unfold allWrites allMakes
    obtain ⟨L', -, h1, h2, h3⟩ := h
    refine ((stmt_known s h2).more h1).append ((stmts_known ss h3).more fun k hk => ?_)
    rcases List.mem_append.mp hk with hk | hk
    · exact List.mem_append_left _ (h1 hk)
    · refine List.mem_append_right _ (binds_made s hk)
theorem binds_made (s : Stmt) {k : K} (h : k ∈ added key s.binds) : k ∈ s.makes.map key := by
  cases s with
  | bind x _ _ => unfold Stmt.makes; exact h
  | effect t _ _ h' =>
    cases t with
    | bind x => unfold Stmt.makes; rw [List.map_append]; exact List.mem_append_left _ h
    | _ => exact nomatch h
  | _ => exact nomatch h
end
end

section
variable {K V : Type} [DecidableEq K] {key : Int → K} {D : desk.Desk} (hk : Texts D key)
omit [DecidableEq K] in
include hk in
/-- What a block changes is among the variables that go through it. -/
theorem changed_through {L : List K} {w m : List Name} (h : Named_ key L w m) {k : K} (g : Changed key L w k) : k ∈ (through_ D w m).map key := by
  refine (before_mem hk (fun x hx => (h.2 x hx).1) w [] h.1 (fun _ h => nomatch h) k).mpr ⟨g.1, fun e => ?_, fun h => nomatch h⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp e
  exact (h.2 x hx).2 g.2
omit [DecidableEq K] in
include hk in
theorem through_known {L : List K} {w m : List Name} (h : Named_ key L w m) (h' : Known_ key L w m) {k : K} (g : k ∈ (through_ D w m).map key) :
    k ∈ L := by
  obtain ⟨g1, g2, -⟩ := (before_mem hk (fun x hx => (h.2 x hx).1) w [] h.1 (fun _ h => nomatch h) k).mp g
  exact (h' k g1).resolve_right g2
end
end Same
