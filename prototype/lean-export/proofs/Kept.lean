import Fits
import LowerLines
/-! # What a run leaves as it was, and how it can end -/
open Spec Prog Source Means Runs

namespace Same
section
variable {K V : Type} [DecidableEq K]

/-- Every store that a run ends with satisfies `P`. -/
def Every (P : Means.Store K V → Prop) : Done K V → Prop
  | .go σ | .stop σ | .again σ | .ret _ σ => P σ
  | .lost => True

/-- The run goes on with what follows, if it is not lost. -/
def Goes : Done K V → Prop
  | .go _ | .lost => True
  | _ => False
def Leaves : Done K V → Prop
  | .go _ => False
  | _ => True

theorem Every.mono {P Q : Means.Store K V → Prop} (h : ∀ σ, P σ → Q σ) : ∀ {x : Done K V}, Every P x → Every Q x
  | .go _, g | .stop _, g | .again _, g | .ret _ _, g => h _ g
  | .lost, _ => trivial

/-- `σ` is `ρ` but for the names in `C`. -/
def Keeps (C : K → Prop) (ρ σ : Means.Store K V) : Prop := ∀ k, ¬ C k → σ k = ρ k

theorem Keeps.refl (C : K → Prop) (ρ : Means.Store K V) : Keeps C ρ ρ := fun _ _ => rfl
theorem Keeps.trans {C : K → Prop} {ρ σ τ : Means.Store K V} (h : Keeps C ρ σ) (g : Keeps C σ τ) : Keeps C ρ τ :=
  fun k hk => (g k hk).trans (h k hk)
theorem Keeps.mono {C E : K → Prop} {ρ σ : Means.Store K V} (h : Keeps C ρ σ) (g : ∀ k, C k → E k) : Keeps E ρ σ :=
  fun k hk => h k fun c => hk (g k c)
theorem Keeps.set {C : K → Prop} {ρ σ : Means.Store K V} (h : Keeps C ρ σ) {x : K} (hx : C x) (v : V) : Keeps C ρ (σ.set x v) := by
  intro k hk
  unfold Means.Store.set
  rw [ite_eq_right (fun e : k = x => hk (e.symm ▸ hx))]; exact h k hk

theorem repeated_every {C : K → Prop} {m : Means.Store K V → Int} {c : Means.Store K V → Bool} {f : Means.Store K V → Done K V}
    (h : ∀ ρ, Every (Keeps C ρ) (f ρ)) (ρ : Means.Store K V) : Every (Keeps C ρ) (repeated m c f ρ) := by
  unfold repeated
  have h1 := h ρ
  split
  case isFalse => exact Keeps.refl C ρ
  case isTrue =>
    split
    case h_1 σ e | h_2 σ e =>
      rw [e] at h1
      split
      case isTrue => exact (repeated_every h σ).mono fun τ hτ => Keeps.trans h1 hτ
      case isFalse => trivial
    case h_3 σ e => rw [e] at h1; exact h1
    case h_4 => exact h1
termination_by (m ρ).toNat

theorem through_every {α : Type} {C : K → Prop} {f : α → Means.Store K V → Done K V} (h : ∀ x ρ, Every (Keeps C ρ) (f x ρ)) :
    ∀ (xs : List α) (ρ : Means.Store K V), Every (Keeps C ρ) (through f xs ρ)
  | [], ρ => Keeps.refl C ρ
  | x :: xs, ρ => by
    unfold through
    have h1 := h x ρ
    split
    case h_1 σ e | h_2 σ e => rw [e] at h1; exact (through_every h xs σ).mono fun τ hτ => Keeps.trans h1 hτ
    case h_3 σ e => rw [e] at h1; exact h1
    case h_4 => exact h1

omit [DecidableEq K] in
theorem repeated_goes {m : Means.Store K V → Int} {c : Means.Store K V → Bool} {f : Means.Store K V → Done K V}
    (h : ∀ ρ, Goes (f ρ)) (ρ : Means.Store K V) : Goes (repeated m c f ρ) := by
  unfold repeated
  have h1 := h ρ
  split
  case isFalse => trivial
  case isTrue =>
    split
    case h_1 σ e | h_2 σ e =>
      split
      case isTrue => exact repeated_goes h σ
      case isFalse => trivial
    case h_3 σ e => trivial
    case h_4 => exact h1
termination_by (m ρ).toNat

omit [DecidableEq K] in
theorem through_goes {α : Type} {f : α → Means.Store K V → Done K V} (h : ∀ x ρ, Goes (f x ρ)) :
    ∀ (xs : List α) (ρ : Means.Store K V), Goes (through f xs ρ)
  | [], ρ => trivial
  | x :: xs, ρ => by
    unfold through
    have h1 := h x ρ
    split
    case h_1 σ e | h_2 σ e => exact through_goes h xs σ
    case h_3 σ e => trivial
    case h_4 => exact h1

theorem goes_end {key : Int → K} {y : Done K V} (h : Goes y) (x : Option Name) (ρ : Means.Store K V) : Goes (Done.end key y x ρ) := by
  cases x with
  | none => exact h
  | some x => cases y <;> exact h
theorem leaves_end {key : Int → K} {y : Done K V} (h : Leaves y) (x : Option Name) (ρ : Means.Store K V) : Leaves (Done.end key y x ρ) := by
  cases x with
  | none => exact h
  | some x => cases y <;> exact h
omit [DecidableEq K] in
theorem leaves_then {y : Done K V} (h : Leaves y) (f : Means.Store K V → Done K V) : Leaves (y.then f) := by
  cases y <;> first | exact h.elim | exact h
omit [DecidableEq K] in
theorem then_leaves (y : Done K V) {f : Means.Store K V → Done K V} (h : ∀ ρ, Leaves (f ρ)) : Leaves (y.then f) := by
  cases y <;> first | trivial | exact h _
omit [DecidableEq K] in
theorem goes_then {y : Done K V} (h : Goes y) {f : Means.Store K V → Done K V} (g : ∀ ρ, Goes (f ρ)) : Goes (y.then f) := by
  cases y <;> first | exact g _ | exact h

/-- Behind the block that made `x` nothing is left of it. -/
theorem every_end {key : Int → K} {C : K → Prop} {y : Done K V} {ρ : Means.Store K V} {x : Option Name}
    (h : Every (Keeps (fun k => C k ∨ k ∈ added key x) ρ) y) : Every (Keeps C ρ) (Done.end key y x ρ) := by
  cases x with
  | none =>
    refine Every.mono (fun σ hσ k hk => hσ k ?_) h
    rintro (h | h)
    · exact hk h
    · exact nomatch h
  | some x =>
    have h1 : ∀ σ, Keeps (fun k => C k ∨ k ∈ added key (some x)) ρ σ → Keeps C ρ (σ.set (key x) (ρ (key x))) := by
      intro σ hσ k hk
      unfold Means.Store.set
      split
      case isTrue e => rw [e]
      case isFalse e => exact hσ k (fun h => h.elim hk fun h => e (List.mem_singleton.mp h))
    cases y <;> first | exact h1 _ h | trivial

variable (I : Sem K V) (key : Int → K) (D : desk.Desk) (fails : Bool)

theorem writeAll_keeps {C : K → Prop} : ∀ (ws : List (Where K V)) (vs : List V) (ρ : Means.Store K V), (∀ w ∈ ws, C w.name) →
    Keeps C ρ (writeAll I ws vs ρ)
  | [], _, ρ, _ => Keeps.refl C ρ
  | w :: ws, vs, ρ, h => by
    unfold writeAll
    exact ((Keeps.refl C ρ).set (h w List.mem_cons_self) _).trans (writeAll_keeps ws _ _ fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem bind_keeps {C : K → Prop} (ρ : Means.Store K V) {x : Option Name} (h : ∀ k ∈ added key x, C k) (v : V) :
    Keeps C ρ (Store.bind key ρ x v) := by
  cases x with
  | none => exact Keeps.refl C ρ
  | some x => exact (Keeps.refl C ρ).set (h _ List.mem_cons_self) v

mutual
theorem stmt_goes : ∀ s : Stmt, s.leaves = false → ∀ ρ, Goes (stmt I key D fails s ρ)
  | .bind _ _ _, _, _ | .set _ _, _, _ => by unfold stmt; trivial
  | .effect t f as h, hl, ρ => by
    unfold stmt; dsimp only
    cases t with
    | returned => unfold Stmt.leaves at hl; exact nomatch hl
    | _ =>
      unfold Stmt.leaves at hl
      cases h with
      | none => trivial
      | _ => unfold Handler.leaves at hl; exact nomatch hl
  | .ret _, h, _ | .fail _, h, _ | .stop, h, _ | .again, h, _ => by unfold Stmt.leaves at h; exact nomatch h
  | .when c a, h, ρ => by
    unfold Stmt.leaves at h; unfold stmt
    split
    · exact block_goes a h ρ
    · trivial
  | .choose c a b, h, ρ => by
    unfold Stmt.leaves at h; unfold stmt
    rw [Bool.or_eq_false_iff] at h
    split
    · exact block_goes a h.1 ρ
    · exact block_goes b h.2 ρ
  | .while _ _ b, h, ρ => by unfold Stmt.leaves at h; unfold stmt; exact repeated_goes (block_goes b h) ρ
  | .for _ _ _ b, h, ρ | .each _ _ b, h, ρ => by
    unfold Stmt.leaves at h; unfold stmt; exact through_goes (fun _ _ => goes_end (block_goes b h _) _ _) _ ρ
theorem block_goes : ∀ b : Block, b.leaves = false → ∀ ρ, Goes (block I key D fails b ρ)
  | .of ss, h, ρ => by unfold Block.leaves at h; unfold block; exact stmts_goes ss h ρ
theorem stmts_goes : ∀ ss : List Stmt, anyLeaves ss = false → ∀ ρ, Goes (stmts I key D fails ss ρ)
  | [], _, _ => by unfold stmts; trivial
  | s :: ss, h, ρ => by
    unfold anyLeaves at h; rw [Bool.or_eq_false_iff] at h
    unfold stmts; exact goes_end (goes_then (stmt_goes s h.1 ρ) (stmts_goes ss h.2)) _ _
end

mutual
theorem stmt_ends : ∀ (s : Stmt) {L : List K}, s.ends = true → FitsS key L s → ∀ ρ, Leaves (stmt I key D fails s ρ)
  | .bind _ _ _, _, h, _, _ | .set _ _, _, h, _, _ | .when _ _, _, h, _, _ | .while _ _ _, _, h, _, _ | .for _ _ _ _, _, h, _, _
  | .each _ _ _, _, h, _, _ => by unfold Stmt.ends at h; exact nomatch h
  | .ret none, _, _, _, _ | .ret (some _), _, _, _, _ | .fail _, _, _, _, _ | .stop, _, _, _, _ | .again, _, _, _, _ => by unfold stmt; trivial
  | .effect t f as h, L, he, hf, ρ => by
    unfold stmt; dsimp only
    unfold FitsS at hf
    cases t with
    | returned =>
      split
      · trivial
      · trivial
      · exact handler_ends h (by assumption) hf.2.2.2 _ _
    | _ => unfold Stmt.ends at he; exact nomatch he
  | .choose c a b, L, he, hf, ρ => by
    unfold Stmt.ends at he; unfold stmt; unfold FitsS at hf
    rw [Bool.and_eq_true] at he
    split
    · exact block_ends a he.1 hf.1 ρ
    · exact block_ends b he.2 hf.2 ρ
theorem handler_ends : ∀ (h : Handler) {L : List K}, h.isNone = false → FitsH key L h → ∀ e ρ, Leaves (handler I key D fails h e ρ)
  | .none, _, h, _, _, _ => nomatch h
  | .pass, _, _, _, _, _ => by unfold handler; trivial
  | .other x b, L, _, hf, e, ρ => by
    unfold FitsH at hf; unfold handler
    exact leaves_end (block_ends b hf.2.1 hf.2.2 _) _ _
theorem block_ends : ∀ (b : Block) {L : List K}, b.ends = true → FitsB key L b → ∀ ρ, Leaves (block I key D fails b ρ)
  | .of ss, L, he, hf, ρ => by
    unfold Block.ends at he; unfold FitsB at hf; unfold block
    obtain ⟨E, hf⟩ := hf
    exact stmts_ends ss he hf ρ
theorem stmts_ends : ∀ (ss : List Stmt) {O L E : List K}, lastEnds ss = true → FitsL key O L ss E → ∀ ρ, Leaves (stmts I key D fails ss ρ)
  | [], _, _, _, h, _, _ => by unfold lastEnds at h; exact nomatch h
  | [s], O, L, E, h, hf, ρ => by
    unfold lastEnds at h; unfold FitsL at hf; unfold stmts
    obtain ⟨L', -, -, h1, -⟩ := hf
    exact leaves_end (leaves_then (stmt_ends s h h1 ρ) _) _ _
  | s :: t :: ss, O, L, E, h, hf, ρ => by
    unfold lastEnds at h; unfold FitsL at hf; unfold stmts
    obtain ⟨L', -, -, -, h1⟩ := hf
    exact leaves_end (then_leaves _ (stmts_ends (t :: ss) h h1)) _ _
end

/-- What a statement changes: what it writes, and that only where it is in scope. -/
abbrev Changed (L : List K) (ws : List Name) (k : K) : Prop := k ∈ ws.map key ∧ k ∈ L

mutual
theorem stmt_keeps : ∀ (s : Stmt) {L : List K}, FitsS key L s → ∀ ρ,
    Every (Keeps (fun k => Changed key L s.writes k ∨ k ∈ added key s.binds) ρ) (stmt I key D fails s ρ)
  | .bind x e t, L, _, ρ => by unfold stmt; exact bind_keeps key ρ (fun _ h => .inr h) _
  | .set p e, L, h, ρ => by
    unfold FitsS at h; unfold stmt
    exact (Keeps.refl _ ρ).set (.inl ⟨by unfold Stmt.writes; exact List.mem_cons_self, h.2⟩) _
  | .effect t f as h, L, hf, ρ => by
    unfold FitsS at hf
    obtain ⟨h1, -, -, h2⟩ := hf
    unfold stmt; dsimp only
    have h3 : ∀ p ∈ lentOf as, key p.name ∈ (Stmt.effect t f as h).writes.map key := by
      intro p hp
      unfold Stmt.writes
      refine List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ?_)))
      obtain ⟨a, ha, hb⟩ := List.mem_filterMap.mp hp
      cases a with
      | value _ => exact nomatch hb
      | lent q => obtain rfl := Option.some.inj hb; exact ⟨_, ha, List.mem_cons_self⟩
    have h4 := writeAll_keeps I (C := fun k => Changed key L (Stmt.effect t f as h).writes k ∨ k ∈ added key (Stmt.effect t f as h).binds)
      ((lentOf as).map (spot I key D ρ)) (I.call (full key D f) (as.map (arg I key D ρ))).2 ρ (by
        intro w hw
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
        exact .inl ⟨h3 p hp, (h1 p (List.mem_append_right _ hp)).2⟩)
    generalize writeAll I _ _ ρ = σ at h4 ⊢
    have h5 : ∀ v, Every (Keeps (fun k => Changed key L (Stmt.effect t f as h).writes k ∨ k ∈ added key (Stmt.effect t f as h).binds) ρ)
        (finish I key D fails ρ t v σ) := by
      intro v
      cases t with
      | nobody => exact h4
      | returned => exact h4
      | bind x => exact h4.trans (bind_keeps key σ (fun _ h => .inr h) v)
      | «to» p =>
        exact h4.set (.inl ⟨by unfold Stmt.writes; exact List.mem_cons_self, (h1 p (List.mem_append_left _ List.mem_cons_self)).2⟩) _
    split
    · exact h5 _
    · exact h5 _
    · refine (handler_keeps h h2 _ σ).mono fun τ hτ => h4.trans (hτ.mono fun k hk => .inl ⟨?_, hk.2⟩)
      unfold Stmt.writes; rw [List.map_append]; exact List.mem_append_right _ hk.1
  | .ret none, _, _, ρ | .ret (some _), _, _, ρ | .fail _, _, _, ρ | .stop, _, _, ρ | .again, _, _, ρ => by unfold stmt; exact Keeps.refl _ ρ
  | .when c a, L, h, ρ => by
    unfold FitsS at h; unfold stmt Stmt.writes
    split
    · exact (block_keeps a h ρ).mono fun _ g => g.mono fun _ => .inl
    · exact Keeps.refl _ ρ
  | .choose c a b, L, h, ρ => by
    unfold FitsS at h; unfold stmt Stmt.writes
    split
    · exact (block_keeps a h.1 ρ).mono fun _ g => g.mono fun _ h => .inl ⟨by rw [List.map_append]; exact List.mem_append_left _ h.1, h.2⟩
    · exact (block_keeps b h.2 ρ).mono fun _ g => g.mono fun _ h => .inl ⟨by rw [List.map_append]; exact List.mem_append_right _ h.1, h.2⟩
  | .while c m b, L, h, ρ => by
    unfold FitsS at h; unfold stmt Stmt.writes
    exact (repeated_every (block_keeps b h) ρ).mono fun _ g => g.mono fun _ => .inl
  | .for x a z b, L, h, ρ => by
    unfold FitsS at h; unfold stmt Stmt.writes
    exact (through_every (fun (i : Int) ρ => loop_keeps x b h.2 (I.int i) ρ) _ ρ).mono fun _ g => g.mono fun _ => .inl
  | .each x xs b, L, h, ρ => by
    unfold FitsS at h; unfold stmt Stmt.writes
    exact (through_every (fun v ρ => loop_keeps x b h.2 v ρ) _ ρ).mono fun _ g => g.mono fun _ => .inl
theorem loop_keeps (x : Option Name) : ∀ (b : Block) {L : List K}, FitsB key (L ++ added key x) b → ∀ v ρ,
    Every (Keeps (Changed key L b.writes) ρ) (Done.end key (block I key D fails b (Store.bind key ρ x v)) x ρ)
  | .of ss, L, h, v, ρ => by
    unfold FitsB at h
    obtain ⟨E, h⟩ := h
    refine every_end ((stmts_keeps ss h (Store.bind key ρ x v)).mono fun σ hσ => ?_)
    refine (bind_keeps key ρ (fun _ h => .inr h) v).trans (hσ.mono fun k hk => ?_)
    rcases List.mem_append.mp hk.2 with h1 | h1
    · exact .inl ⟨by unfold Block.writes; exact hk.1, h1⟩
    · exact .inr h1
theorem handler_keeps : ∀ (h : Handler) {L : List K}, FitsH key L h → ∀ e ρ,
    Every (Keeps (Changed key L h.writes) ρ) (handler I key D fails h e ρ)
  | .none, _, _, _, ρ | .pass, _, _, _, ρ => by unfold handler; exact Keeps.refl _ ρ
  | .other x b, L, h, e, ρ => by
    unfold FitsH at h; unfold handler Handler.writes
    exact loop_keeps x b h.2.2 e ρ
theorem block_keeps : ∀ (b : Block) {L : List K}, FitsB key L b → ∀ ρ, Every (Keeps (Changed key L b.writes) ρ) (block I key D fails b ρ)
  | .of ss, L, h, ρ => by
    unfold FitsB at h; unfold block Block.writes
    obtain ⟨E, h⟩ := h
    exact stmts_keeps ss h ρ
theorem stmts_keeps : ∀ (ss : List Stmt) {O L E : List K}, FitsL key O L ss E → ∀ ρ,
    Every (Keeps (Changed key L (allWrites ss)) ρ) (stmts I key D fails ss ρ)
  | [], _, _, _, _, ρ => by unfold stmts; exact Keeps.refl _ ρ
  | s :: ss, O, L, E, h, ρ => by
    unfold FitsL at h; unfold stmts allWrites
    obtain ⟨L', -, h1, h2, h3⟩ := h
    refine every_end ?_
    have h4 := stmt_keeps s h2 ρ
    have h5 : Every (Keeps (fun k => Changed key L (s.writes ++ allWrites ss) k ∨ k ∈ added key s.binds) ρ) (stmt I key D fails s ρ) :=
      h4.mono fun σ hσ => hσ.mono fun k hk => hk.imp (fun h => ⟨by rw [List.map_append]; exact List.mem_append_left _ h.1, h1 h.2⟩) id
    generalize stmt I key D fails s ρ = y at h5 ⊢
    cases y with
    | go σ =>
      refine (stmts_keeps ss h3 σ).mono fun τ hτ => Keeps.trans h5 (hτ.mono fun k hk => ?_)
      rcases List.mem_append.mp hk.2 with g | g
      · exact .inl ⟨by rw [List.map_append]; exact List.mem_append_right _ hk.1, h1 g⟩
      · exact .inr g
    | _ => exact h5
end
end
end Same
