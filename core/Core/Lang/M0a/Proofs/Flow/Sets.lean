module

public import Core.Lang.M0a.Proofs.Flow.Fed

/-
  The registers written at each address of a tree, and that its instructions keep to them.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The registers written at address `b` of an expression that begins at `a` with `V` written. -/
def KExpr.sets : KExpr → Reg → Nat → List Cell → Nat → List Cell
  | .lit _, _, _, V, _ | .reg _, _, _, V, _ => V
  | .bin _ x y, t, a, V, b =>
    if b < a + x.size then x.sets (t + 2) a V b
    else if b < a + x.size + y.size then y.sets (t + 2) (a + x.size) ((false, t) :: V) b
    else (false, t + 1) :: (false, t) :: V

theorem KExpr.size_pos : ∀ e : KExpr, 0 < e.size
  | .lit _ | .reg _ => Nat.one_pos
  | .bin _ _ _ => Nat.succ_pos _

theorem KExpr.sets_start (e : KExpr) : ∀ t a V, e.sets t a V a = V := by
  induction e with
  | lit n | reg r => exact fun _ _ _ => rfl
  | bin o x y ihx ihy =>
    intro t a V
    rw [KExpr.sets, if_pos (Nat.lt_add_of_pos_right x.size_pos), ihx]

/-- What `ρ` makes of a register. -/
def cell (ρ : Nat → Reg) (c : Cell) : Cell := (c.1, ρ c.2)

theorem flows_next {S : Nat → List Cell} {b : Nat} {i : Instr} {l : Option Nat} (hs : i.succs b = [b + 1] ∨ i.succs b = [])
    (h1 : gets i ⊆ S b) (h2 : S (b + 1) ⊆ puts i ++ S b) : Flows S b (i, l) := by
  refine ⟨h1, fun q hq => ?_⟩
  rcases hq with hq | rfl
  · rcases hs with hs | hs
    · rw [show (i, l).1.succs b = _ from hs] at hq
      rw [List.mem_singleton.mp hq]
      exact h2
    · rw [show (i, l).1.succs b = _ from hs] at hq
      cases hq
  · exact h2

theorem expr_flows {ρ : Nat → Reg} {S : Nat → List Cell} (e : KExpr) : ∀ {d t a V},
    (∀ b, a ≤ b → b < a + e.size → S b = e.sets t a V b) → S (a + e.size) ⊆ (false, d) :: V →
    (∀ r ∈ e.regs, (false, ρ r) ∈ V) → AllAt (Flows S) a ((e.instrs ρ d t).map (·, (none : Option Nat))) := by
  induction e with
  | lit n =>
    intro d t a V h1 h2 _
    refine ⟨flows_next (.inl rfl) (List.nil_subset _) ?_, trivial⟩
    rw [h1 a (Nat.le_refl _) (Nat.lt_succ_self _)]
    exact h2
  | reg r =>
    intro d t a V h1 h2 h3
    have hr := h3 r List.mem_cons_self
    refine ⟨flows_next (.inl rfl) ?_ ?_, trivial⟩
    · rw [h1 a (Nat.le_refl _) (Nat.lt_succ_self _)]
      exact List.cons_subset.mpr ⟨hr, List.cons_subset.mpr ⟨hr, List.nil_subset _⟩⟩
    · rw [h1 a (Nat.le_refl _) (Nat.lt_succ_self _)]
      exact h2
  | bin o x y ihx ihy =>
    intro d t a V h1 h2 h3
    have hx := x.size_pos
    have hy := y.size_pos
    rw [KExpr.size] at h1 h2
    have s1 : S (a + x.size) = (false, t) :: V := by
      rw [h1 _ (by omega) (by omega), KExpr.sets, if_neg (by omega), if_pos (by omega), KExpr.sets_start]
    have s2 : S (a + x.size + y.size) = (false, t + 1) :: (false, t) :: V := by
      rw [h1 _ (by omega) (by omega), KExpr.sets, if_neg (by omega), if_neg (by omega)]
    rw [KExpr.instrs, List.map_append, List.map_append, AllAt.append, AllAt.append, List.length_append,
      List.length_map, List.length_map, length_instrs, length_instrs]
    refine ⟨⟨ihx (V := V) (fun b hb hc => ?_) ?_ fun r hr => h3 r (List.mem_append_left _ hr),
      ihy (V := (false, t) :: V) (fun b hb hc => ?_) ?_ fun r hr =>
        List.mem_cons_of_mem _ (h3 r (List.mem_append_right _ hr))⟩, flows_next (.inl rfl) ?_ ?_, trivial⟩
    · rw [h1 b hb (by omega), KExpr.sets, if_pos hc]
    · rw [s1]
    · rw [h1 b (by omega) (by omega), KExpr.sets, if_neg (by omega), if_pos hc]
    · rw [s2]
    · rw [← Nat.add_assoc, s2]
      exact List.cons_subset.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        List.cons_subset.mpr ⟨List.mem_cons_self, List.nil_subset _⟩⟩
    · rw [← Nat.add_assoc, s2, show a + x.size + y.size + 1 = a + (x.size + y.size + 1) by omega]
      exact fun c hc => List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.subset_cons_self _ _)) (h2 hc)

/-- The registers written at address `b` of a tree that begins at `a` with `V` written. -/
def KCode.sets (ρ : Nat → Reg) (t : Reg) : KCode → Nat → List Cell → Nat → List Cell
  | .done, _, V, _ => V
  | .set r e k, a, V, b =>
    if b < a + e.size then e.sets t a V b else k.sets ρ t (a + e.size) ((false, ρ r) :: V) b
  | .atom s k, a, V, b => if b < a + 1 then V else k.sets ρ t (a + 1) (s.puts.map (cell ρ) ++ V) b
  | .cond _ x k, a, V, b | .loop _ x k, a, V, b =>
    if b < a + 2 then V else if b < a + 2 + x.size then x.sets ρ t (a + 2) V b
    else if b < a + x.size + 3 then V else k.sets ρ t (a + x.size + 3) V b
  | .alt _ x e k, a, V, b =>
    if b < a + 2 then V else if b < a + 2 + x.size then x.sets ρ t (a + 2) V b
    else if b < a + x.size + 3 then V else if b < a + x.size + 3 + e.size then e.sets ρ t (a + x.size + 3) V b
    else if b < a + x.size + e.size + 4 then V else k.sets ρ t (a + x.size + e.size + 4) V b

theorem KCode.sets_start (ρ : Nat → Reg) (t : Reg) (k : KCode) (a : Nat) (V : List Cell) : k.sets ρ t a V a = V := by
  cases k with
  | done => rfl
  | set r e k => rw [KCode.sets, if_pos (Nat.lt_add_of_pos_right e.size_pos), KExpr.sets_start]
  | atom s k => rw [KCode.sets, if_pos (Nat.lt_succ_self a)]
  | cond r x k | loop r x k | alt r x e k => rw [KCode.sets, if_pos (Nat.lt_add_of_pos_right (Nat.succ_pos 1))]

/-- `S` is the table of the tree `k` that begins at `a` with `V` written, and at its end has no more than `V`. -/
structure Tabled (ρ : Nat → Reg) (t : Reg) (S : Nat → List Cell) (k : KCode) (a : Nat) (V : List Cell) : Prop where
  here : ∀ b, a ≤ b → b < a + k.size → S b = k.sets ρ t a V b
  after : S (a + k.size) ⊆ V

theorem Tabled.start {ρ : Nat → Reg} {t : Reg} {S : Nat → List Cell} {k : KCode} {a : Nat} {V : List Cell}
    (h : Tabled ρ t S k a V) : S a ⊆ V := by
  by_cases hk : k.size = 0
  · have := h.after
    rwa [hk] at this
  · rw [h.here a (Nat.le_refl a) (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hk)), KCode.sets_start]

theorem flows_jump {S : Nat → List Cell} {b q : Nat} {l : Option Nat} (h1 : S q ⊆ S b) (h2 : S (b + 1) ⊆ S b) :
    Flows S b (.jump q, l) := by
  refine ⟨List.nil_subset _, fun p hp => ?_⟩
  rcases hp with hp | rfl
  · rw [List.mem_singleton.mp hp]
    exact h1
  · exact h2

theorem flows_branch {S : Nat → List Cell} {b q : Nat} {r : Reg} {l : Option Nat} (hr : (false, r) ∈ S b)
    (h1 : S q ⊆ S b) (h2 : S (b + 1) ⊆ S b) : Flows S b (.branch r q, l) := by
  refine ⟨List.cons_subset.mpr ⟨hr, List.nil_subset _⟩, fun p hp => ?_⟩
  rcases hp with hp | rfl
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact h1
    · rw [List.mem_singleton.mp hp]
      exact h2
  · exact h2

theorem atom_gets (ρ : Nat → Reg) (s : Atom) : gets (s.instr ρ) = s.gets.map (cell ρ) := by
  cases s
  case more => exact (Extra.off _ (by assumption)).elim
  all_goals rfl

theorem atom_puts (ρ : Nat → Reg) (s : Atom) : puts (s.instr ρ) = s.puts.map (cell ρ) := by
  cases s
  case more => exact (Extra.off _ (by assumption)).elim
  all_goals rfl

theorem atom_succs (ρ : Nat → Reg) (s : Atom) (b : Nat) :
    (s.instr ρ).succs b = [b + 1] ∨ (s.instr ρ).succs b = [] := by
  cases s with
  | stop => exact .inr rfl
  | more x on => exact (x.off on).elim
  | _ => exact .inl rfl

end Gabbro.Core.Lang.M0a
