import Read
import Node
/-! # Whether an expression says something -/
open Gab' Spec Source

/-- The node of a part. -/
def Source.Part.row : Part → Int
  | .sign s => Prog.source.PLUS + s.val
  | .number _ => Prog.source.NUMBER
  | .code _ => Prog.source.CODE
  | .yes => Prog.source.TRUE
  | .no => Prog.source.FALSE
  | .not _ => Prog.source.NOT
  | .group _ => Prog.source.GROUP
  | .array _ => Prog.source.ARRAY
  | .repeated .. => Prog.source.REPEAT
  | .bytes _ => Prog.source.BYTES
  | .case .. => Prog.source.CASE
  | .place _ => Prog.source.PLACE
  | .call .. => Prog.source.CALL
  | .made .. => Prog.source.MADE

theorem part_node (p : Part) : ∃ v ks, p.tree = .node p.row v ks := by
  cases p with
  | place p => obtain ⟨g, x, ss⟩ := p; exact ⟨_, _, rfl⟩
  | _ => exact ⟨_, _, rfl⟩

theorem sign_row (p : Part) : (p.row ≥ Prog.source.EQUAL ∧ p.row ≤ Prog.source.OR) ↔ p.isSign = true := by
  cases p with
  | sign s => revert s; decide
  | _ => exact of_decide_eq_true rfl

theorem other_row (p : Part) (h1 : ∀ q, p ≠ .not q) (h2 : ∀ e, p ≠ .group e) :
    p.row ≠ Prog.source.NOT ∧ p.row ≠ Prog.source.GROUP ∧ p.row ≠ Prog.source.EXPRESSION ∧ p.isClaim = false := by
  cases p with
  | sign s => refine ⟨?_, ?_, ?_, rfl⟩ <;> (clear h1 h2; revert s; decide)
  | not q => exact absurd rfl (h1 q)
  | group e => exact absurd rfl (h2 e)
  | _ => exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, rfl⟩

theorem claim_gives (m : Nat) (s : Wds) (hs : Good s) :
    (∀ (e : Expr) k d, At s.all k e.tree.words → Gives (· = e.isClaim) (Prog.source.is_claim.tie' m s k d)) ∧
    (∀ (p : Part) k d, At s.all k p.tree.words → Gives (· = p.isClaim) (Prog.source.is_claim.tie' m s k d)) := by
  induction m with
  | zero => exact ⟨fun _ _ _ _ => (by intro _ h; cases h), fun _ _ _ _ => (by intro _ h; cases h)⟩
  | succ m ih =>
    unfold Prog.source.is_claim.tie'
    constructor
    · rintro ⟨ps⟩ k d h
      obtain ⟨h1, -, h2, h4, h3⟩ := node_at (ks := partTrees ps) hs h
      rw [words_len, partTrees_map] at h2
      rw [partTrees_map] at h3
      refine body_of ?_
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      tidy
      rw [h1, h2, ite_eq_right (by omega), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      tidy
      refine scan_loop (P := fun p => p.isSign = false) ps (k + 3) h3 (by omega) ?_ ?_
      · intro a p b i hp _ h he
        obtain ⟨v, ks, hv⟩ := part_node p
        obtain ⟨h5, h6, -⟩ := past_at hs h
        obtain ⟨h7, -⟩ := node_at hs (hv ▸ h)
        rw [h7, h5, wp_ite]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [sign_row] at h
          intro _ hr; cases hr
          unfold Expr.isClaim
          rw [hp, List.any_append, List.any_cons, h, Bool.true_or, Bool.or_true, Bool.true_or]
        · rw [ite_eq_right (by omega)]
          exact ⟨Bool.eq_false_iff.2 (fun h' => h ((sign_row p).2 h')), rfl⟩
      · intro hall
        have hno : (Expr.of ps).isClaim = oneClaim ps := by
          unfold Expr.isClaim
          rw [List.any_eq_false.2 (fun p hp => by rw [hall p hp]; decide), Bool.false_or]
        rw [hno]
        cases ps with
        | nil =>
          rw [ite_eq_left (by have : (forest (List.map Part.tree [])).len = 0 := rfl; omega)]
          intro _ h; cases h; rfl
        | cons p ps =>
          rw [List.map_cons, forest_cons] at h3 ⊢
          obtain ⟨h5, h6, -⟩ := past_at hs h3.left
          have h7 := len_nonneg (forest (ps.map Part.tree))
          rw [len_append, h5, ite_eq_right (by omega)]
          cases ps with
          | nil =>
            have : (forest (List.map Part.tree [])).len = 0 := rfl
            rw [ite_eq_right (by omega)]
            rcases hr : Prog.source.is_claim.tie' m s (k + 3) (d - 1) with e | v
            · intro _ h; cases h
            · intro _ h; cases h; exact ih.2 p _ _ h3.left v hr
          | cons p' ps =>
            rw [List.map_cons, forest_cons, len_append] at h7 ⊢
            have := words_pos p'.tree; have := len_nonneg (forest (ps.map Part.tree))
            rw [ite_eq_left (by omega)]
            intro _ h; cases h; rfl
    · intro p k d h
      obtain ⟨v, ks, hv⟩ := part_node p
      obtain ⟨h1, -, -, h4, h3⟩ := node_at hs (hv ▸ h)
      refine body_of ?_
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      tidy
      rw [h1, ite_eq_right (by omega)]
      by_cases hn : ∃ q, p = .not q
      · obtain ⟨q, rfl⟩ := hn
        unfold Part.row; rw [ite_eq_left rfl]; intro _ h; cases h; rfl
      by_cases hg : ∃ e, p = .group e
      · obtain ⟨e, rfl⟩ := hg
        unfold Part.row; rw [ite_eq_right (of_decide_eq_true rfl), ite_eq_left rfl]
        cases hv
        rw [forest_one] at h3
        rcases hr : Prog.source.is_claim.tie' m s (k + 3) (d - 1) with e' | v
        · intro _ h; cases h
        · intro _ h; cases h; exact ih.1 e _ _ h3 v hr
      · obtain ⟨a, b, c, h5⟩ := other_row p (fun q h => hn ⟨q, h⟩) (fun e h => hg ⟨e, h⟩)
        rw [ite_eq_right a, ite_eq_right b, ite_eq_left c]
        intro _ h; cases h; exact h5.symm

theorem claim_ok (s : Wds) (hs : Good s) (e : Expr) (k d : Int) (h : At s.all k e.tree.words) :
    Gives (· = e.isClaim) (Prog.source.is_claim s k d) := (claim_gives _ s hs).1 e k d h
