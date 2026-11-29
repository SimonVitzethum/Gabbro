/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SprungzielGutSegmente.lean
  Subject:   A forward control jump whose target is preceded by a command that
             no expression emits preserves safe jump targets. This covers the
             conditional, loop-exit, variant-dispatch, narrow and call edges.
             No definition, model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SprungzielGutBasis
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem append_last {α : Type} (a : List α) (b : α) : (a ++ [b])[a.length]? = some b := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

theorem bracedBlock_letzte (tree : BracedBlock result before) :
    ∃ prev, (bracedBlock tree).code[(bracedBlock tree).code.length - 1]? = some prev ∧
      IstAnweisungsbefehl prev = true := by
  cases tree with
  | braces body =>
      simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_singleton, Nat.add_sub_cancel_right]
      refine ⟨Befehl.blockEnde _, append_last (block body).code _, ?_⟩
      simp only [IstAnweisungsbefehl, IstAusdrucksbefehl, Bool.not_false, Bool.not_true]

private theorem ausdruck_code_positiv : ∀ (S : Scope) (τ : Ty .value) (e : Expr S τ) (slot : Nat),
    0 < (expr slot e).code.length := by
  intro S τ e
  refine @Expr.rec S
    (fun _ t => ∀ slot : Nat, 0 < (expr slot t).code.length)
    (fun _ _ => ∀ slot : Nat, True)
    (fun _ _ _ => ∀ slot : Nat, True)
    (fun _ _ => ∀ slot : Nat, True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    τ e
  all_goals
    try intros
    try simp only [expr, itemCode, labeledCode, caseCode, Fragment.anhaengen,
      Fragment.einzel, Fragment.leer, List.length_append, List.length_cons,
      List.length_nil]
    try omega

private theorem gut_ausdruck (slot : Nat) (tree : Expr scope type) :
    schnittZielGut (expr slot tree).code := by
  apply schnittZielGut.vonEndetAnGrenze
  · intro i b lookup t ht
    obtain ⟨before, after, S, τ, e, slot', layout, eq⟩ :=
      expr_endetAnGrenze slot tree i b lookup t ht
    rw [eq]
    have hlen := ausdruck_code_positiv S τ e slot'
    omega
  · exact expr_endetAnGrenze slot tree

theorem schnittZielGut.sprungVor {pre post : List Befehl} {b : Befehl} {d : Nat}
    (hpreB : schnittZieleBeschraenkt pre) (hpre : schnittZielGut pre)
    (hpostB : schnittZieleBeschraenkt post) (hpost : schnittZielGut post)
    (hz : ∀ i, schnittSprungZiele b i = [i + d]) (hd : 2 ≤ d)
    (hprev : ∃ prev, post[d - 2]? = some prev ∧ IstAnweisungsbefehl prev = true) :
    schnittZielGut (pre ++ [b] ++ post) := by
  constructor
  · intro i cmd lookup t ht
    by_cases hL : i < pre.length
    · have inA : pre[i]? = some cmd := by
        have lookup' : (pre ++ ([b] ++ post))[i]? = some cmd := by
          simpa only [List.append_assoc] using lookup
        exact (List.getElem?_append_left hL).symm.trans lookup'
      exact hpre.1 i cmd inA t ht
    · have hLi : pre.length ≤ i := Nat.le_of_not_gt hL
      by_cases hB : i = pre.length
      · subst i
        have eq : b = cmd := Option.some.inj (by simpa using lookup)
        subst cmd
        rw [hz] at ht
        have : t = pre.length + d := by simpa using ht
        subst t
        omega
      · have hRi : pre.length + 1 ≤ i := by omega
        let j := i - (pre.length + 1)
        have inPost : post[j]? = some cmd := by
          rw [List.getElem?_append_right (by simpa only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero] using hRi)] at lookup
          simpa only [j, List.length_append, List.length_cons, List.length_nil, Nat.add_zero] using lookup
        have hback := (hpostB j cmd inPost).2
        have iEq : i = pre.length + 1 + j := by omega
        have hge : pre.length + 1 ≤ t := by
          have := schnittSprungZiele_ge hback (iEq ▸ ht)
          omega
        have ht0 : t - (pre.length + 1) ∈ schnittSprungZiele cmd j := by
          apply schnittSprungZiele_verschoben_zurueck hback
          rw [Nat.add_sub_of_le hge]
          exact iEq ▸ ht
        have hpos0 := hpost.1 j cmd inPost (t - (pre.length + 1)) ht0
        omega
  · intro i cmd lookup t ht
    by_cases hL : i < pre.length
    · have inA : pre[i]? = some cmd := by
        have lookup' : (pre ++ ([b] ++ post))[i]? = some cmd := by
          simpa only [List.append_assoc] using lookup
        exact (List.getElem?_append_left hL).symm.trans lookup' 
      have hle : t ≤ pre.length := (hpreB i cmd inA).1 t ht
      rcases hpre.2 i cmd inA t ht with hspan | hstmt
      · rcases hspan with ⟨before, after, S, τ, e, slot, layout, eq⟩
        exact Or.inl ⟨before, after ++ [b] ++ post, S, τ, e, slot, by
          rw [layout]
          simp only [List.append_assoc], eq⟩
      · rcases hstmt with rfl | ⟨prev, atPrev, istAn⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨prev, by
            simpa only [List.append_assoc] using
              ((List.getElem?_append_left (by omega : t - 1 < pre.length)).trans atPrev),
            istAn⟩)
    · have hLi : pre.length ≤ i := Nat.le_of_not_gt hL
      by_cases hB : i = pre.length
      · subst i
        have eq : b = cmd := Option.some.inj (by simpa using lookup)
        subst cmd
        rw [hz] at ht
        have teq : t = pre.length + d := by simpa using ht
        subst t
        obtain ⟨prev, atPost, istAn⟩ := hprev
        exact Or.inr (Or.inr ⟨prev, by
          rw [List.getElem?_append_right (by
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
            omega : (pre ++ [b]).length ≤ pre.length + d - 1)]
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
          have heq : pre.length + d - 1 - (pre.length + 1) = d - 2 := by omega
          rw [heq]
          exact atPost, istAn⟩)
      · have hRi : pre.length + 1 ≤ i := by omega
        let j := i - (pre.length + 1)
        have inPost : post[j]? = some cmd := by
          rw [List.getElem?_append_right (by simpa only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero] using hRi)] at lookup
          simpa only [j, List.length_append, List.length_cons, List.length_nil, Nat.add_zero] using lookup
        have hback := (hpostB j cmd inPost).2
        have iEq : i = pre.length + 1 + j := by omega
        have hge : pre.length + 1 ≤ t := by
          have := schnittSprungZiele_ge hback (iEq ▸ ht)
          omega
        have ht0 : t - (pre.length + 1) ∈ schnittSprungZiele cmd j := by
          apply schnittSprungZiele_verschoben_zurueck hback
          rw [Nat.add_sub_of_le hge]
          exact iEq ▸ ht
        rcases hpost.2 j cmd inPost (t - (pre.length + 1)) ht0 with hspan | hstmt
        · rcases hspan with ⟨before, after, S, τ, e, slot, layout, eq⟩
          exact Or.inl ⟨pre ++ [b] ++ before, after, S, τ, e, slot, by
            rw [layout]
            simp only [List.append_assoc], by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega⟩
        · have hpos0 := hpost.1 j cmd inPost (t - (pre.length + 1)) ht0
          rcases hstmt with hzero | ⟨prev, atPrev, istAn⟩
          · omega
          · exact Or.inr (Or.inr ⟨prev, by
              rw [List.getElem?_append_right (by
                simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
                omega : (pre ++ [b]).length ≤ t - 1)]
              simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
              have heq : t - 1 - (pre.length + 1) = (t - (pre.length + 1)) - 1 := by omega
              rw [heq]
              exact atPrev, istAn⟩)

end Gabbro.Core.Ast.InternalState
