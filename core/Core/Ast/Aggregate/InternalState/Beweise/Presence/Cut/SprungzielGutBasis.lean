/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SprungzielGutBasis.lean
  Subject:   Composition of safe jump targets: a target is either the end of an
             expression span or sits right after a command no expression emits.
             Targets of emitted code are positive, which makes the property
             stable under append. No definition, model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.Anweisungsbefehl
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SprungzielBeschraenktProgramm
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- A safe target: it is positive, and it is either the end of an expression span
    or the position right after a command that no expression emits. -/
def schnittZielGut (code : List Befehl) : Prop :=
  (∀ i b, code[i]? = some b → ∀ t ∈ schnittSprungZiele b i, 0 < t) ∧
  (∀ i b, code[i]? = some b → ∀ t ∈ schnittSprungZiele b i,
    (∃ (before after : List Befehl) (S : Scope) (τ : Ty .value) (e : Expr S τ) (slot : Nat),
      code = before ++ (expr slot e).code ++ after ∧ t = before.length + (expr slot e).code.length) ∨
    (t = 0 ∨ ∃ prev, code[t - 1]? = some prev ∧ IstAnweisungsbefehl prev = true))

theorem schnittZielGut.nil : schnittZielGut [] := by
  unfold schnittZielGut
  constructor <;> intro i b lookup <;>
    simp only [List.getElem?_nil, reduceCtorEq] at lookup

theorem schnittZielGut.ohneZiel (b : Befehl) (h : schnittSprungZiele b 0 = []) :
    schnittZielGut [b] := by
  unfold schnittZielGut
  constructor
  · intro i cmd lookup t ht
    cases i with
    | zero =>
        have eq : b = cmd := Option.some.inj (by simpa using lookup)
        subst cmd
        rw [h] at ht
        cases ht
    | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil,
        reduceCtorEq] at lookup
  · intro i cmd lookup t ht
    cases i with
    | zero =>
        have eq : b = cmd := Option.some.inj (by simpa using lookup)
        subst cmd
        rw [h] at ht
        cases ht
    | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil,
        reduceCtorEq] at lookup

theorem schnittZielGut.append {a b : List Befehl}
    (haB : schnittZieleBeschraenkt a) (ha : schnittZielGut a)
    (hbB : schnittZieleBeschraenkt b) (hb : schnittZielGut b) :
    schnittZielGut (a ++ b) := by
  unfold schnittZielGut
  constructor
  · intro i cmd lookup t ht
    by_cases inside : i < a.length
    · exact ha.1 i cmd ((List.getElem?_append_left inside).symm.trans lookup) t ht
    · have inB : b[i - a.length]? = some cmd := by
        rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at lookup
        exact lookup
      have hback := (hbB (i - a.length) cmd inB).2
      have iEq : i = a.length + (i - a.length) := by omega
      have ht0 : t - a.length ∈ schnittSprungZiele cmd (i - a.length) := by
        apply schnittSprungZiele_verschoben_zurueck hback
        have hge : a.length ≤ t := by
          have := schnittSprungZiele_ge hback (iEq ▸ ht)
          omega
        rw [Nat.add_sub_of_le hge]
        exact iEq ▸ ht
      have hpos := hb.1 (i - a.length) cmd inB (t - a.length) ht0
      omega
  · intro i cmd lookup t ht
    by_cases inside : i < a.length
    · have inA : a[i]? = some cmd := (List.getElem?_append_left inside).symm.trans lookup
      have hle : t ≤ a.length := (haB i cmd inA).1 t ht
      have hpos := ha.1 i cmd inA t ht
      rcases ha.2 i cmd inA t ht with hspan | hstmt
      · rcases hspan with ⟨before, after, S, τ, e, slot, layout, eq⟩
        exact Or.inl ⟨before, after ++ b, S, τ, e, slot, by
          rw [layout]
          simp only [List.append_assoc], eq⟩
      · rcases hstmt with rfl | ⟨prev, atPrev, istAn⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨prev, by
            rw [List.getElem?_append_left (by omega : t - 1 < a.length)]
            exact atPrev, istAn⟩)
    · have inB : b[i - a.length]? = some cmd := by
        rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at lookup
        exact lookup
      have hback := (hbB (i - a.length) cmd inB).2
      have iEq : i = a.length + (i - a.length) := by omega
      have hge : a.length ≤ t := by
        have := schnittSprungZiele_ge hback (iEq ▸ ht)
        omega
      have ht0 : t - a.length ∈ schnittSprungZiele cmd (i - a.length) := by
        apply schnittSprungZiele_verschoben_zurueck hback
        rw [Nat.add_sub_of_le hge]
        exact iEq ▸ ht
      have hpos0 := hb.1 (i - a.length) cmd inB (t - a.length) ht0
      have hpos : 0 < t := by omega
      rcases hb.2 (i - a.length) cmd inB (t - a.length) ht0 with hspan | hstmt
      · rcases hspan with ⟨before, after, S, τ, e, slot, layout, eq⟩
        exact Or.inl ⟨a ++ before, after, S, τ, e, slot, by
          rw [layout]
          simp only [List.append_assoc], by
            simp only [List.length_append]
            omega⟩
      · rcases hstmt with hzero | ⟨prev, atPrev, istAn⟩
        · have hpos := hb.1 (i - a.length) cmd inB (t - a.length) ht0
          omega
        · exact Or.inr (Or.inr ⟨prev, by
            rw [List.getElem?_append_right (by omega : a.length ≤ t - 1)]
            have heq : t - 1 - a.length = (t - a.length) - 1 := by omega
            rw [heq]
            exact atPrev, istAn⟩)

theorem schnittZielGut.vonEndetAnGrenze {code : List Befehl}
    (pos : ∀ i b, code[i]? = some b → ∀ t ∈ schnittSprungZiele b i, 0 < t)
    (grenze : schnittEndetAnGrenze code) : schnittZielGut code := by
  unfold schnittZielGut
  constructor
  · exact pos
  · intro i b lookup t ht
    exact Or.inl (grenze i b lookup t ht)

end Gabbro.Core.Ast.InternalState
