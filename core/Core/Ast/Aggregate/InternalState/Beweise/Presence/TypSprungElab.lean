/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypSprungElab.lean
  Subject:   Jump-target scopes of elaborated code: scope-free expression fragments,
             the expected end scope, and the composition of static target facts
             over statements, blocks, declarations and the whole program.
             No definition, model statement or pinned statement is changed here.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypSprungBasis
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.FunktionsAdresse
public import Core.Ast.Program.Control
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The fallback a fragment expects at its own end. A jump whose target is the
    fragment's last position must read that fallback at its source. -/
def typSprungRand (p : Fragment) (exit : Option Scope) : Prop :=
  ∀ i b, p.code[i]? = some b → ∀ ziel ∈ typSprungZiele b i,
    ziel = p.code.length → (p.quellScopeAt i).or exit = exit

/-- A scope-free fragment's jumps read the same fallback everywhere. -/
theorem typSprungOKBei_nil {p : Fragment} (hp : p.quellScopes = []) (exit : Option Scope) :
    typSprungOKBei p exit := by
  intro i b hmem ziel hz
  simp only [Fragment.quellScopeAt, hp, List.find?_nil, Option.map_none, Option.none_or]

theorem typSprungRand_nil {p : Fragment} (hp : p.quellScopes = []) (exit : Option Scope) :
    typSprungRand p exit := by
  intro i b hmem ziel hz hzEnd
  simp only [Fragment.quellScopeAt, hp, List.find?_nil, Option.map_none, Option.none_or]

theorem scopesBounded_nil {p : Fragment} (hp : p.quellScopes = []) : ScopesBounded p := by
  intro row member
  rw [hp] at member
  cases member

/-- Wrapping transfers the expected end scope: the outer span can only hide the
    fallback, never replace a scope that is already present. -/
theorem typSprungRand_mitScope {p : Fragment} {scope : Scope}
    (hp : typSprungRand p (some scope)) (haint : typSprungIntern p)
    (hpBounded : ScopesBounded p) :
    typSprungRand (p.mitScope scope) (some scope) := by
  intro i cmd hmem ziel hz hzEnd
  simp only [Fragment.mitScope_code] at hmem
  have hiLt : i < p.code.length := (List.getElem?_eq_some_iff.mp hmem).1
  have hzBound := (haint i cmd hmem).1 ziel hz
  have hzLt : ziel < p.code.length := by omega
  rw [quellScopeAt_mitScope hiLt]
  have hzEqLen : ziel = p.code.length := by
    simpa only [Fragment.mitScope_code] using hzEnd
  have hpEnd := hp i cmd hmem ziel hz hzEqLen
  cases hqi : p.quellScopeAt i with
  | none => simpa only [hqi, Option.none_or] using hpEnd
  | some S =>
      simp only [hqi, Option.some_or] at hpEnd
      subst S
      simp only [Option.some_or]

end Gabbro.Core.Ast.InternalState
