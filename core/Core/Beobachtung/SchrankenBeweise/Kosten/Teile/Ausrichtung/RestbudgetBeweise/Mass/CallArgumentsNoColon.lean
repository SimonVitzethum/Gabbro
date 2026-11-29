/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/CallArgumentsNoColon.lean
  Subject:   Emitted direct-call instructions carry source-shaped static argument
             types; the async machinery emits no direct call.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.SourceTypesNoColon
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.RufeHerkunft

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Every direct call in a code list has source-shaped static argument types. -/
def RufeSauber (code : List Befehl) : Prop :=
  ∀ name args bind (i : Nat), code[i]? = some (Befehl.rufe name args bind) →
    ∀ ty ∈ args, KeinColonTy ty

theorem RufeSauber.nil (sites : List CallSite) : RufeSauber [] := by
  intro name args bind i lookup
  cases lookup

theorem RufeSauber.vonListe {code : List Befehl}
    (none : ∀ b ∈ code, ∀ name args bind, b ≠ Befehl.rufe name args bind) : RufeSauber code := by
  intro name args bind i lookup
  exact False.elim (none _ (List.mem_iff_getElem?.mpr ⟨i, lookup⟩) name args bind rfl)

theorem RufeSauber.einfach {b : Befehl}
    (none : ∀ name args bind, b ≠ Befehl.rufe name args bind) : RufeSauber [b] := by
  apply RufeSauber.vonListe
  intro x mem name args bind neq
  have hx : x = b := by simpa only [List.mem_singleton] using mem
  rw [hx] at neq
  exact none name args bind neq

theorem RufeSauber.append_iff {a b : List Befehl} :
    RufeSauber (a ++ b) ↔ RufeSauber a ∧ RufeSauber b := by
  constructor
  · intro h
    constructor
    · intro name args bind i lookup
      have within : i < a.length := (List.getElem?_eq_some_iff.mp lookup).1
      apply h name args bind i
      rwa [List.getElem?_append_left within]
    · intro name args bind i lookup
      apply h name args bind (a.length + i)
      rw [List.getElem?_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      exact lookup
  · rintro ⟨ha, hb⟩
    intro name args bind i lookup
    by_cases within : i < a.length
    · apply ha name args bind i
      rwa [List.getElem?_append_left within] at lookup
    · apply hb name args bind (i - a.length)
      rwa [List.getElem?_append_right (Nat.le_of_not_gt within)] at lookup

theorem RufeSauber.fragment_iff {a b : Fragment} :
    RufeSauber (a.anhaengen b).code ↔ RufeSauber a.code ∧ RufeSauber b.code := by
  simpa only [Fragment.anhaengen] using (RufeSauber.append_iff (a := a.code) (b := b.code))

theorem rufeSauber_of_ausQuelleLeer {code : List Befehl} (h : RufeAusQuelle code []) :
    RufeSauber code := by
  intro name args bind i lookup
  obtain ⟨site, mem, _, _⟩ := h name args bind i lookup
  cases mem

theorem ausdruckRufeSauber (slot : Nat) {scope : Scope} {type : Ty .value} (e : Expr scope type) :
    RufeSauber (expr slot e).code :=
  rufeSauber_of_ausQuelleLeer (ausdruck_keinRufe slot e [])

private theorem consScopeSourceTy {binding : Binding} {scope : Scope}
    (source : SourceTy binding.type) (rest : ScopeSourceTy scope) :
    ScopeSourceTy (binding :: scope) := by
  intro b member
  simp only [List.mem_cons] at member
  rcases member with equal | member
  · subst b
    exact source
  · exact rest b member

def OptionPayloadsSourceTy : List (Option (Ty .value)) → Prop
  | [] => True
  | none :: rest => OptionPayloadsSourceTy rest
  | some ty :: rest => SourceTy ty ∧ OptionPayloadsSourceTy rest

theorem variantLayoutSourceTy : ∀ {payloads : List (Option (Ty .value))},
    SourceTy (variantLayout payloads) → OptionPayloadsSourceTy payloads
  | [], _ => by simp only [OptionPayloadsSourceTy]
  | none :: rest, source => by
      simp only [variantLayout, SourceTy, Option.getD_none] at source
      simp only [OptionPayloadsSourceTy]
      exact variantLayoutSourceTy source.2
  | some ty :: rest, source => by
      simp only [variantLayout, SourceTy, Option.getD_some] at source
      simp only [OptionPayloadsSourceTy]
      exact ⟨source.1, variantLayoutSourceTy source.2⟩

/-- The static argument types of one source call are source-shaped. -/
theorem callArgumentsSourceTy {scope : Scope} (call : DirectCall scope)
    (clean : ScopeSourceTy scope) : ∀ ty ∈ call.args.map Sigma.fst, SourceTy ty := by
  intro ty member
  obtain ⟨arg, mem, equal⟩ := List.mem_map.mp member
  subst ty
  rcases arg with ⟨argType, expression⟩
  exact exprSourceTy clean expression

theorem callCodeRufeSauber {scope : Scope} (call : DirectCall scope)
    (bind : Option (Ty .value)) (clean : ScopeSourceTy scope) :
    RufeSauber (callCode call bind).code := by
  rw [callCode, RufeSauber.fragment_iff]
  constructor
  · exact rufeSauber_of_ausQuelleLeer (args_keinRufe 0 call.args [])
  · intro name args bind' i lookup
    cases i with
    | zero =>
        have equal : callInstruction call bind = Befehl.rufe name args bind' := Option.some.inj lookup
        simp only [callInstruction] at equal
        cases equal
        intro ty member
        exact SourceTy.keinColon (callArgumentsSourceTy call clean ty member)
    | succ i => cases lookup


end Gabbro.Core.Beobachtung
