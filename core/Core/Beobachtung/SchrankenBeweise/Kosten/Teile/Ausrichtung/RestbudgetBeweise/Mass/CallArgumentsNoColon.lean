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
        simp only [List.getElem?_cons_zero] at lookup
        have equal : callInstruction call bind = Befehl.rufe name args bind' := Option.some.inj lookup
        simp only [callInstruction] at equal
        cases equal
        intro ty member
        exact SourceTy.keinColon (callArgumentsSourceTy call clean ty member)
    | succ i => simp at lookup

private theorem tupleBindingsSourceTyAux : ∀ (names : List (Option Identifier))
    (types : List (Ty .value)), (∀ ty ∈ types, SourceTy ty) →
    ∀ b ∈ ((names.zip types).filterMap fun (name, ty) =>
        name.map fun id => ⟨id, ty, false, false, false⟩), SourceTy b.type
  | [], _, _, b, mem => by cases mem
  | _, [], _, b, mem => by simp only [List.zip_nil_right, List.filterMap_nil] at mem; cases mem
  | some name :: names, ty :: types, clean, b, mem => by
      simp only [List.zip_cons_cons, List.filterMap_cons, Option.map_some] at mem
      rcases mem with equal | mem
      · subst b
        exact clean ty (List.mem_cons_self : ty ∈ ty :: types)
      · exact tupleBindingsSourceTyAux names types
          (by intro t m; exact clean t (List.mem_cons_of_mem ty m)) b mem
  | none :: names, ty :: types, clean, b, mem => by
      simp only [List.zip_cons_cons, List.filterMap_cons, Option.map_none] at mem
      exact tupleBindingsSourceTyAux names types
        (by intro t m; exact clean t (List.mem_cons_of_mem ty m)) b mem

private theorem stmtSauber_keinRufe {result before after} (tree : Stmt result before after)
    (afterClean : ScopeSourceTy before → ScopeSourceTy after)
    (emptySites : tree.callSites = []) (clean : ScopeSourceTy before) :
    ScopeSourceTy after ∧ RufeSauber (stmt tree).code := by
  refine ⟨afterClean clean, ?_⟩
  have provenance : RufeAusQuelle (stmt tree).code [] := by
    rw [← emptySites]
    exact stmt_rufe_herkunft tree
  exact rufeSauber_of_ausQuelleLeer provenance

private theorem regionInitializerSourceTy (initializer : RegionInitializer) :
    SourceTy initializer.type := by
  cases initializer with
  | address => simp only [RegionInitializer.type, SourceTy]
  | view written valid => simpa only [RegionInitializer.type, SourceTy] using writtenTypeSourceTy written

private theorem singleRufeSauber (b : Befehl)
    (none : ∀ name args bind, b ≠ Befehl.rufe name args bind) : RufeSauber [b] :=
  RufeSauber.einfach none

mutual

theorem stmtSauber {result before after} (tree : Stmt result before after)
    (clean : ScopeSourceTy before) : ScopeSourceTy after ∧ RufeSauber (stmt tree).code :=
  match tree with
  | .letValue name _ value =>
      stmtSauber_keinRufe tree
        (by
          intro tailClean b member
          simp only [List.mem_cons] at member
          rcases member with equal | member
          · subst b
            exact exprSourceTy clean value
          · exact tailClean b member)
        rfl clean
  | .assignVar ref _ _ value _ =>
      stmtSauber_keinRufe tree (fun tailClean => tailClean) rfl clean
  | .ret _ value _ =>
      stmtSauber_keinRufe tree (fun tailClean => tailClean) rfl clean
  | .retVoid _ =>
      stmtSauber_keinRufe tree (fun tailClean => tailClean) rfl clean
  | .letMutable _ _ written _ value _ =>
      stmtSauber_keinRufe tree
        (fun tailClean => consScopeSourceTy (writtenTypeSourceTy written) tailClean) rfl clean
  | .directCall call =>
      ⟨clean, by
        simpa only [stmt, Fragment.mitScope_code] using callCodeRufeSauber call none clean⟩
  | .bindDirect _ _ written _ call =>
      ⟨consScopeSourceTy (writtenTypeSourceTy written) clean, by
        simpa only [stmt, Fragment.mitScope_code] using
          callCodeRufeSauber call (some written.type) clean⟩
  | .ite condition yes no =>
      by
        have yesSource := bracedSauber yes clean
        have noSource := bracedSauber no clean
        refine ⟨clean, ?_⟩
        rw [stmt, Fragment.mitScope_code, RufeSauber.fragment_iff]
        constructor
        · rw [RufeSauber.fragment_iff]
          constructor
          · rw [RufeSauber.fragment_iff]
            constructor
            · rw [RufeSauber.fragment_iff]
              exact ⟨ausdruckRufeSauber 0 condition,
                singleRufeSauber _ (by intro n a b h; cases h)⟩
            · exact yesSource
          · exact singleRufeSauber _ (by intro n a b h; cases h)
        · exact noSource
  | .whileBounded condition bound _ _ _ body =>
      by
        have bodySource := bracedSauber body clean
        refine ⟨clean, ?_⟩
        rw [stmt, Fragment.mitScope_code, RufeSauber.fragment_iff]
        constructor
        · rw [RufeSauber.fragment_iff]
          constructor
          · rw [RufeSauber.fragment_iff]
            constructor
            · rw [RufeSauber.fragment_iff]
              constructor
              · rw [RufeSauber.fragment_iff]
                constructor
                · exact ausdruckRufeSauber 0 bound
                · exact singleRufeSauber _ (by intro n a b h; cases h)
              · exact ausdruckRufeSauber 0 condition
            · exact singleRufeSauber _ (by intro n a b h; cases h)
          · exact bodySource
        · exact singleRufeSauber _ (by intro n a b h; cases h)
  | .forRange name _ lo hi _ _ body =>
      by
        have loopClean : ScopeSourceTy (rangeBinding name lo hi :: []) := by
          intro b member
          simp only [rangeBinding, List.mem_singleton] at member
          subst b
          simp only [Binding.mk, SourceTy]
        have bodyScope : ScopeSourceTy (rangeBinding name lo hi :: before) :=
          consScopeSourceTy (by simp only [rangeBinding, SourceTy]) clean
        have bodySource := bracedSauber body bodyScope
        refine ⟨clean, ?_⟩
        rw [stmt, Fragment.mitScope_code, RufeSauber.fragment_iff]
        constructor
        · rw [RufeSauber.fragment_iff]
          constructor
          · rw [RufeSauber.fragment_iff]
            constructor
            · rw [RufeSauber.fragment_iff]
              constructor
              · rw [RufeSauber.fragment_iff]
                constructor
                · rw [RufeSauber.fragment_iff]
                  exact ⟨ausdruckRufeSauber 0 lo, ausdruckRufeSauber 1 hi⟩
                · exact singleRufeSauber _ (by intro n a b h; cases h)
              · exact singleRufeSauber _ (by intro n a b h; cases h)
            · exact bodySource
          · exact singleRufeSauber _ (by intro n a b h; cases h)
        · exact singleRufeSauber _ (by intro n a b h; cases h)
  | .tupleBind (first := first) (second := second) (types := types) pattern annotation checked value =>
      stmtSauber_keinRufe tree
        (by
          intro tailClean b member
          rw [ScopeSourceTy, List.mem_append] at member
          rcases member with member | member
          · rw [TuplePattern.bindings, List.mem_reverse] at member
            exact tupleBindingsSourceTyAux pattern.names (first :: second :: types)
              (by
                intro ty mem
                exact tupleListSourceTy (exprSourceTy tailClean value) ty mem)
              b member
          · exact tailClean b member)
        rfl clean
  | .assignField _ _ _ _ _ _ value _ =>
      stmtSauber_keinRufe tree (fun tailClean => tailClean) rfl clean
  | .letMutableValue _ _ value =>
      stmtSauber_keinRufe tree
        (fun tailClean => consScopeSourceTy (exprSourceTy tailClean value) tailClean) rfl clean
  | .variantMatch value arms =>
      by
        have valueSource := exprSourceTy clean value
        simp only [variantValueType, SourceTy] at valueSource
        have payloadsClean := variantLayoutSourceTy valueSource.2
        have armsSource := armsSauber arms clean payloadsClean
        refine ⟨clean, ?_⟩
        rw [stmt, Fragment.mitScope_code, RufeSauber.fragment_iff]
        constructor
        · rw [RufeSauber.fragment_iff]
          exact ⟨ausdruckRufeSauber 0 value, singleRufeSauber _ (by intro n a b h; cases h)⟩
        · exact armsSource
  | .letOption _ _ _ _ _ _ value =>
      stmtSauber_keinRufe tree
        (fun tailClean => consScopeSourceTy (by simp only [indexOptionType, SourceTy]) tailClean)
        rfl clean
  | .retOption _ value =>
      stmtSauber_keinRufe tree (fun tailClean => tailClean) rfl clean
  | .letRegion _ _ _ _ _ _ initializer =>
      stmtSauber_keinRufe tree
        (fun tailClean => consScopeSourceTy (regionInitializerSourceTy initializer) tailClean)
        rfl clean
  | .forever _ body =>
      by
        have bodySource := bracedSauber body clean
        refine ⟨clean, ?_⟩
        rw [stmt, Fragment.mitScope_code, RufeSauber.fragment_iff]
        exact ⟨bodySource, singleRufeSauber _ (by intro n a b h; cases h)⟩
  | .access form =>
      stmtSauber_keinRufe tree (fun tailClean => tailClean) rfl clean
  | .emit _ _ _ =>
      stmtSauber_keinRufe tree (fun tailClean => tailClean) rfl clean
  | .release _ _ _ _ _ =>
      stmtSauber_keinRufe tree (fun tailClean => tailClean) rfl clean
  | .narrowElse _ _ _ _ _ _ _ failure =>
      stmtSauber_keinRufe tree
        (fun tailClean => consScopeSourceTy (by simp only [narrowBinding, SourceTy]) tailClean)
        rfl clean

theorem blockSauber {result before after} (tree : Block result before after)
    (clean : ScopeSourceTy before) : ScopeSourceTy after ∧ RufeSauber (block tree).code :=
  match tree with
  | .done => ⟨clean, RufeSauber.nil []⟩
  | .step first rest =>
      let firstResult := stmtSauber first clean
      let restResult := blockSauber rest firstResult.1
      ⟨restResult.1, by
        rw [block, RufeSauber.fragment_iff]
        exact ⟨firstResult.2, restResult.2⟩⟩

theorem bracedSauber {result before} (tree : BracedBlock result before)
    (clean : ScopeSourceTy before) : RufeSauber (bracedBlock tree).code := by
  cases tree with
  | braces body =>
      have bodyResult := blockSauber body clean
      rw [bracedBlock, RufeSauber.fragment_iff]
      exact ⟨bodyResult.2, singleRufeSauber _ (by intro n a b h; cases h)⟩

theorem armsSauber {result scope allowed labels payloads}
    (tree : VariantArms result scope allowed labels payloads)
    (clean : ScopeSourceTy scope) (payloadsClean : OptionPayloadsSourceTy payloads) :
    RufeSauber (variantArms tree).body.code :=
  match tree with
  | .done =>
      by simp only [variantArms, MatchCode.prepend, Fragment.leer_code]; exact RufeSauber.nil []
  | .nullary _ _ body rest =>
      by
        have bodySource := bracedSauber body clean
        have restSource := armsSauber rest clean payloadsClean
        simp only [variantArms, MatchCode.prepend, Fragment.anhaengen_code, Fragment.mitScope_code]
        rw [RufeSauber.append_iff]
        constructor
        · rw [RufeSauber.append_iff]
          exact ⟨bodySource, singleRufeSauber _ (by intro n a b h; cases h)⟩
        · exact restSource
  | .payload _ binder _ body rest =>
      by
        have binderClean : ScopeSourceTy (payloadBinding binder _ :: scope) :=
          consScopeSourceTy payloadsClean.1 clean
        have bodySource := bracedSauber body binderClean
        have restSource := armsSauber rest clean payloadsClean.2
        simp only [variantArms, MatchCode.prepend, Fragment.anhaengen_code, Fragment.einzel_code,
          Fragment.mitScope_code]
        rw [RufeSauber.append_iff]
        constructor
        · rw [RufeSauber.append_iff]
          constructor
          · rw [RufeSauber.append_iff]
            exact ⟨bodySource, singleRufeSauber _ (by intro n a b h; cases h)⟩
          · exact singleRufeSauber _ (by intro n a b h; cases h)
        · exact restSource
  | .wildcard body _ _ =>
      by
        rw [variantArms]
        exact bracedSauber body clean
termination_by structural tree
end

end Gabbro.Core.Beobachtung
