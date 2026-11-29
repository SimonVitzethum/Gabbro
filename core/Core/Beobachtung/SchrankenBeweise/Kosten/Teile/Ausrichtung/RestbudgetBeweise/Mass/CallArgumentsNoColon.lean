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

private theorem tupleBindingsSourceTyAux : ∀ (names : List (Option Identifier))
    (types : List (Ty .value)), (∀ ty ∈ types, SourceTy ty) →
    ∀ b : Binding, b ∈ ((names.zip types).filterMap fun (name, ty) =>
        name.map fun id => (⟨id, ty, false, false, false⟩ : Binding)) → SourceTy b.type := by
  intro names types clean b member
  rw [List.mem_filterMap] at member
  obtain ⟨pair, pairMem, mapped⟩ := member
  rcases pair with ⟨name, ty⟩
  have tyMem : ty ∈ types := by
    induction names generalizing types with
    | nil => simp only [List.zip] at pairMem; cases pairMem
    | cons n ns ih =>
        cases types with
        | nil => simp only [List.zip] at pairMem; cases pairMem
        | cons t ts =>
            simp only [List.zip_cons_cons, List.mem_cons] at pairMem
            rcases pairMem with equal | mem
            · have eqTy : ty = t := (Prod.mk.inj equal).2
              subst ty
              exact List.mem_cons_self
            · exact ih ts mem
  cases name with
  | none => simp only [Option.map_none] at mapped; cases mapped
  | some id =>
      simp only [Option.map_some, Option.some.injEq] at mapped
      subst b
      exact clean ty tyMem

private theorem stmtSauber_keinRufe {result before after} (tree : Stmt result before after)
    (afterClean : ScopeSourceTy before → ScopeSourceTy after)
    (emptySites : tree.callSites = []) (clean : ScopeSourceTy before) :
    ScopeSourceTy after ∧ RufeSauber (stmt tree).code := by
  refine ⟨afterClean clean, ?_⟩
  have provenance : RufeAusQuelle (stmt tree).code [] := by
    rw [← emptySites]
    exact stmt_rufe_herkunft tree
  exact rufeSauber_of_ausQuelleLeer provenance

private theorem indexOptionTypeSourceTy (count : Nat) : SourceTy (indexOptionType count) := by
  simp only [indexOptionType, SourceTy]
  constructor
  · intro suffix same
    cases same
  · simp only [variantLayout, indexType, SourceTy, Option.getD_some, Option.getD_none]
    exact ⟨trivial, trivial, trivial⟩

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
    (clean : ScopeSourceTy before) : ScopeSourceTy after ∧ RufeSauber (stmt tree).code := by
  cases tree with
  | letValue name ordinary value =>
      exact stmtSauber_keinRufe (Stmt.letValue name ordinary value)
        (by
          intro tailClean b member
          simp only [List.mem_cons] at member
          rcases member with equal | member
          · subst b
            exact exprSourceTy clean value
          · exact tailClean b member)
        rfl clean
  | assignVar ref visible writable value fits =>
      exact stmtSauber_keinRufe (Stmt.assignVar ref visible writable value fits)
        (fun tailClean => tailClean) rfl clean
  | ret declared value fits =>
      exact stmtSauber_keinRufe (Stmt.ret declared value fits) (fun tailClean => tailClean) rfl clean
  | retVoid declared =>
      exact stmtSauber_keinRufe (Stmt.retVoid declared) (fun tailClean => tailClean) rfl clean
  | letMutable name ordinary written valid value fits =>
      exact stmtSauber_keinRufe (Stmt.letMutable name ordinary written valid value fits)
        (fun tailClean => consScopeSourceTy (writtenTypeSourceTy written) tailClean) rfl clean
  | directCall call =>
      refine ⟨clean, ?_⟩
      simpa only [stmt, Fragment.mitScope_code] using callCodeRufeSauber call none clean
  | bindDirect name ordinary written valid call =>
      refine ⟨consScopeSourceTy (writtenTypeSourceTy written) clean, ?_⟩
      simpa only [stmt, Fragment.mitScope_code] using
        callCodeRufeSauber call (some written.type) clean
  | ite condition yes no =>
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
  | whileBounded condition bound staticBound nonnegative handler body =>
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
  | forRange name ordinary lo hi staticBounds overflow body =>
      have bodyScope := consScopeSourceTy (by simp only [rangeBinding, SourceTy]) clean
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
  | tupleBind pattern annotation checked value =>
      exact stmtSauber_keinRufe (Stmt.tupleBind pattern annotation checked value)
        (by
          intro tailClean b member
          rw [List.mem_append] at member
          rcases member with member | member
          · rw [TuplePattern.bindings, List.mem_reverse] at member
            exact tupleBindingsSourceTyAux pattern.names _
              (by
                intro ty mem
                exact tupleListSourceTy (exprSourceTy tailClean value) ty mem)
              b member
          · exact tailClean b member)
        rfl clean
  | assignField ref visible writable field index written value fits =>
      exact stmtSauber_keinRufe
        (Stmt.assignField ref visible writable field index written value fits)
        (fun tailClean => tailClean) rfl clean
  | letMutableValue name ordinary value =>
      exact stmtSauber_keinRufe (Stmt.letMutableValue name ordinary value)
        (fun tailClean => consScopeSourceTy (exprSourceTy tailClean value) tailClean) rfl clean
  | variantMatch value arms =>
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
  | letOption mutable name ordinary carrier resolved value =>
      exact stmtSauber_keinRufe (Stmt.letOption mutable name ordinary carrier resolved value)
        (fun tailClean => consScopeSourceTy (indexOptionTypeSourceTy _) tailClean)
        rfl clean
  | retOption declared value =>
      exact stmtSauber_keinRufe (Stmt.retOption declared value)
        (fun tailClean => tailClean) rfl clean
  | letRegion name ordinary region visible receiverOrdinary initializer =>
      exact stmtSauber_keinRufe
        (Stmt.letRegion name ordinary region visible receiverOrdinary initializer)
        (fun tailClean => consScopeSourceTy (regionInitializerSourceTy initializer) tailClean)
        rfl clean
  | forever label body =>
      have bodySource := bracedSauber body clean
      refine ⟨clean, ?_⟩
      rw [stmt, Fragment.mitScope_code, RufeSauber.fragment_iff]
      exact ⟨bodySource, singleRufeSauber _ (by intro n a b h; cases h)⟩
  | access form =>
      exact stmtSauber_keinRufe (Stmt.access form) (fun tailClean => tailClean) rfl clean
  | emit channel value visible =>
      exact stmtSauber_keinRufe (Stmt.emit channel value visible)
        (fun tailClean => tailClean) rfl clean
  | release channel value visible projection domain =>
      exact stmtSauber_keinRufe (Stmt.release channel value visible projection domain)
        (fun tailClean => tailClean) rfl clean
  | narrowElse source visible publicSource lower upper ordered failure =>
      exact stmtSauber_keinRufe
        (Stmt.narrowElse source visible publicSource lower upper ordered failure)
        (fun tailClean => consScopeSourceTy (by simp only [narrowBinding, SourceTy]) tailClean)
        rfl clean

termination_by sizeOf tree
decreasing_by simp_wf

theorem blockSauber {result before after} (tree : Block result before after)
    (clean : ScopeSourceTy before) : ScopeSourceTy after ∧ RufeSauber (block tree).code := by
  cases tree with
  | done => exact ⟨clean, RufeSauber.nil []⟩
  | step first rest =>
      have firstResult := stmtSauber first clean
      have restResult := blockSauber rest firstResult.1
      refine ⟨restResult.1, ?_⟩
      rw [block, RufeSauber.fragment_iff]
      exact ⟨firstResult.2, restResult.2⟩

termination_by sizeOf tree
decreasing_by simp_wf

theorem bracedSauber {result before} (tree : BracedBlock result before)
    (clean : ScopeSourceTy before) : RufeSauber (bracedBlock tree).code := by
  cases tree with
  | braces body =>
      have bodyResult := blockSauber body clean
      rw [bracedBlock, RufeSauber.fragment_iff]
      exact ⟨bodyResult.2, singleRufeSauber _ (by intro n a b h; cases h)⟩

termination_by sizeOf tree
decreasing_by simp_wf

theorem armsSauber {result scope allowed labels payloads}
    (tree : VariantArms result scope allowed labels payloads)
    (clean : ScopeSourceTy scope) (payloadsClean : OptionPayloadsSourceTy payloads) :
    RufeSauber (variantArms tree).body.code := by
  cases tree with
  | done =>
      simp only [variantArms, MatchCode.prepend, Fragment.leer_code]
      exact RufeSauber.nil []
  | nullary label caseName body rest =>
      have bodySource := bracedSauber body clean
      have restSource := armsSauber rest clean payloadsClean
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen_code, Fragment.mitScope_code]
      rw [RufeSauber.append_iff]
      constructor
      · rw [RufeSauber.append_iff]
        exact ⟨bodySource, singleRufeSauber _ (by intro n a b h; cases h)⟩
      · exact restSource
  | payload label binder ordinary body rest =>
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
  | wildcard body nonempty shape =>
      rw [variantArms]
      exact bracedSauber body clean
termination_by sizeOf tree
decreasing_by simp_wf
end

end Gabbro.Core.Beobachtung
