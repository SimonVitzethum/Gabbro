/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/RufeHerkunft.lean
  Subject:   Every call instruction in emitted source code comes from a source
             call site, and the source call sites of an admitted unit name
             synchronous declarations.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.KeinGemessenKopf
public import Core.Ast.Declaration.UnitCalls

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Expression instructions never perform a direct call. -/
theorem Ausdruckscode.keinRufe {code : List Befehl} (h : Ausdruckscode code) :
    ∀ (i : Nat) (b : Befehl), code[i]? = some b →
      ∀ name args bind, b ≠ Befehl.rufe name args bind := by
  intro i b lookup name args bind hb
  have step := h i b lookup
  rcases step.2 (Rahmen.start []) with advances | stopped
  · have stopEq := congrArg Rahmen.stopp advances.2.2
    rw [hb, Befehl.auswerten, Rahmen.ruf, Id.run] at stopEq
    simp only [Funktion.finde, List.find?_nil, Rahmen.halt] at stopEq
    exact stopEq
  · have stopEq := congrArg Rahmen.stopp stopped
    rw [hb, Befehl.auswerten, Rahmen.ruf, Id.run] at stopEq
    simp only [Funktion.finde, List.find?_nil, Rahmen.halt] at stopEq

/-- Every direct-call instruction in a code list comes from one of the given
    source call sites, with the same callee name. -/
def RufeAusQuelle (code : List Befehl) (sites : List CallSite) : Prop :=
  ∀ name args bind i, code[i]? = some (Befehl.rufe name args bind) →
    ∃ site ∈ sites, site.call.name = name

private theorem RufeAusQuelle.mono {code} {sites sites' : List CallSite}
    (sub : ∀ site ∈ sites, site ∈ sites') (h : RufeAusQuelle code sites) :
    RufeAusQuelle code sites' := by
  intro name args bind i lookup
  obtain ⟨site, mem, eq⟩ := h name args bind i lookup
  exact ⟨site, sub site mem, eq⟩

private theorem RufeAusQuelle.nil (sites : List CallSite) : RufeAusQuelle [] sites := by
  intro name args bind i lookup
  cases lookup

private theorem RufeAusQuelle.append {a b : List Befehl} {sites : List CallSite}
    (ha : RufeAusQuelle a sites) (hb : RufeAusQuelle b sites) :
    RufeAusQuelle (a ++ b) sites := by
  intro name args bind i lookup
  by_cases within : i < a.length
  · rw [List.getElem?_append_left within] at lookup
    exact ha name args bind i lookup
  · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at lookup
    exact hb name args bind (i - a.length) lookup

private theorem RufeAusQuelle.single {b : Befehl} {sites : List CallSite}
    (none : ∀ name args bind, b ≠ Befehl.rufe name args bind) :
    RufeAusQuelle [b] sites := by
  intro name args bind i lookup
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero] at lookup
      exact False.elim (none name args bind (Option.some.inj lookup))
  | succ i => simp at lookup

private theorem RufeAusQuelle.vonListe {code : List Befehl} {sites : List CallSite}
    (none : ∀ b ∈ code, ∀ name args bind, b ≠ Befehl.rufe name args bind) :
    RufeAusQuelle code sites := by
  intro name args bind i lookup
  exact False.elim (none (Befehl.rufe name args bind)
    (List.mem_iff_getElem?.mpr ⟨i, lookup⟩) name args bind rfl)

private theorem RufeAusQuelle.fragment {a b : Fragment} {sites : List CallSite}
    (ha : RufeAusQuelle a.code sites) (hb : RufeAusQuelle b.code sites) :
    RufeAusQuelle (a.anhaengen b).code sites := by
  simpa only [Fragment.anhaengen] using RufeAusQuelle.append ha hb

private theorem ausdruck_keinRufe (slot : Nat) (e : Expr scope type) (sites : List CallSite) :
    RufeAusQuelle (expr slot e).code sites := by
  exact RufeAusQuelle.vonListe (fun b mem name args bind neq => by
    obtain ⟨i, lookup⟩ := List.mem_iff_getElem?.mp mem
    exact (Ausdruckscode.keinRufe (expr_ausdruckscode slot e) i b lookup
      name args bind) neq)

private theorem args_keinRufe (slot : Nat) (args : List (TypedExpr scope)) (sites : List CallSite) :
    RufeAusQuelle (argsCode slot args).code sites := by
  induction args generalizing slot with
  | nil => exact RufeAusQuelle.nil sites
  | cons arg args ih =>
      simpa only [argsCode] using RufeAusQuelle.fragment
        (ausdruck_keinRufe slot arg.2 sites) (ih (slot + 1))

private theorem option_keinRufe (slot : Nat) (value : OptionInitializer scope count)
    (sites : List CallSite) : RufeAusQuelle (optionCode slot value).code sites := by
  cases value with
  | absent =>
      simpa only [optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
        List.nil_append] using RufeAusQuelle.single
        (b := optionInstruction slot OptionInitializer.absent)
        (fun name args bind neq => by cases neq) (sites := sites)
  | present value fits =>
      simpa only [optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
        List.nil_append] using RufeAusQuelle.append (ausdruck_keinRufe slot value sites)
        (RufeAusQuelle.single (b := optionInstruction slot (OptionInitializer.present value fits))
          (fun name args bind neq => by cases neq) (sites := sites))

private theorem call_rufe_herkunft {before : Scope} (call : DirectCall before)
    (bind : Option (Ty .value)) (destination : CallDestination) :
    RufeAusQuelle (callCode call bind).code [⟨before, call, destination⟩] := by
  unfold RufeAusQuelle
  intro name args bind' i lookup
  simp only [callCode, Fragment.anhaengen, Fragment.einzel] at lookup
  by_cases within : i < (argsCode 0 call.args).code.length
  · rw [List.getElem?_append_left within] at lookup
    obtain ⟨site, mem, _⟩ := args_keinRufe 0 call.args [] name args bind' i lookup
    cases mem
  · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at lookup
    have eq : Befehl.rufe name args bind' = callInstruction call bind := Option.some.inj lookup
    simp only [callInstruction] at eq
    cases eq
    exact ⟨⟨before, call, destination⟩, List.mem_singleton, rfl⟩

private theorem access_keinRufe {before after} (form : Access before after) (sites : List CallSite) :
    RufeAusQuelle (accessCode form).code sites := by
  cases form <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    apply_rules [RufeAusQuelle.append, ausdruck_keinRufe, RufeAusQuelle.single]
  all_goals
    intro name args bind neq
    simpa using neq

private theorem narrow_keinRufe {result scope lo hi}
    (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) (sites : List CallSite) :
    RufeAusQuelle (narrowCode source lower upper failure).code sites := by
  change RufeAusQuelle ((narrowTest source.index lower upper
    (narrowFailureCode failure).code.length ++ (narrowFailureCode failure).code) ++
    [.bindeWert 2 (narrowBinding source lower upper).type false]) sites
  apply RufeAusQuelle.append
  · apply RufeAusQuelle.append
    · apply RufeAusQuelle.vonListe
      intro b mem
      have allNo : ∀ b ∈ narrowTest source.index lower upper
          (narrowFailureCode failure).code.length,
          ∀ name args bind, b ≠ Befehl.rufe name args bind := by
        apply narrowTest_all
        · intro n a bi h; cases h
        · cases lower <;> intro n a bi h <;> cases h
        · intro n a bi h; cases h
        · intro n a bi h; cases h
        · cases upper <;> intro n a bi h <;> cases h
        · intro n a bi h; cases h
        · intro n a bi h; cases h
        · intro n a bi h; cases h
      exact allNo b mem
    · cases failure with
      | void =>
          simpa only [narrowFailureCode, Fragment.einzel] using
            RufeAusQuelle.single (b := Befehl.rueckVoid)
              (fun name args bind neq => by cases neq) (sites := sites)
      | value expected payload _ =>
          simpa only [narrowFailureCode, Fragment.anhaengen, Fragment.einzel] using
            RufeAusQuelle.append (ausdruck_keinRufe 0 payload sites)
              (by apply RufeAusQuelle.single; intro name args bind neq; cases neq)
  · exact RufeAusQuelle.single (b := Befehl.bindeWert 2 (narrowBinding source lower upper).type false)
      (fun name args bind neq => by cases neq) (sites := sites)

mutual

private theorem stmt_rufe_herkunft {result before after}
    (tree : Stmt result before after) : RufeAusQuelle (stmt tree).code tree.callSites :=
  match tree with
  | .letValue name _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · exact ausdruck_keinRufe 0 value []
      · apply RufeAusQuelle.single
        intro name args bind neq
        cases neq
  | .assignVar ref _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · exact ausdruck_keinRufe 0 value []
      · apply RufeAusQuelle.single
        intro name args bind neq
        cases neq
  | .ret _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · exact ausdruck_keinRufe 0 value []
      · apply RufeAusQuelle.single
        intro name args bind neq
        cases neq
  | .ite condition yes no => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · apply RufeAusQuelle.append
        · apply RufeAusQuelle.append
          · apply RufeAusQuelle.append
            · exact ausdruck_keinRufe 0 condition (yes.callSites ++ no.callSites)
            · apply RufeAusQuelle.single
              intro name args bind neq
              cases neq
          · exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_left _ mem)
              (braced_rufe_herkunft yes)
        · apply RufeAusQuelle.single
          intro name args bind neq
          cases neq
      · apply RufeAusQuelle.append
        · apply RufeAusQuelle.single
          intro name args bind neq
          cases neq
        · exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_right _ mem)
            (braced_rufe_herkunft no)
  | .retVoid _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel, Stmt.callSites]
      exact RufeAusQuelle.nil []
  | .letMutable _ _ _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · exact ausdruck_keinRufe 0 value []
      · apply RufeAusQuelle.single
        intro name args bind neq
        cases neq
  | .directCall call => by
      simpa only [stmt, Fragment.mitScope_code, Stmt.callSites] using
        call_rufe_herkunft call none .discard
  | .bindDirect _ _ written _ call => by
      simpa only [stmt, Fragment.mitScope_code, Stmt.callSites] using
        call_rufe_herkunft call (some written.type) (.value written.type)
  | .whileBounded condition bound _ _ _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · apply RufeAusQuelle.append
        · apply RufeAusQuelle.append
          · exact ausdruck_keinRufe 0 bound body.callSites
          · apply RufeAusQuelle.single
            intro name args bind neq
            cases neq
        · apply RufeAusQuelle.append
          · exact ausdruck_keinRufe 0 condition body.callSites
          · apply RufeAusQuelle.single
            intro name args bind neq
            cases neq
      · apply RufeAusQuelle.append
        · exact braced_rufe_herkunft body
        · apply RufeAusQuelle.single
          intro name args bind neq
          cases neq
  | .forRange name _ lo hi _ _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · apply RufeAusQuelle.append
        · apply RufeAusQuelle.append
          · exact ausdruck_keinRufe 0 lo body.callSites
          · exact ausdruck_keinRufe 1 hi body.callSites
        · apply RufeAusQuelle.single
          intro name args bind neq
          cases neq
      · apply RufeAusQuelle.append
        · apply RufeAusQuelle.append
          · apply RufeAusQuelle.single
            intro name args bind neq
            cases neq
          · exact braced_rufe_herkunft body
        · apply RufeAusQuelle.append
          · apply RufeAusQuelle.single
            intro name args bind neq
            cases neq
          · apply RufeAusQuelle.single
            intro name args bind neq
            cases neq
  | .tupleBind _ _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · exact ausdruck_keinRufe 0 value []
      · apply RufeAusQuelle.single
        intro name args bind neq
        cases neq
  | .assignField _ _ _ _ _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · exact ausdruck_keinRufe 0 value []
      · apply RufeAusQuelle.single
        intro name args bind neq
        cases neq
  | .letMutableValue _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · exact ausdruck_keinRufe 0 value []
      · apply RufeAusQuelle.single
        intro name args bind neq
        cases neq
  | .variantMatch value arms => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · apply RufeAusQuelle.append
        · exact ausdruck_keinRufe 0 value arms.callSites
        · apply RufeAusQuelle.single
          intro name args bind neq
          cases neq
      · exact arms_rufe_herkunft arms
  | .letOption _ _ _ _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · exact option_keinRufe 0 value []
      · apply RufeAusQuelle.single
        intro name args bind neq
        cases neq
  | .retOption _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · exact option_keinRufe 0 value []
      · apply RufeAusQuelle.single
        intro name args bind neq
        cases neq
  | .letRegion _ _ _ _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel, Stmt.callSites]
      exact RufeAusQuelle.nil []
  | .forever _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites]
      apply RufeAusQuelle.append
      · exact braced_rufe_herkunft body
      · apply RufeAusQuelle.single
        intro name args bind neq
        cases neq
  | .access form => by
      simpa only [stmt, Fragment.mitScope_code, Stmt.callSites] using access_keinRufe form []
  | .emit _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel, Stmt.callSites]
      exact RufeAusQuelle.nil []
  | .release _ _ _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, releaseFragment, Fragment.einzel, Stmt.callSites]
      exact RufeAusQuelle.nil []
  | .narrowElse source _ _ lower upper _ failure => by
      simpa only [stmt, Fragment.mitScope_code, Stmt.callSites] using
        narrow_keinRufe source lower upper failure []

private theorem block_rufe_herkunft {result before after}
    (tree : Block result before after) : RufeAusQuelle (block tree).code tree.callSites :=
  match tree with
  | .done => by simp only [block, Fragment.leer, Block.callSites]; exact RufeAusQuelle.nil []
  | .step first rest => by
      simpa only [block, Fragment.anhaengen, Block.callSites] using
        RufeAusQuelle.append (stmt_rufe_herkunft first) (block_rufe_herkunft rest)

private theorem braced_rufe_herkunft {result before}
    (tree : BracedBlock result before) : RufeAusQuelle (bracedBlock tree).code tree.callSites :=
  match tree with
  | @BracedBlock.braces _ _ after body => by
      simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        BracedBlock.callSites]
      apply RufeAusQuelle.append
      · exact block_rufe_herkunft body
      · apply RufeAusQuelle.single
        intro name args bind neq
        cases neq

private theorem arms_rufe_herkunft {result scope allowed labels payloads}
    (tree : VariantArms result scope allowed labels payloads) :
    RufeAusQuelle (variantArms tree).body.code tree.callSites :=
  match tree with
  | .done => by simp only [variantArms, Fragment.leer, VariantArms.callSites]; exact RufeAusQuelle.nil []
  | .nullary _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        VariantArms.callSites]
      exact RufeAusQuelle.append (braced_rufe_herkunft body) (arms_rufe_herkunft rest)
  | .payload _ _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        VariantArms.callSites]
      exact RufeAusQuelle.append (braced_rufe_herkunft body) (arms_rufe_herkunft rest)
  | .wildcard body _ _ => by
      simpa only [variantArms, VariantArms.callSites] using braced_rufe_herkunft body
termination_by structural tree
end

end Gabbro.Core.Beobachtung
