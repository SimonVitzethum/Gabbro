/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/RufeHerkunft.lean
  Subject:   Every call instruction in emitted source code comes from a source
             call site with the same callee name.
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
  ∀ name args bind (i : Nat), code[i]? = some (Befehl.rufe name args bind) →
    ∃ site ∈ sites, site.call.name = name

private theorem RufeAusQuelle.mono {code} {sites sites' : List CallSite}
    (sub : ∀ site ∈ sites, site ∈ sites') (h : RufeAusQuelle code sites) :
    RufeAusQuelle code sites' := by
  change ∀ name args bind (i : Nat), code[i]? = some (Befehl.rufe name args bind) →
    ∃ site ∈ sites', site.call.name = name
  intro name args bind i lookup
  obtain ⟨site, mem, eq⟩ := h name args bind i lookup
  exact ⟨site, sub site mem, eq⟩

private theorem RufeAusQuelle.nil (sites : List CallSite) : RufeAusQuelle [] sites := by
  change ∀ name args bind (i : Nat), ([] : List Befehl)[i]? = some (Befehl.rufe name args bind) →
    ∃ site ∈ sites, site.call.name = name
  intro name args bind i lookup
  cases lookup

private theorem RufeAusQuelle.append_iff {a b : List Befehl} {sites : List CallSite} :
    RufeAusQuelle (a ++ b) sites ↔ RufeAusQuelle a sites ∧ RufeAusQuelle b sites := by
  constructor
  · intro h
    constructor
    · change ∀ name args bind (i : Nat), a[i]? = some (Befehl.rufe name args bind) →
        ∃ site ∈ sites, site.call.name = name
      intro name args bind i lookup
      have within : i < a.length := (List.getElem?_eq_some_iff.mp lookup).1
      have appended : (a ++ b)[i]? = some (Befehl.rufe name args bind) := by
        rwa [List.getElem?_append_left within]
      exact h name args bind i appended
    · change ∀ name args bind (i : Nat), b[i]? = some (Befehl.rufe name args bind) →
        ∃ site ∈ sites, site.call.name = name
      intro name args bind i lookup
      have appended : (a ++ b)[a.length + i]? = some (Befehl.rufe name args bind) := by
        rw [List.getElem?_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        exact lookup
      exact h name args bind (a.length + i) appended
  · rintro ⟨ha, hb⟩
    change ∀ name args bind (i : Nat), (a ++ b)[i]? = some (Befehl.rufe name args bind) →
      ∃ site ∈ sites, site.call.name = name
    intro name args bind i lookup
    by_cases within : i < a.length
    · apply ha name args bind i
      rwa [List.getElem?_append_left within] at lookup
    · apply hb name args bind (i - a.length)
      rwa [List.getElem?_append_right (Nat.le_of_not_gt within)] at lookup

private theorem RufeAusQuelle.single_iff {b : Befehl} {sites : List CallSite} :
    RufeAusQuelle [b] sites ↔ ∀ name args bind, b ≠ Befehl.rufe name args bind := by
  constructor
  · intro h
    have h' : ∀ name args bind (i : Nat), [b][i]? = some (Befehl.rufe name args bind) →
        ∃ site ∈ sites, site.call.name = name := h
    intro name args bind eq
    obtain ⟨site, mem, _⟩ := h' name args bind 0 (by simp only [List.getElem?_cons_zero, eq])
    cases mem
  · intro none
    change ∀ name args bind (i : Nat), [b][i]? = some (Befehl.rufe name args bind) →
      ∃ site ∈ sites, site.call.name = name
    intro name args bind i lookup
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero] at lookup
        exact False.elim (none name args bind (Option.some.inj lookup))
    | succ i => simp at lookup

private theorem RufeAusQuelle.vonListe {code : List Befehl} {sites : List CallSite}
    (none : ∀ b ∈ code, ∀ name args bind, b ≠ Befehl.rufe name args bind) :
    RufeAusQuelle code sites := by
  change ∀ name args bind (i : Nat), code[i]? = some (Befehl.rufe name args bind) →
    ∃ site ∈ sites, site.call.name = name
  intro name args bind i lookup
  exact False.elim (none (Befehl.rufe name args bind)
    (List.mem_iff_getElem?.mpr ⟨i, lookup⟩) name args bind rfl)

private theorem RufeAusQuelle.fragment_iff {a b : Fragment} {sites : List CallSite} :
    RufeAusQuelle (a.anhaengen b).code sites ↔
      RufeAusQuelle a.code sites ∧ RufeAusQuelle b.code sites := by
  simpa only [Fragment.anhaengen] using (RufeAusQuelle.append_iff (sites := sites) (a := a.code) (b := b.code))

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
      rw [argsCode, RufeAusQuelle.fragment_iff]
      exact ⟨ausdruck_keinRufe slot arg.2 sites, ih (slot + 1)⟩

private theorem option_keinRufe (slot : Nat) (value : OptionInitializer scope count)
    (sites : List CallSite) : RufeAusQuelle (optionCode slot value).code sites := by
  cases value with
  | absent =>
      simpa only [optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
        List.nil_append, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff] using
        (And.intro (RufeAusQuelle.nil sites)
          (show ∀ name args bind, optionInstruction slot OptionInitializer.absent ≠
              Befehl.rufe name args bind from by
            intro name args bind neq
            cases neq))
  | present value fits =>
      simpa only [optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
        List.nil_append, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff] using
        (And.intro (ausdruck_keinRufe slot value sites)
          (show ∀ name args bind, optionInstruction slot (OptionInitializer.present value fits) ≠
              Befehl.rufe name args bind from by
            intro name args bind neq
            cases neq))

private theorem callSingle (call : DirectCall scope) (bind : Option (Ty .value))
    (destination : CallDestination) :
    RufeAusQuelle [callInstruction call bind] [⟨scope, call, destination⟩] := by
  change ∀ name args bind' (i : Nat), [callInstruction call bind][i]? =
    some (Befehl.rufe name args bind') →
      ∃ site ∈ [⟨scope, call, destination⟩], site.call.name = name
  intro name args bind' i lookup
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero] at lookup
      have eq : callInstruction call bind = Befehl.rufe name args bind' := Option.some.inj lookup
      simp only [callInstruction] at eq
      cases eq
      exact ⟨⟨scope, call, destination⟩, List.mem_singleton _, rfl⟩
  | succ i => simp at lookup

private theorem call_rufe_herkunft {before : Scope} (call : DirectCall before)
    (bind : Option (Ty .value)) (destination : CallDestination) :
    RufeAusQuelle (callCode call bind).code [⟨before, call, destination⟩] := by
  rw [callCode, RufeAusQuelle.fragment_iff]
  exact ⟨args_keinRufe 0 call.args _, callSingle call bind destination⟩

private theorem signedLiteral_ne_rufe (slot : Nat) (value : Int) :
    ∀ name args bind, signedLiteral slot value ≠ Befehl.rufe name args bind := by
  cases value <;> intro name args bind h <;> cases h

private theorem access_keinRufe {before after} (form : Access before after) (sites : List CallSite) :
    RufeAusQuelle (accessCode form).code sites := by
  cases form <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel,
    RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
  all_goals
    repeat' constructor
    all_goals first
      | exact ausdruck_keinRufe _ _ sites
      | intro name args bind neq; cases neq

private theorem narrow_keinRufe {result scope lo hi}
    (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) (sites : List CallSite) :
    RufeAusQuelle (narrowCode source lower upper failure).code sites := by
  change RufeAusQuelle ((narrowTest source.index lower upper
    (narrowFailureCode failure).code.length ++ (narrowFailureCode failure).code) ++
    [.bindeWert 2 (narrowBinding source lower upper).type false]) sites
  rw [RufeAusQuelle.append_iff]
  constructor
  · rw [RufeAusQuelle.append_iff]
    constructor
    · apply RufeAusQuelle.vonListe
      intro b mem
      have allNo : ∀ b ∈ narrowTest source.index lower upper
          (narrowFailureCode failure).code.length,
          ∀ name args bind, b ≠ Befehl.rufe name args bind := by
        apply narrowTest_all
        · intro n a bi h; cases h
        · exact signedLiteral_ne_rufe 1 lower
        · exact signedLiteral_ne_rufe 1 upper
        · intro n a bi h; cases h
        · intro n a bi h; cases h
        · intro n a bi h; cases h
        · intro n a bi h; cases h
        · intro n a bi h; cases h
      exact allNo b mem
    · cases failure with
      | void =>
          have hne : ∀ name args bind, (Befehl.rueckVoid : Befehl) ≠
              Befehl.rufe name args bind := by
            intro name args bind h
            cases h
          simpa only [narrowFailureCode, Fragment.einzel, RufeAusQuelle.single_iff] using hne
      | value expected payload _ =>
          simpa only [narrowFailureCode, Fragment.anhaengen, Fragment.einzel,
            RufeAusQuelle.append_iff, RufeAusQuelle.single_iff] using
            (And.intro (ausdruck_keinRufe 0 payload sites)
              (by intro name args bind neq; cases neq))
  · rw [RufeAusQuelle.single_iff]
    intro name args bind neq
    cases neq

mutual

private theorem stmt_rufe_herkunft {result before after}
    (tree : Stmt result before after) : RufeAusQuelle (stmt tree).code tree.callSites :=
  match tree with
  | .letValue name _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | intro n a bi h; cases h
  | .assignVar ref _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | intro n a bi h; cases h
  | .ret _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | intro n a bi h; cases h
  | .ite condition yes no => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff, List.mem_append]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_left _ mem)
            (braced_rufe_herkunft yes)
        | exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_right _ mem)
            (braced_rufe_herkunft no)
        | intro n a bi h; cases h
  | .retVoid _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel, Stmt.callSites,
        RufeAusQuelle.single_iff]
      intro n a bi h; cases h
  | .letMutable _ _ _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | intro n a bi h; cases h
  | .directCall call => by
      simpa only [stmt, Fragment.mitScope_code, Stmt.callSites] using
        call_rufe_herkunft call none .discard
  | .bindDirect _ _ written _ call => by
      simpa only [stmt, Fragment.mitScope_code, Stmt.callSites] using
        call_rufe_herkunft call (some written.type) (.value written.type)
  | .whileBounded condition bound _ _ _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | exact braced_rufe_herkunft body
        | intro n a bi h; cases h
  | .forRange name _ lo hi _ _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | exact braced_rufe_herkunft body
        | intro n a bi h; cases h
  | .tupleBind _ _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | intro n a bi h; cases h
  | .assignField _ _ _ _ _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | intro n a bi h; cases h
  | .letMutableValue _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | intro n a bi h; cases h
  | .variantMatch value arms => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | exact arms_rufe_herkunft arms
        | intro n a bi h; cases h
  | .letOption _ _ _ _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact option_keinRufe _ _ _
        | intro n a bi h; cases h
  | .retOption _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact option_keinRufe _ _ _
        | intro n a bi h; cases h
  | .letRegion _ _ _ _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel, Stmt.callSites,
        RufeAusQuelle.single_iff]
      intro n a bi h; cases h
  | .forever _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact braced_rufe_herkunft body
        | intro n a bi h; cases h
  | .access form => by
      simpa only [stmt, Fragment.mitScope_code, Stmt.callSites] using access_keinRufe form []
  | .emit _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel, Stmt.callSites,
        RufeAusQuelle.single_iff]
      intro n a bi h; cases h
  | .release _ _ _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, releaseFragment, Fragment.einzel, Stmt.callSites,
        RufeAusQuelle.single_iff]
      intro n a bi h; cases h
  | .narrowElse source _ _ lower upper _ failure => by
      simpa only [stmt, Fragment.mitScope_code, Stmt.callSites] using
        narrow_keinRufe source lower upper failure []

private theorem block_rufe_herkunft {result before after}
    (tree : Block result before after) : RufeAusQuelle (block tree).code tree.callSites :=
  match tree with
  | .done => by simp only [block, Fragment.leer, Block.callSites]; exact RufeAusQuelle.nil []
  | .step first rest => by
      simp only [block, Fragment.anhaengen, Block.callSites, RufeAusQuelle.append_iff]
      exact ⟨RufeAusQuelle.mono (by intro x mem; exact List.mem_append_left _ mem)
          (stmt_rufe_herkunft first),
        RufeAusQuelle.mono (by intro x mem; exact List.mem_append_right _ mem)
          (block_rufe_herkunft rest)⟩

private theorem braced_rufe_herkunft {result before}
    (tree : BracedBlock result before) : RufeAusQuelle (bracedBlock tree).code tree.callSites :=
  match tree with
  | @BracedBlock.braces _ _ after body => by
      simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        BracedBlock.callSites, RufeAusQuelle.append_iff, RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact block_rufe_herkunft body
        | intro n a bi h; cases h

private theorem arms_rufe_herkunft {result scope allowed labels payloads}
    (tree : VariantArms result scope allowed labels payloads) :
    RufeAusQuelle (variantArms tree).body.code tree.callSites :=
  match tree with
  | .done => by simp only [variantArms, Fragment.leer, VariantArms.callSites]; exact RufeAusQuelle.nil []
  | .nullary _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, VariantArms.callSites, RufeAusQuelle.append_iff,
        RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_left _ mem)
            (braced_rufe_herkunft body)
        | exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_right _ mem)
            (arms_rufe_herkunft rest)
        | intro n a bi h; cases h
  | .payload _ _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, VariantArms.callSites, RufeAusQuelle.append_iff,
        RufeAusQuelle.single_iff]
      repeat' constructor
      all_goals first
        | exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_left _ mem)
            (braced_rufe_herkunft body)
        | exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_right _ mem)
            (arms_rufe_herkunft rest)
        | intro n a bi h; cases h
  | .wildcard body _ _ => by
      simpa only [variantArms, VariantArms.callSites] using braced_rufe_herkunft body
termination_by structural tree
end

end Gabbro.Core.Beobachtung
