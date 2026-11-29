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
    simp only [Funktion.finde, List.find?_nil, Rahmen.halt, Rahmen.start] at stopEq
    cases stopEq
  · have stopEq := congrArg Rahmen.stopp stopped
    rw [hb, Befehl.auswerten, Rahmen.ruf, Id.run] at stopEq
    simp only [Funktion.finde, List.find?_nil, Rahmen.halt] at stopEq
    cases stopEq

/-- Every direct-call instruction in a code list comes from one of the given
    source call sites, with the same callee name. -/
def RufeAusQuelle (code : List Befehl) (sites : List CallSite) : Prop :=
  ∀ name args bind (i : Nat), code[i]? = some (Befehl.rufe name args bind) →
    ∃ site ∈ sites, site.call.name = name ∧
      (site.destination = .discard ∨ ∃ ty, site.destination = .value ty)

theorem RufeAusQuelle.mono {code} {sites sites' : List CallSite}
    (sub : ∀ site ∈ sites, site ∈ sites') (h : RufeAusQuelle code sites) :
    RufeAusQuelle code sites' := by
  change ∀ name args bind (i : Nat), code[i]? = some (Befehl.rufe name args bind) →
    ∃ site ∈ sites', site.call.name = name ∧
      (site.destination = .discard ∨ ∃ ty, site.destination = .value ty)
  intro name args bind i lookup
  obtain ⟨site, mem, eq⟩ := h name args bind i lookup
  exact ⟨site, sub site mem, eq⟩

theorem RufeAusQuelle.nil (sites : List CallSite) : RufeAusQuelle [] sites := by
  change ∀ name args bind (i : Nat), ([] : List Befehl)[i]? = some (Befehl.rufe name args bind) →
    ∃ site ∈ sites, site.call.name = name ∧
      (site.destination = .discard ∨ ∃ ty, site.destination = .value ty)
  intro name args bind i lookup
  cases lookup

theorem RufeAusQuelle.append_iff {a b : List Befehl} {sites : List CallSite} :
    RufeAusQuelle (a ++ b) sites ↔ RufeAusQuelle a sites ∧ RufeAusQuelle b sites := by
  constructor
  · intro h
    constructor
    · change ∀ name args bind (i : Nat), a[i]? = some (Befehl.rufe name args bind) →
        ∃ site ∈ sites, site.call.name = name ∧
      (site.destination = .discard ∨ ∃ ty, site.destination = .value ty)
      intro name args bind i lookup
      have within : i < a.length := (List.getElem?_eq_some_iff.mp lookup).1
      have appended : (a ++ b)[i]? = some (Befehl.rufe name args bind) := by
        rwa [List.getElem?_append_left within]
      exact h name args bind i appended
    · change ∀ name args bind (i : Nat), b[i]? = some (Befehl.rufe name args bind) →
        ∃ site ∈ sites, site.call.name = name ∧
      (site.destination = .discard ∨ ∃ ty, site.destination = .value ty)
      intro name args bind i lookup
      have appended : (a ++ b)[a.length + i]? = some (Befehl.rufe name args bind) := by
        rw [List.getElem?_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        exact lookup
      exact h name args bind (a.length + i) appended
  · rintro ⟨ha, hb⟩
    change ∀ name args bind (i : Nat), (a ++ b)[i]? = some (Befehl.rufe name args bind) →
      ∃ site ∈ sites, site.call.name = name ∧
      (site.destination = .discard ∨ ∃ ty, site.destination = .value ty)
    intro name args bind i lookup
    by_cases within : i < a.length
    · apply ha name args bind i
      rwa [List.getElem?_append_left within] at lookup
    · apply hb name args bind (i - a.length)
      rwa [List.getElem?_append_right (Nat.le_of_not_gt within)] at lookup

theorem RufeAusQuelle.vonListe {code : List Befehl} {sites : List CallSite}
    (none : ∀ b ∈ code, ∀ name args bind, b ≠ Befehl.rufe name args bind) :
    RufeAusQuelle code sites := by
  change ∀ name args bind (i : Nat), code[i]? = some (Befehl.rufe name args bind) →
    ∃ site ∈ sites, site.call.name = name ∧
      (site.destination = .discard ∨ ∃ ty, site.destination = .value ty)
  intro name args bind i lookup
  exact False.elim (none (Befehl.rufe name args bind)
    (List.mem_iff_getElem?.mpr ⟨i, lookup⟩) name args bind rfl)

theorem RufeAusQuelle.einfach {b : Befehl} {sites : List CallSite}
    (none : ∀ name args bind, b ≠ Befehl.rufe name args bind) : RufeAusQuelle [b] sites := by
  apply RufeAusQuelle.vonListe
  intro x mem name args bind hneq
  have hx : x = b := by simpa only [List.mem_singleton] using mem
  rw [hx] at hneq
  exact none name args bind hneq

theorem RufeAusQuelle.fragment_iff {a b : Fragment} {sites : List CallSite} :
    RufeAusQuelle (a.anhaengen b).code sites ↔
      RufeAusQuelle a.code sites ∧ RufeAusQuelle b.code sites := by
  simpa only [Fragment.anhaengen] using (RufeAusQuelle.append_iff (sites := sites) (a := a.code) (b := b.code))

theorem ausdruck_keinRufe (slot : Nat) (e : Expr scope type) (sites : List CallSite) :
    RufeAusQuelle (expr slot e).code sites := by
  exact RufeAusQuelle.vonListe (fun b mem name args bind neq => by
    obtain ⟨i, lookup⟩ := List.mem_iff_getElem?.mp mem
    exact (Ausdruckscode.keinRufe (expr_ausdruckscode slot e) i b lookup
      name args bind) neq)

theorem args_keinRufe (slot : Nat) (args : List (TypedExpr scope)) (sites : List CallSite) :
    RufeAusQuelle (argsCode slot args).code sites := by
  induction args generalizing slot with
  | nil => exact RufeAusQuelle.nil sites
  | cons arg args ih =>
      rw [argsCode, RufeAusQuelle.fragment_iff]
      exact ⟨ausdruck_keinRufe slot arg.2 sites, ih (slot + 1)⟩

theorem option_keinRufe (slot : Nat) (value : OptionInitializer scope count)
    (sites : List CallSite) : RufeAusQuelle (optionCode slot value).code sites := by
  cases value with
  | absent =>
      simpa only [optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
        List.nil_append, RufeAusQuelle.append_iff] using
        (RufeAusQuelle.einfach (b := optionInstruction slot OptionInitializer.absent)
          (by intro name args bind neq; cases neq) (sites := sites))
  | present value fits =>
      simpa only [optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
        List.nil_append, RufeAusQuelle.append_iff] using
        (And.intro (ausdruck_keinRufe slot value sites)
          (RufeAusQuelle.einfach
            (b := optionInstruction slot (OptionInitializer.present value fits))
            (by intro name args bind neq; cases neq) (sites := sites)))

theorem callSingle (call : DirectCall scope) (bind : Option (Ty .value))
    (destination : CallDestination)
    (g : destination = .discard ∨ ∃ ty, destination = .value ty) :
    RufeAusQuelle [callInstruction call bind] [⟨scope, call, destination⟩] := by
  change ∀ name args bind' (i : Nat), [callInstruction call bind][i]? =
    some (Befehl.rufe name args bind') →
      ∃ site ∈ ([⟨scope, call, destination⟩] : List CallSite), site.call.name = name ∧
      (site.destination = .discard ∨ ∃ ty, site.destination = .value ty)
  intro name args bind' i lookup
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero] at lookup
      have eq : callInstruction call bind = Befehl.rufe name args bind' := Option.some.inj lookup
      simp only [callInstruction] at eq
      cases eq
      exact ⟨⟨scope, call, destination⟩, List.mem_singleton_self _, rfl, g⟩
  | succ i => simp at lookup

theorem call_rufe_herkunft {before : Scope} (call : DirectCall before)
    (bind : Option (Ty .value)) (destination : CallDestination)
    (g : destination = .discard ∨ ∃ ty, destination = .value ty) :
    RufeAusQuelle (callCode call bind).code [⟨before, call, destination⟩] := by
  rw [callCode, RufeAusQuelle.fragment_iff]
  exact ⟨args_keinRufe 0 call.args _, callSingle call bind destination g⟩

theorem signedLiteral_ne_rufe (slot : Nat) (value : Int) :
    ∀ name args bind, signedLiteral slot value ≠ Befehl.rufe name args bind := by
  cases value <;> intro name args bind h <;> cases h

theorem access_keinRufe {before after} (form : Access before after) (sites : List CallSite) :
    RufeAusQuelle (accessCode form).code sites := by
  cases form <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel,
    RufeAusQuelle.append_iff]
  all_goals
    repeat' constructor
    all_goals first
      | exact ausdruck_keinRufe _ _ sites
      | (intro name args bind i lookup; cases i with
          | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
          | succ i => simp at lookup)

theorem narrowFailure_keinRufe {result scope}
    (failure : NarrowFailure result scope) (sites : List CallSite) :
    RufeAusQuelle (narrowFailureCode failure).code sites := by
  cases failure <;>
    simp only [narrowFailureCode, Fragment.einzel, Fragment.anhaengen, RufeAusQuelle.append_iff]
  · exact RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites)
  · exact ⟨ausdruck_keinRufe _ _ sites,
      RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites)⟩

theorem narrow_keinRufe {result scope lo hi}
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
    · exact narrowFailure_keinRufe failure sites
  · exact RufeAusQuelle.einfach (by intro name args bind neq; cases neq) (sites := sites)

mutual

theorem stmt_rufe_herkunft {result before after}
    (tree : Stmt result before after) : RufeAusQuelle (stmt tree).code tree.callSites :=
  match tree with
  | .letValue name _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .assignVar ref _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .ret _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .ite condition yes no => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff, List.mem_append]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_left _ mem)
            (braced_rufe_herkunft yes)
        | exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_right _ mem)
            (braced_rufe_herkunft no)
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .retVoid _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel, Stmt.callSites]
      apply RufeAusQuelle.einfach
      intro n a bi h; cases h
  | .letMutable _ _ _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .directCall call => by
      simpa only [stmt, Fragment.mitScope_code, Stmt.callSites] using
        call_rufe_herkunft call none .discard (Or.inl rfl)
  | .bindDirect _ _ written _ call => by
      simpa only [stmt, Fragment.mitScope_code, Stmt.callSites] using
        call_rufe_herkunft call (some written.type) (.value written.type) (Or.inr ⟨written.type, rfl⟩)
  | .whileBounded condition bound _ _ _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | exact braced_rufe_herkunft body
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .forRange name _ lo hi _ _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | exact braced_rufe_herkunft body
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .tupleBind _ _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .assignField _ _ _ _ _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .letMutableValue _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .variantMatch value arms => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact ausdruck_keinRufe _ _ _
        | exact arms_rufe_herkunft arms
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .letOption _ _ _ _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact option_keinRufe _ _ _
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .retOption _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact option_keinRufe _ _ _
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .letRegion _ _ _ _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel, Stmt.callSites]
      apply RufeAusQuelle.einfach
      intro n a bi h; cases h
  | .forever _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        Stmt.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact braced_rufe_herkunft body
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .access form => by
      simpa only [stmt, Fragment.mitScope_code, Stmt.callSites] using access_keinRufe form []
  | .emit _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel, Stmt.callSites]
      apply RufeAusQuelle.einfach
      intro n a bi h; cases h
  | .release _ _ _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, releaseFragment, Fragment.einzel, Stmt.callSites]
      apply RufeAusQuelle.einfach
      intro n a bi h; cases h
  | .narrowElse source _ _ lower upper _ failure => by
      simpa only [stmt, Fragment.mitScope_code, Stmt.callSites] using
        narrow_keinRufe source lower upper failure []

theorem block_rufe_herkunft {result before after}
    (tree : Block result before after) : RufeAusQuelle (block tree).code tree.callSites :=
  match tree with
  | .done => by simp only [block, Fragment.leer, Block.callSites]; exact RufeAusQuelle.nil []
  | .step first rest => by
      simp only [block, Fragment.anhaengen, Block.callSites, RufeAusQuelle.append_iff]
      exact ⟨RufeAusQuelle.mono (by intro x mem; exact List.mem_append_left _ mem)
          (stmt_rufe_herkunft first),
        RufeAusQuelle.mono (by intro x mem; exact List.mem_append_right _ mem)
          (block_rufe_herkunft rest)⟩

theorem braced_rufe_herkunft {result before}
    (tree : BracedBlock result before) : RufeAusQuelle (bracedBlock tree).code tree.callSites :=
  match tree with
  | @BracedBlock.braces _ _ after body => by
      simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        BracedBlock.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact block_rufe_herkunft body
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)

theorem arms_rufe_herkunft {result scope allowed labels payloads}
    (tree : VariantArms result scope allowed labels payloads) :
    RufeAusQuelle (variantArms tree).body.code tree.callSites :=
  match tree with
  | .done => by simp only [variantArms, Fragment.leer, VariantArms.callSites]; exact RufeAusQuelle.nil []
  | .nullary _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, VariantArms.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_left _ mem)
            (braced_rufe_herkunft body)
        | exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_right _ mem)
            (arms_rufe_herkunft rest)
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .payload _ _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, VariantArms.callSites, RufeAusQuelle.append_iff]
      repeat' constructor
      all_goals first
        | exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_left _ mem)
            (braced_rufe_herkunft body)
        | exact RufeAusQuelle.mono (by intro x mem; exact List.mem_append_right _ mem)
            (arms_rufe_herkunft rest)
        | (intro name args bind i lookup; cases i with
            | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
            | succ i => simp at lookup)
  | .wildcard body _ _ => by
      simpa only [variantArms, VariantArms.callSites] using braced_rufe_herkunft body
termination_by structural tree
end

theorem Fragment.anhaengen_code (a b : Fragment) : (a.anhaengen b).code = a.code ++ b.code := rfl
theorem Fragment.einzel_code (b : Befehl) : (Fragment.einzel b).code = [b] := rfl
theorem Fragment.leer_code : Fragment.leer.code = [] := rfl

end Gabbro.Core.Beobachtung
