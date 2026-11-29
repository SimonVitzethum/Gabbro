/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/KeinGemessenKopf.lean
  Subject:   No definition header is emitted inside statement, block or arm code;
             every header in the installed program is a source function head.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderErhalt
public import Core.Beobachtung.SchrankenBeweise.Kosten.MassHerkunft

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A command list never places a definition header at any index. -/
def KeinDefiniereCode (code : List Befehl) : Prop :=
  ∀ (i : Nat) name ps res g skip m calls eff,
    code[i]? ≠ some (Befehl.definiere name ps res g skip m calls eff)

private theorem KeinDefiniereCode.nil : KeinDefiniereCode [] := by
  intro i name ps res g skip m calls eff lookup
  cases lookup

private theorem KeinDefiniereCode.append {a b : List Befehl}
    (ha : KeinDefiniereCode a) (hb : KeinDefiniereCode b) : KeinDefiniereCode (a ++ b) := by
  intro i name ps res g skip m calls eff lookup
  by_cases within : i < a.length
  · rw [List.getElem?_append_left within] at lookup
    exact ha i name ps res g skip m calls eff lookup
  · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at lookup
    exact hb (i - a.length) name ps res g skip m calls eff lookup

private theorem KeinDefiniereCode.single {b : Befehl} (none : b.funktionsname = none) :
    KeinDefiniereCode [b] := by
  intro i name ps res g skip m calls eff lookup
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero] at lookup
    have eq : b = Befehl.definiere name ps res g skip m calls eff := Option.some.inj lookup
    rw [eq] at none
    simp only [Befehl.funktionsname] at none
    cases none
  | succ i => simp at lookup

private theorem KeinDefiniereCode.fragment_anhaengen {a b : Fragment}
    (ha : KeinDefiniereCode a.code) (hb : KeinDefiniereCode b.code) :
    KeinDefiniereCode (a.anhaengen b).code := by
  simpa only [Fragment.anhaengen] using KeinDefiniereCode.append ha hb

private theorem ausdruck_keinDefiniere (slot : Nat) (e : Expr scope type) :
    KeinDefiniereCode (expr slot e).code := by
  intro i name ps res g skip m calls eff lookup
  exact (Ausdruckscode.keinDefiniere (expr_ausdruckscode slot e) i
    (Befehl.definiere name ps res g skip m calls eff) lookup name ps res g skip m calls eff) rfl

private theorem args_keinDefiniere (slot : Nat) (args : List (TypedExpr scope)) :
    KeinDefiniereCode (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => exact KeinDefiniereCode.nil
  | cons arg args ih =>
    simpa only [argsCode] using KeinDefiniereCode.fragment_anhaengen
      (ausdruck_keinDefiniere slot arg.2) (ih (slot + 1))

private theorem option_keinDefiniere (slot : Nat) (value : OptionInitializer scope count) :
    KeinDefiniereCode (optionCode slot value).code := by
  cases value with
  | absent =>
    simpa only [optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel, Fragment.leer] using
      KeinDefiniereCode.single (b := optionInstruction slot OptionInitializer.absent) rfl
  | present value fits =>
    simpa only [optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel, Fragment.leer] using
      KeinDefiniereCode.append (ausdruck_keinDefiniere slot value)
        (KeinDefiniereCode.single (b := optionInstruction slot (OptionInitializer.present value fits)) rfl)

private theorem call_keinDefiniere (call : DirectCall scope) (bind : Option (Ty .value)) :
    KeinDefiniereCode (callCode call bind).code := by
  simpa only [callCode, Fragment.anhaengen, Fragment.einzel] using KeinDefiniereCode.append
    (args_keinDefiniere 0 call.args)
    (KeinDefiniereCode.single (b := callInstruction call bind) rfl)

private theorem access_keinDefiniere {before after} (form : Access before after) :
    KeinDefiniereCode (accessCode form).code := by
  cases form <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    apply_rules [KeinDefiniereCode.append, ausdruck_keinDefiniere, KeinDefiniereCode.single]
  all_goals rfl

private theorem narrow_keinDefiniere {result scope lo hi}
    (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) :
    KeinDefiniereCode (narrowCode source lower upper failure).code := by
  change KeinDefiniereCode ((narrowTest source.index lower upper
    (narrowFailureCode failure).code.length ++ (narrowFailureCode failure).code) ++ [_])
  apply KeinDefiniereCode.append
  · apply KeinDefiniereCode.append
    · intro i name ps res g skip m calls eff lookup
      have none {b : Befehl} (member : b ∈ narrowTest source.index lower upper
          (narrowFailureCode failure).code.length) : b.funktionsname = none :=
        narrowTest_all (fun b => b.funktionsname = none) rfl (by cases lower <;> rfl)
          (by cases upper <;> rfl) rfl rfl rfl rfl rfl member
      have member : (Befehl.definiere name ps res g skip m calls eff) ∈
          narrowTest source.index lower upper (narrowFailureCode failure).code.length :=
        List.mem_iff_getElem?.mpr ⟨i, lookup⟩
      have this := none member
      simp only [Befehl.funktionsname] at this
      cases this
    · cases failure with
      | void =>
        simpa only [narrowFailureCode, Fragment.einzel] using KeinDefiniereCode.single (b := Befehl.rueckVoid) rfl
      | value _ payload _ =>
        simpa only [narrowFailureCode, Fragment.anhaengen, Fragment.einzel] using KeinDefiniereCode.append
          (ausdruck_keinDefiniere 0 payload) (KeinDefiniereCode.single rfl)
  · exact KeinDefiniereCode.single rfl

mutual

theorem stmt_keinDefiniere {result before after}
    (tree : Stmt result before after) : KeinDefiniereCode (stmt tree).code :=
  match tree with
  | .letValue name _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinDefiniereCode.append (ausdruck_keinDefiniere 0 value) (KeinDefiniereCode.single rfl)
  | .assignVar ref _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinDefiniereCode.append (ausdruck_keinDefiniere 0 value) (KeinDefiniereCode.single rfl)
  | .ret _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinDefiniereCode.append (ausdruck_keinDefiniere 0 value) (KeinDefiniereCode.single rfl)
  | .ite condition yes no => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      apply_rules [KeinDefiniereCode.append, ausdruck_keinDefiniere, KeinDefiniereCode.single,
        braced_keinDefiniere]
      all_goals rfl
  | .retVoid _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel]
      exact KeinDefiniereCode.single rfl
  | .letMutable _ _ written _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinDefiniereCode.append (ausdruck_keinDefiniere 0 value) (KeinDefiniereCode.single rfl)
  | .directCall call => by
      simpa only [stmt, Fragment.mitScope_code] using call_keinDefiniere call none
  | .bindDirect _ _ written _ call => by
      simpa only [stmt, Fragment.mitScope_code] using call_keinDefiniere call (some written.type)
  | .whileBounded condition bound _ _ _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      apply_rules [KeinDefiniereCode.append, ausdruck_keinDefiniere, KeinDefiniereCode.single,
        braced_keinDefiniere]
      all_goals rfl
  | .forRange name _ lo hi _ _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      apply_rules [KeinDefiniereCode.append, ausdruck_keinDefiniere, KeinDefiniereCode.single,
        braced_keinDefiniere]
      all_goals rfl
  | .tupleBind _ _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinDefiniereCode.append (ausdruck_keinDefiniere 0 value) (KeinDefiniereCode.single rfl)
  | .assignField _ _ _ _ _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinDefiniereCode.append (ausdruck_keinDefiniere 0 value) (KeinDefiniereCode.single rfl)
  | .letMutableValue _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinDefiniereCode.append (ausdruck_keinDefiniere 0 value) (KeinDefiniereCode.single rfl)
  | .variantMatch value arms => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      apply_rules [KeinDefiniereCode.append, ausdruck_keinDefiniere, KeinDefiniereCode.single,
        arms_keinDefiniere]
      all_goals rfl
  | .letOption _ _ _ _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinDefiniereCode.append (option_keinDefiniere 0 value) (KeinDefiniereCode.single rfl)
  | .retOption _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinDefiniereCode.append (option_keinDefiniere 0 value) (KeinDefiniereCode.single rfl)
  | .letRegion _ _ _ _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel]
      exact KeinDefiniereCode.single rfl
  | .forever _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinDefiniereCode.append (braced_keinDefiniere body) (KeinDefiniereCode.single rfl)
  | .access form => by
      simpa only [stmt, Fragment.mitScope_code] using access_keinDefiniere form
  | .emit _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel]
      exact KeinDefiniereCode.single rfl
  | .release _ _ _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, releaseFragment, Fragment.einzel]
      exact KeinDefiniereCode.single rfl
  | .narrowElse source _ _ lower upper _ failure => by
      simpa only [stmt, Fragment.mitScope_code] using narrow_keinDefiniere source lower upper failure

theorem block_keinDefiniere {result before after}
    (tree : Block result before after) : KeinDefiniereCode (block tree).code :=
  match tree with
  | .done => by
      simp only [block, Fragment.leer]
      exact KeinDefiniereCode.nil
  | .step first rest => by
      simpa only [block, Fragment.anhaengen] using KeinDefiniereCode.append
        (stmt_keinDefiniere first) (block_keinDefiniere rest)

theorem braced_keinDefiniere {result before}
    (tree : BracedBlock result before) : KeinDefiniereCode (bracedBlock tree).code :=
  match tree with
  | @BracedBlock.braces _ _ after body => by
      simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinDefiniereCode.append (block_keinDefiniere body) (KeinDefiniereCode.single rfl)

theorem arms_keinDefiniere {result scope allowed labels payloads}
    (tree : VariantArms result scope allowed labels payloads) :
    KeinDefiniereCode (variantArms tree).body.code :=
  match tree with
  | .done => by
      simp only [variantArms, Fragment.leer]
      exact KeinDefiniereCode.nil
  | .nullary _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel]
      apply_rules [KeinDefiniereCode.append, KeinDefiniereCode.single, braced_keinDefiniere,
        arms_keinDefiniere]
      all_goals rfl
  | .payload _ _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel]
      apply_rules [KeinDefiniereCode.append, KeinDefiniereCode.single, braced_keinDefiniere,
        arms_keinDefiniere]
      all_goals rfl
  | .wildcard body _ _ => by
      simpa only [variantArms] using braced_keinDefiniere body
termination_by structural tree
end

/-- No definition header occurs in statement, block, braced block or arm code. -/
theorem KeinGemessenKopf :
    (∀ result before after (t : Stmt result before after), KeinDefiniereCode (stmt t).code) ∧
    (∀ result before after (b : Block result before after), KeinDefiniereCode (block b).code) ∧
    (∀ result before (b : BracedBlock result before), KeinDefiniereCode (bracedBlock b).code) ∧
    (∀ result scope allowed labels payloads (a : VariantArms result scope allowed labels payloads),
      KeinDefiniereCode (variantArms a).body.code) :=
  ⟨@stmt_keinDefiniere, @block_keinDefiniere, @braced_keinDefiniere, @arms_keinDefiniere⟩

end Gabbro.Core.Beobachtung
