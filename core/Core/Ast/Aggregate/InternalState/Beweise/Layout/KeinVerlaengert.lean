/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/KeinVerlaengert.lean
  Subject:   Expression, statement, block, arm and function-body code never
             prepends to the runtime global store. The mutual recursion over
             statement, block, braced block and arms follows the one used for
             definition headers; the expression case comes from `Ausdruckscode`.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.GlobaleLage
public import Core.Ast.Program.Control
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- A command list never extends the global store at any index. -/
def KeinVerlaengertCode (code : List Befehl) : Prop :=
  ∀ (i : Nat) (b : Befehl), code[i]? = some b → verlaengertGlobale b = false

private theorem KeinVerlaengertCode.nil : KeinVerlaengertCode [] := by
  intro i b lookup
  cases lookup

theorem KeinVerlaengertCode.append {a b : List Befehl}
    (ha : KeinVerlaengertCode a) (hb : KeinVerlaengertCode b) :
    KeinVerlaengertCode (a ++ b) := by
  intro i instruction lookup
  by_cases within : i < a.length
  · rw [List.getElem?_append_left within] at lookup
    exact ha i instruction lookup
  · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at lookup
    exact hb (i - a.length) instruction lookup

theorem KeinVerlaengertCode.single {b : Befehl}
    (none : verlaengertGlobale b = false) : KeinVerlaengertCode [b] := by
  intro i instruction lookup
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero] at lookup
      cases Option.some.inj lookup
      exact none
  | succ i => simp at lookup

private theorem KeinVerlaengertCode.fragment_anhaengen {a b : Fragment}
    (ha : KeinVerlaengertCode a.code) (hb : KeinVerlaengertCode b.code) :
    KeinVerlaengertCode (a.anhaengen b).code := by
  simpa only [Fragment.anhaengen] using KeinVerlaengertCode.append ha hb

/-- An expression command leaves the whole frame but its pc and temporaries
     untouched; a global extension would lengthen the global store. -/
theorem ausdruck_keinVerlaengert (slot : Nat) (e : Expr scope type) :
    KeinVerlaengertCode (expr slot e).code := by
  intro i b lookup
  cases hv : verlaengertGlobale b with
  | false => rfl
  | true =>
      have step := expr_ausdruckscode slot e i b lookup
      have hglob : (b.auswerten (Rahmen.start []) (fun _ => false)).globale =
          (Rahmen.start []).globale := by
        rcases step.2 (Rahmen.start []) with advances | stopped
        · rw [advances.2.2]
        · rw [stopped]
          rfl
      have hlen := verlaengertGlobale_auswerten_laenge b (Rahmen.start [])
        (fun _ => false) hv
      rw [hglob] at hlen
      omega

private theorem args_keinVerlaengert (slot : Nat) (args : List (TypedExpr scope)) :
    KeinVerlaengertCode (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => exact KeinVerlaengertCode.nil
  | cons arg args ih =>
    simpa only [argsCode] using KeinVerlaengertCode.fragment_anhaengen
      (ausdruck_keinVerlaengert slot arg.2) (ih (slot + 1))

private theorem option_keinVerlaengert (slot : Nat) (value : OptionInitializer scope count) :
    KeinVerlaengertCode (optionCode slot value).code := by
  cases value with
  | absent =>
    simpa only [optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.nil_append] using
      KeinVerlaengertCode.single (b := optionInstruction slot OptionInitializer.absent) rfl
  | present value fits =>
    simpa only [optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.nil_append] using KeinVerlaengertCode.append
        (ausdruck_keinVerlaengert slot value)
        (KeinVerlaengertCode.single (b := optionInstruction slot (OptionInitializer.present value fits)) rfl)

private theorem call_keinVerlaengert (call : DirectCall scope) (bind : Option (Ty .value)) :
    KeinVerlaengertCode (callCode call bind).code := by
  simpa only [callCode, Fragment.anhaengen, Fragment.einzel] using KeinVerlaengertCode.append
    (args_keinVerlaengert 0 call.args)
    (KeinVerlaengertCode.single (b := callInstruction call bind) rfl)

private theorem access_keinVerlaengert {before after} (form : Access before after) :
    KeinVerlaengertCode (accessCode form).code := by
  cases form with
  | load _ _ written _ region _ _ index mode =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel] using
        KeinVerlaengertCode.append
          (KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 index)
            (KeinVerlaengertCode.single
              (b := .zugriff (.lade 0 region.index 0 written.type mode.modus)) rfl))
          (KeinVerlaengertCode.single (b := .bindeWert 0 written.type false) rfl)
  | store region _ _ index value mode =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel] using
        KeinVerlaengertCode.append
          (KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 index)
            (ausdruck_keinVerlaengert 1 value))
          (KeinVerlaengertCode.single
            (b := .zugriff (.speichere region.index 0 1 mode.modus)) rfl)
  | swap _ _ written _ region _ _ index value mode =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel] using
        KeinVerlaengertCode.append
          (KeinVerlaengertCode.append
            (KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 index)
              (ausdruck_keinVerlaengert 1 value))
            (KeinVerlaengertCode.single
              (b := .zugriff (.tausche 0 region.index 0 1 written.type mode.modus)) rfl))
          (KeinVerlaengertCode.single (b := .bindeWert 0 written.type false) rfl)
  | vergleicheTausche _ _ written _ region _ _ index expected neu mode =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel] using
        KeinVerlaengertCode.append
          (KeinVerlaengertCode.append
            (KeinVerlaengertCode.append
              (KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 index)
                (ausdruck_keinVerlaengert 1 expected))
              (ausdruck_keinVerlaengert 2 neu))
            (KeinVerlaengertCode.single
              (b := .zugriff (.vergleicheTausche 0 region.index 0 1 2 written.type mode.modus)) rfl))
          (KeinVerlaengertCode.single (b := .bindeWert 0 written.type false) rfl)
  | holeUndAddiere _ _ written _ region _ _ index betrag mode =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel] using
        KeinVerlaengertCode.append
          (KeinVerlaengertCode.append
            (KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 index)
              (ausdruck_keinVerlaengert 1 betrag))
            (KeinVerlaengertCode.single
              (b := .zugriff (.holeUndAddiere 0 region.index 0 1 written.type mode.modus)) rfl))
          (KeinVerlaengertCode.single (b := .bindeWert 0 written.type false) rfl)
  | erwarte _ _ written _ region _ _ index marker mode =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel] using
        KeinVerlaengertCode.append
          (KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 index)
            (KeinVerlaengertCode.single
              (b := .zugriff (.erwarte 0 region.index 0 marker written.type mode.modus)) rfl))
          (KeinVerlaengertCode.single (b := .bindeWert 0 written.type false) rfl)
  | veroeffentliche region _ _ index value mode =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel] using
        KeinVerlaengertCode.append
          (KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 index)
            (ausdruck_keinVerlaengert 1 value))
          (KeinVerlaengertCode.single
            (b := .zugriff (.veroeffentliche region.index 0 1 mode.modus)) rfl)
  | zaun mode =>
      simpa only [accessCode, Fragment.anhaengen, Fragment.einzel] using
        (KeinVerlaengertCode.single
          (b := .zugriff (.zaun mode.modus)) rfl)

theorem keinVerlaengert_vonListe {code : List Befehl}
    (h : ∀ b ∈ code, verlaengertGlobale b = false) : KeinVerlaengertCode code := by
  intro i b lookup
  exact h b (List.mem_iff_getElem?.mpr ⟨i, lookup⟩)

private theorem narrow_keinVerlaengert {result scope lo hi}
    (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) :
    KeinVerlaengertCode (narrowCode source lower upper failure).code := by
  change KeinVerlaengertCode ((narrowTest source.index lower upper
    (narrowFailureCode failure).code.length ++ (narrowFailureCode failure).code) ++ [_])
  apply KeinVerlaengertCode.append
  · apply KeinVerlaengertCode.append
    · exact keinVerlaengert_vonListe (fun b mem =>
        narrowTest_all (fun b => verlaengertGlobale b = false) rfl (by cases lower <;> rfl)
          (by cases upper <;> rfl) rfl rfl rfl rfl rfl b mem)
    · cases failure with
      | void =>
        simpa only [narrowFailureCode, Fragment.einzel] using
          KeinVerlaengertCode.single (b := Befehl.rueckVoid) rfl
      | value _ payload _ =>
        simpa only [narrowFailureCode, Fragment.anhaengen, Fragment.einzel] using
          KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 payload)
            (KeinVerlaengertCode.single rfl)
  · exact KeinVerlaengertCode.single rfl

mutual

theorem stmt_keinVerlaengert {result before after}
    (tree : Stmt result before after) : KeinVerlaengertCode (stmt tree).code :=
  match tree with
  | .letValue name _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 value)
        (KeinVerlaengertCode.single rfl)
  | .assignVar ref _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 value)
        (KeinVerlaengertCode.single rfl)
  | .ret _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 value)
        (KeinVerlaengertCode.single rfl)
  | .ite condition yes no => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append
        (KeinVerlaengertCode.append
          (KeinVerlaengertCode.append
            (KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 condition)
              (KeinVerlaengertCode.single rfl))
            (braced_keinVerlaengert yes))
          (KeinVerlaengertCode.single rfl))
        (braced_keinVerlaengert no)
  | .retVoid _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel]
      exact KeinVerlaengertCode.single rfl
  | .letMutable _ _ written _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 value)
        (KeinVerlaengertCode.single rfl)
  | .directCall call => by
      simpa only [stmt, Fragment.mitScope_code] using call_keinVerlaengert call none
  | .bindDirect _ _ written _ call => by
      simpa only [stmt, Fragment.mitScope_code] using call_keinVerlaengert call (some written.type)
  | .whileBounded condition bound _ _ handler body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append
        (KeinVerlaengertCode.append
          (KeinVerlaengertCode.append
            (KeinVerlaengertCode.append
              (KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 bound)
                (KeinVerlaengertCode.single rfl))
              (ausdruck_keinVerlaengert 0 condition))
            (KeinVerlaengertCode.single rfl))
          (braced_keinVerlaengert body))
        (KeinVerlaengertCode.single rfl)
  | .forRange name _ lo hi _ _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append
        (KeinVerlaengertCode.append
          (KeinVerlaengertCode.append
            (KeinVerlaengertCode.append
              (KeinVerlaengertCode.append
                (KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 lo)
                  (ausdruck_keinVerlaengert 1 hi))
                (KeinVerlaengertCode.single rfl))
              (KeinVerlaengertCode.single rfl))
            (braced_keinVerlaengert body))
          (KeinVerlaengertCode.single rfl))
        (KeinVerlaengertCode.single rfl)
  | .tupleBind _ _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 value)
        (KeinVerlaengertCode.single rfl)
  | .assignField _ _ _ _ _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 value)
        (KeinVerlaengertCode.single rfl)
  | .letMutableValue _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 value)
        (KeinVerlaengertCode.single rfl)
  | .variantMatch value arms => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append
        (KeinVerlaengertCode.append (ausdruck_keinVerlaengert 0 value)
          (KeinVerlaengertCode.single rfl))
        (arms_keinVerlaengert arms)
  | .letOption _ _ _ _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append (option_keinVerlaengert 0 value)
        (KeinVerlaengertCode.single rfl)
  | .retOption _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append (option_keinVerlaengert 0 value)
        (KeinVerlaengertCode.single rfl)
  | .letRegion _ _ _ _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel]
      exact KeinVerlaengertCode.single rfl
  | .forever _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append (braced_keinVerlaengert body)
        (KeinVerlaengertCode.single rfl)
  | .access form => by
      simpa only [stmt, Fragment.mitScope_code] using access_keinVerlaengert form
  | .emit _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel]
      exact KeinVerlaengertCode.single rfl
  | .release _ _ _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, releaseFragment, Fragment.einzel]
      exact KeinVerlaengertCode.single rfl
  | .narrowElse source _ _ lower upper _ failure => by
      simpa only [stmt, Fragment.mitScope_code] using narrow_keinVerlaengert source lower upper failure

theorem block_keinVerlaengert {result before after}
    (tree : Block result before after) : KeinVerlaengertCode (block tree).code :=
  match tree with
  | .done => by
      simp only [block, Fragment.leer]
      exact KeinVerlaengertCode.nil
  | .step first rest => by
      simpa only [block, Fragment.anhaengen] using KeinVerlaengertCode.append
        (stmt_keinVerlaengert first) (block_keinVerlaengert rest)

theorem braced_keinVerlaengert {result before}
    (tree : BracedBlock result before) : KeinVerlaengertCode (bracedBlock tree).code :=
  match tree with
  | @BracedBlock.braces _ _ after body => by
      simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinVerlaengertCode.append (block_keinVerlaengert body)
        (KeinVerlaengertCode.single rfl)

theorem arms_keinVerlaengert {result scope allowed labels payloads}
    (tree : VariantArms result scope allowed labels payloads) :
    KeinVerlaengertCode (variantArms tree).body.code :=
  match tree with
  | .done => by
      simp only [variantArms, Fragment.leer]
      exact KeinVerlaengertCode.nil
  | .nullary _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code]
      exact KeinVerlaengertCode.append
        (KeinVerlaengertCode.append (braced_keinVerlaengert body)
          (KeinVerlaengertCode.single rfl))
        (arms_keinVerlaengert rest)
  | .payload _ _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code]
      exact KeinVerlaengertCode.append
        (KeinVerlaengertCode.append
          (KeinVerlaengertCode.append (braced_keinVerlaengert body)
            (KeinVerlaengertCode.single rfl))
          (KeinVerlaengertCode.single rfl))
        (arms_keinVerlaengert rest)
  | .wildcard body _ _ => by
      simpa only [variantArms] using braced_keinVerlaengert body
termination_by structural tree
end

/-- No global extension occurs in statement, block, braced block or arm code. -/
theorem KeinVerlaengertKopf :
    (∀ result before after (t : Stmt result before after), KeinVerlaengertCode (stmt t).code) ∧
    (∀ result before after (b : Block result before after), KeinVerlaengertCode (block b).code) ∧
    (∀ result before (b : BracedBlock result before), KeinVerlaengertCode (bracedBlock b).code) ∧
    (∀ result scope allowed labels payloads (a : VariantArms result scope allowed labels payloads),
      KeinVerlaengertCode (variantArms a).body.code) :=
  ⟨@stmt_keinVerlaengert, @block_keinVerlaengert, @braced_keinVerlaengert, @arms_keinVerlaengert⟩

/-- The measure prologue extends no global store. -/
theorem measurePrologue_keinVerlaengert (measure : Option (Measure scope)) :
    KeinVerlaengertCode (measurePrologue measure).code := by
  cases measure with
  | none => exact KeinVerlaengertCode.nil
  | some m =>
      simpa only [measurePrologue] using KeinVerlaengertCode.fragment_anhaengen
        (ausdruck_keinVerlaengert 0 m.expression)
        (KeinVerlaengertCode.single (b := .pruefeMass 0) rfl)

/-- A function's own code, including its measure prologue and final return,
     extends no global store. -/
theorem functionCode_keinVerlaengert {result} (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) :
    KeinVerlaengertCode (functionCode result measure body).code := by
  let q := (measurePrologue measure).anhaengen (bracedBlock body)
  have hq : KeinVerlaengertCode q.code := by
    dsimp only [q]
    exact KeinVerlaengertCode.fragment_anhaengen
      (measurePrologue_keinVerlaengert measure) (braced_keinVerlaengert body)
  have hp : KeinVerlaengertCode (q.anhaengen (.einzel .rueckVoid)).code := by
    exact KeinVerlaengertCode.fragment_anhaengen hq
      (KeinVerlaengertCode.single (b := Befehl.rueckVoid) rfl)
  simpa only [functionCode, Fragment.mitScope_code] using hp

/-- The commands of an async poll prologue extend no global store. -/
theorem asyncPollPrologue_keinVerlaengert (name : Identifier) (params : List (Ty .value)) (slot : Nat) :
    KeinVerlaengertCode (asyncPollPrologue name params slot) := by
  apply keinVerlaengert_vonListe
  intro b mem
  simp only [asyncPollPrologue, AsyncColdCall.pollCode, List.mem_append,
    List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Gabbro.Core.Ast.InternalState
