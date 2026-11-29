/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypSprungCode.lean
  Subject:   Static jump targets of straight-line expression code: the code-shape
             fact `Ausdruckscode` bounds every emitted target and rules out back
             edges. No definition, model statement or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypSprungElab
public import Core.Ast.Program.Control
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The target bound and back-edge condition on a list of instructions. -/
def typCodeIntern (code : List Befehl) : Prop :=
  ∀ i b, code[i]? = some b →
    (∀ ziel ∈ typSprungZiele b i, ziel ≤ code.length) ∧ typRueckDistanz b i

theorem typSprungIntern_of_code {p : Fragment} (h : typCodeIntern p.code) :
    typSprungIntern p := h

private theorem typRahmenBei (i : Nat) : Rahmen := { Rahmen.start [] with pc := i }

private theorem typRahmenBeiTemp (i src : Nat) (bit : Bool) : Rahmen :=
  { Rahmen.start [] with pc := i,
    temp := Function.update (fun _ => none) src (some ⟨.bool, bit⟩) }

private theorem typRahmenBeiZaehler (i src : Nat) (bit : Bool) : Rahmen :=
  { typRahmenBeiTemp i src bit with
    zaehler := Function.update (fun _ => none) i (some 1) }

private theorem typRahmenBeiFor (i : Nat) (upper : Int) : Rahmen :=
  { (typRahmenBeiZaehler i 0 true) with
    lokale := [some ⟨.int 0 0, Zahl.literal (0 : Int)⟩],
    obergrenzen := Function.update (fun _ => none) i
      (some ⟨upper upper, Zahl.literal upper⟩) }

/-- Every target of an expression instruction stays inside the code, and an
    expression never emits a positive back edge. -/
theorem typCodeIntern_of_ausdruckscode (code : List Befehl) (hA : Ausdruckscode code) :
    typCodeIntern code := by
  intro i b hmem
  have hstep := hA i b hmem
  have hiLen : i < code.length := (List.getElem?_eq_some_iff.mp hmem).1
  have hback : typRueckDistanz b i := by
    cases b with
    | zurueckSprung d =>
        have hr := hstep.1
        simp only [Befehl.rueckweite, typRueckDistanz] at hr ⊢
        omega
    | forNaechster d index =>
        have hr := hstep.1
        simp only [Befehl.rueckweite, typRueckDistanz] at hr ⊢
        omega
    | _ => trivial
  refine ⟨?_, hback⟩
  intro ziel hz
  cases b with
  | springe d =>
      simp only [typSprungZiele, List.mem_singleton] at hz
      subst ziel
      have hs := hstep.2 (typRahmenBei i)
      simp only [Befehl.auswerten] at hs
      rcases hs with ⟨_, hle, _⟩ | hhalt
      · simp only [typRahmenBei, Rahmen.start] at hle
        omega
      · simp only [Rahmen.halt, typRahmenBei, Rahmen.start] at hhalt
        cases hhalt
  | springeWenn src when d =>
      simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hz
      rcases hz with hz | hz
      · subst ziel
        have hs := hstep.2 (typRahmenBeiTemp i src when)
        simp only [Befehl.auswerten] at hs
        have ht : ((typRahmenBeiTemp i src when).temp src).bind alsBoolean = some when := by
          simp only [typRahmenBeiTemp, Function.update_self, alsBoolean, Option.bind_some]
        rw [if_pos ht] at hs
        rcases hs with ⟨_, hle, _⟩ | hhalt
        · simp only [typRahmenBeiTemp, Rahmen.start] at hle
          omega
        · simp only [Rahmen.halt, typRahmenBeiTemp, Rahmen.start] at hhalt
          cases hhalt
      · subst ziel
        have hs := hstep.2 (typRahmenBeiTemp i src (!when))
        simp only [Befehl.auswerten] at hs
        have ht : ¬ ((typRahmenBeiTemp i src (!when)).temp src).bind alsBoolean = some when := by
          simp only [typRahmenBeiTemp, Function.update_self, alsBoolean, Option.bind_some,
            Bool.not_eq_eq_eq_not]
          exact Bool.not_eq_not_self when
        rw [if_neg ht] at hs
        rcases hs with ⟨_, hle, _⟩ | hhalt
        · simp only [typRahmenBeiTemp, Rahmen.start] at hle
          omega
        · simp only [Rahmen.halt, typRahmenBeiTemp, Rahmen.start] at hhalt
          cases hhalt
  | whileTest src exit handler =>
      simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hz
      rcases hz with hz | hz
      · subst ziel
        have hs := hstep.2 (typRahmenBeiTemp i src false)
        simp only [Befehl.auswerten] at hs
        rcases hs with ⟨_, hle, _⟩ | hhalt
        · simp only [Rahmen.pass, typRahmenBeiTemp, Rahmen.start, Bool.not_false,
          if_false] at hle
          omega
        · simp only [Rahmen.halt] at hhalt
          cases hhalt
      · subst ziel
        have hs := hstep.2 (typRahmenBeiZaehler i src true)
        simp only [Befehl.auswerten] at hs
        rcases hs with ⟨_, hle, _⟩ | hhalt
        · simp only [Rahmen.pass, typRahmenBeiZaehler, typRahmenBeiTemp, Rahmen.start,
          Function.update_self, Bool.not_true, if_true] at hle
          omega
        · simp only [Rahmen.halt] at hhalt
          cases hhalt
  | forTest exit handler =>
      simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hz
      rcases hz with hz | hz
      · subst ziel
        have hs := hstep.2 (typRahmenBeiFor i 0)
        simp only [Befehl.auswerten, Id.run] at hs
        rcases hs with ⟨_, hle, _⟩ | hhalt
        · simp only [Rahmen.pass, typRahmenBeiFor, typRahmenBeiZaehler, typRahmenBeiTemp,
          Rahmen.start, List.head?_cons, Function.update_self, Bool.not_false, if_false] at hle
          omega
        · simp only [Rahmen.halt] at hhalt
          cases hhalt
      · subst ziel
        have hs := hstep.2 (typRahmenBeiFor i 1)
        simp only [Befehl.auswerten, Id.run] at hs
        rcases hs with ⟨_, hle, _⟩ | hhalt
        · simp only [Rahmen.pass, typRahmenBeiFor, typRahmenBeiZaehler, typRahmenBeiTemp,
          Rahmen.start, List.head?_cons, Function.update_self, Bool.not_true, if_true] at hle
          omega
        · simp only [Rahmen.halt] at hhalt
          cases hhalt
  | zurueckSprung d =>
      simp only [typSprungZiele, List.mem_singleton] at hz
      subst ziel
      simp only [typRueckDistanz] at hback
      omega
  | forNaechster d index =>
      simp only [typSprungZiele, List.mem_singleton] at hz
      subst ziel
      simp only [typRueckDistanz] at hback
      omega
  | _ => simp only [typSprungZiele, List.not_mem_nil] at hz

theorem typExprIntern (slot : Nat) (tree : Expr scope type) :
    typSprungIntern (expr slot tree) := by
  apply typSprungIntern_of_code
  exact typCodeIntern_of_ausdruckscode (expr slot tree).code (expr_ausdruckscode slot tree)

end Gabbro.Core.Ast.InternalState
