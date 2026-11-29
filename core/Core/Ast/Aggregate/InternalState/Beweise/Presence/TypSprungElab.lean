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
  rw [quellScopeAt_mitScope hiLt]
  have hzEqLen : ziel = p.code.length := by
    simpa only [Fragment.mitScope_code] using hzEnd
  have hpEnd := hp i cmd hmem ziel hz hzEqLen
  cases hqi : p.quellScopeAt i with
  | none =>
      simp only [hqi, Option.none_or, Option.some_or]
  | some S =>
      simpa only [hqi, Option.some_or] using hpEnd

/-- The commands whose executable target is carried by `typSprungZiele`. -/
def typIstZielbefehl : Befehl → Bool
  | .springe .. | .springeWenn .. | .zurueckSprung .. | .whileTest ..
  | .forTest .. | .forNaechster .. => true
  | _ => false

/-- A local-free jump whose executable target is listed reaches the same source
    scope. This is the premise `typLageSprung` in TypRuf expects, for each jump
    command, once the whole-program `typSprungOK` is available. -/
theorem typSprungZielPC (p : Fragment) (hOK : typSprungOK p)
    {i : Nat} {b : Befehl} (hmem : p.code[i]? = some b)
    (r : Rahmen) (live : Nat → Bool) (hpc : r.pc = i)
    (ok : (b.auswerten r live).stopp = none)
    (hjump : typIstZielbefehl b = true) :
    p.quellScopeAt (b.auswerten r live).pc = p.quellScopeAt r.pc := by
  have reach (hz : (b.auswerten r live).pc ∈ typSprungZiele b i) :
      p.quellScopeAt (b.auswerten r live).pc = p.quellScopeAt r.pc := by
    have h := hOK i b hmem ((b.auswerten r live).pc) hz
    simpa only [Option.or_none, hpc] using h
  cases b with
  | springe distance =>
      apply reach
      simp only [Befehl.auswerten, typSprungZiele, List.mem_singleton, hpc]
  | springeWenn src when distance =>
      apply reach
      simp only [Befehl.auswerten, typSprungZiele, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, hpc]
      split <;> simp
  | zurueckSprung distance =>
      apply reach
      simp only [Befehl.auswerten, typSprungZiele, List.mem_singleton, hpc]
  | whileTest src exit handler =>
      apply reach
      simp only [Befehl.auswerten] at ok ⊢
      cases ht : (r.temp src).bind alsBoolean with
      | none =>
          rw [ht] at ok
          simp only [Rahmen.halt, reduceCtorEq] at ok
      | some test =>
          simp only [ht, Id.run, typSprungZiele, List.mem_cons, List.mem_singleton,
            List.not_mem_nil, or_false, hpc]
          unfold Rahmen.pass at ⊢ ok
          cases test
          · simp only [Bool.not_false, if_true]
            omega
          · simp only [Bool.not_true, if_false]
            cases hc : r.zaehler r.pc with
            | none =>
                rw [ht, hc] at ok
                simp only [Bool.not_true, Bool.false_eq_true, if_false, Rahmen.halt,
                  reduceCtorEq] at ok
            | some n =>
                cases n with
                | zero =>
                    rw [ht, hc] at ok
                    simp only [Bool.not_true, Bool.false_eq_true, if_false, Rahmen.halt,
                      reduceCtorEq] at ok
                | succ n =>
                    simp only [hc, Bool.not_true, Bool.false_eq_true, if_false]
                    omega
  | forTest exit handler =>
      apply reach
      simp only [Befehl.auswerten, Id.run] at ok ⊢
      dsimp at ok ⊢
      cases hc : r.lokale.head?.join.bind alsGanzzahl with
      | none =>
          rw [hc] at ok
          simp only [Rahmen.halt, reduceCtorEq] at ok
      | some current =>
          simp only [hc]
          cases hu : r.obergrenzen r.pc with
          | none =>
              rw [hc, hu] at ok
              simp only [Rahmen.halt, reduceCtorEq] at ok
          | some upper =>
              simp only [hu]
              unfold Rahmen.pass at ⊢ ok
              by_cases less : current.zahl.wert < upper.zahl.wert
              · have hdec : decide (current.zahl.wert < upper.zahl.wert) = true :=
                  decide_eq_true less
                simp only [hdec, Bool.not_true, if_false, typSprungZiele, List.mem_cons,
                  List.mem_singleton, List.not_mem_nil, or_false, hpc]
                cases hz : r.zaehler r.pc with
                | none =>
                    rw [hc, hu, hz] at ok
                    simp only [Rahmen.halt, reduceCtorEq] at ok
                | some n =>
                    cases n with
                    | zero =>
                        rw [hc, hu, hz] at ok
                        simp only [hdec, Bool.not_true, if_false, Rahmen.halt,
                          reduceCtorEq] at ok
                    | succ n =>
                        simp
                        omega
              · have hdec : decide (current.zahl.wert < upper.zahl.wert) = false :=
                  decide_eq_false less
                simp only [hdec, Bool.not_false, if_true, typSprungZiele, List.mem_cons,
                  List.mem_singleton, List.not_mem_nil, or_false, hpc]
                omega
  | forNaechster back index =>
      apply reach
      simp only [Befehl.auswerten, Id.run] at ok ⊢
      dsimp at ok ⊢
      cases hc : r.lokale.head?.join.bind alsGanzzahl with
      | none =>
          rw [hc] at ok
          simp only [Rahmen.halt, reduceCtorEq] at ok
      | some current =>
          simp only [hc]
          cases hv : wertIn index (Ganzzahl.pack ⟨current.zahl.wert + 1, current.zahl.wert + 1,
              Zahl.literal (current.zahl.wert + 1)⟩) with
          | none =>
              rw [hc, hv] at ok
              simp only [Rahmen.halt, reduceCtorEq] at ok
          | some v =>
              simp only [hv, typSprungZiele, List.mem_singleton, hpc]
              omega
  | _ => simp only [typIstZielbefehl, Bool.false_eq_true] at hjump

end Gabbro.Core.Ast.InternalState
