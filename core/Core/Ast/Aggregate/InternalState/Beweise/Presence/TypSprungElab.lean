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
  have reach (ziel : Nat) (hz : ziel ∈ typSprungZiele b i) :
      p.quellScopeAt (b.auswerten r live).pc = p.quellScopeAt r.pc := by
    have h := hOK i b hmem ziel hz
    rw [show (b.auswerten r live).pc = ziel by rfl]
    simpa only [Option.or_none, hpc] using h
  cases b with
  | springe distance =>
      simp only [Befehl.auswerten, hpc]
      apply reach
      simp only [typSprungZiele, List.mem_singleton]
  | springeWenn src when distance =>
      simp only [Befehl.auswerten, hpc]
      split
      · apply reach
        simp only [typSprungZiele, List.mem_cons, List.mem_singleton]
      · apply reach
        simp only [typSprungZiele, List.mem_cons, List.mem_singleton]
  | zurueckSprung distance =>
      simp only [Befehl.auswerten, hpc]
      apply reach
      simp only [typSprungZiele, List.mem_singleton]
  | whileTest src exit handler =>
      simp only [Befehl.auswerten] at ok ⊢
      cases ht : (r.temp src).bind alsBoolean with
      | none => simp only [ht, Rahmen.halt, reduceCtorEq] at ok
      | some test =>
          simp only [ht, Id.run]
          unfold Rahmen.pass
          cases test <;> simp only [Bool.not_true, Bool.not_false, if_true, if_false]
          · apply reach
            simp only [typSprungZiele, List.mem_cons, List.mem_singleton]
          · cases hc : r.zaehler r.pc with
            | none => simp only [hc, Rahmen.halt, reduceCtorEq] at ok
            | some n =>
                cases n with
                | zero => simp only [hc, Rahmen.halt, reduceCtorEq] at ok
                | succ n =>
                    apply reach
                    simp only [typSprungZiele, List.mem_cons, List.mem_singleton]
  | forTest exit handler =>
      simp only [Befehl.auswerten, Id.run] at ok ⊢
      cases hc : r.lokale.head?.join.bind alsGanzzahl with
      | none => simp only [hc, Rahmen.halt, reduceCtorEq] at ok
      | some current =>
          simp only [hc]
          cases hu : r.obergrenzen r.pc with
          | none => simp only [hu, Rahmen.halt, reduceCtorEq] at ok
          | some upper =>
              simp only [hu]
              unfold Rahmen.pass
              by_cases less : current.zahl.wert < upper.zahl.wert
              · have hdec : decide (current.zahl.wert < upper.zahl.wert) = true := decide_eq_true less
                simp only [hdec, Bool.not_true, if_true]
                cases hz : r.zaehler r.pc with
                | none => simp only [hz, Rahmen.halt, reduceCtorEq] at ok
                | some n =>
                    cases n with
                    | zero => simp only [hz, Rahmen.halt, reduceCtorEq] at ok
                    | succ n =>
                        apply reach
                        simp only [typSprungZiele, List.mem_cons, List.mem_singleton]
              · have hdec : decide (current.zahl.wert < upper.zahl.wert) = false := decide_eq_false less
                simp only [hdec, Bool.not_false, if_false]
                apply reach
                simp only [typSprungZiele, List.mem_cons, List.mem_singleton]
  | forNaechster back index =>
      simp only [Befehl.auswerten, Id.run] at ok ⊢
      cases hc : r.lokale.head?.join.bind alsGanzzahl with
      | none => simp only [hc, Rahmen.halt, reduceCtorEq] at ok
      | some current =>
          simp only [hc]
          cases hv : wertIn index (Ganzzahl.pack ⟨current.zahl.wert + 1, current.zahl.wert + 1,
              Zahl.literal (current.zahl.wert + 1)⟩) with
          | none => simp only [hv, Rahmen.halt, reduceCtorEq] at ok
          | some v =>
              simp only [hv]
              apply reach
              simp only [typSprungZiele, List.mem_singleton]
  | _ => simp only [typIstZielbefehl, Bool.false_eq_true] at hjump

end Gabbro.Core.Ast.InternalState
