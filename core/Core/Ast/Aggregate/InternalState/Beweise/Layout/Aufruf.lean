/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Aufruf.lean
  Subject:   The continuation that a direct call saves resumes one position
             after the call with the caller's locals and the declared result
             binding. Its height is the height of the enclosing source scope.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Transport

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The continuation that a successful call pushes, spelled out at the caller's
    position. Its fields are exactly those stored by `Rahmen.ruf`. -/
def KontVonRuf (frame : Rahmen) (bind : Option (Ty .value)) : Fortsetzung :=
  ⟨frame.pc + 1, frame.temp, frame.lokale, frame.zaehler, frame.obergrenzen,
    frame.funktion, frame.mass, bind⟩

/-- A successful call leaves precisely the spelled-out continuation on top of
    the stack; every refusal keeps the old stack and halts. -/
theorem ruf_fortsetzungen (frame : Rahmen) (name : Identifier)
    (sources : List (Ty .value)) (bind : Option (Ty .value))
    (ok : (frame.ruf name sources bind).stopp = none) :
    (frame.ruf name sources bind).fortsetzungen =
      KontVonRuf frame bind :: frame.fortsetzungen := by
  unfold Rahmen.ruf at ok ⊢
  cases hc : Funktion.finde frame.funktionen name with
  | none =>
      simp only [hc, Id.run, Rahmen.halt, reduceCtorEq] at ok
  | some callee =>
      simp only [hc, Id.run, KontVonRuf] at ok ⊢
      cases ha : frame.rufArgumente 0 sources callee.parameter with
      | none =>
          simp only [ha, Rahmen.halt, reduceCtorEq] at ok
      | some args =>
          simp only [ha] at ok ⊢
          cases hbind : bind with
          | none =>
              simp only [hbind, Id.run] at ok ⊢
              split at ok
              · simp only [Rahmen.halt, reduceCtorEq] at ok
              · rename_i hcond
                simp only [hcond] at ok ⊢
                rfl
          | some target =>
              simp only [hbind, Id.run] at ok ⊢
              cases hres : callee.result with
              | none =>
                  simp only [hres, Rahmen.halt, reduceCtorEq] at ok
              | some source =>
                  simp only [hres] at ok ⊢
                  split at ok
                  · simp only [Rahmen.halt, reduceCtorEq] at ok
                  · split at ok
                    · simp only [Rahmen.halt, reduceCtorEq] at ok
                    · rename_i hcond1 hcond2
                      simp only [hcond1, hcond2] at ok ⊢
                      rfl

/-- The call fragment ends with its single `rufe` instruction. -/
theorem stmt_directCall_code_laenge {result : Option (Ty .value)} {before : Scope}
    (call : DirectCall before) :
    (stmt (result := result) (.directCall call)).code.length =
      (argsCode 0 call.args).code.length + 1 := by
  simp only [stmt, callCode, callInstruction, Fragment.mitScope_code, Fragment.anhaengen,
    Fragment.einzel, List.length_append, List.length_cons, List.length_nil]

theorem stmt_bindDirect_code_laenge {result : Option (Ty .value)} {before : Scope}
    (name : Identifier) (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name)
    (written : WrittenType) (valid : written.valid before) (call : DirectCall before) :
    (stmt (result := result) (.bindDirect name ordinary written valid call)).code.length =
      (argsCode 0 call.args).code.length + 1 := by
  simp only [stmt, callCode, callInstruction, Fragment.mitScope_code, Fragment.anhaengen,
    Fragment.einzel, List.length_append, List.length_cons, List.length_nil]

/-- A discarded direct call saves a continuation whose resume position is the
    end of its statement fragment. The height there is the caller's height at
    the call site: the call adds no local. -/
theorem rufe_kont_gerichtet_directCall {result : Option (Ty .value)} {before : Scope}
    (call : DirectCall before) {pc0 : Nat} {r : Rahmen}
    (hpc : r.pc = pc0 + (argsCode 0 call.args).code.length)
    (hlocal : r.lokale.length = before.length)
    (ok : (r.ruf call.name (call.args.map Sigma.fst) none).stopp = none) :
    let i := (argsCode 0 call.args).code.length
    let p := stmt (result := result) (.directCall call)
    let k := KontVonRuf r none
    k.pc = pc0 + i + 1 ∧ k.lokale = r.lokale ∧ k.eingang = none ∧
    (i + 1 < p.code.length → ∀ S, p.quellScopeAt (i + 1) = some S →
      k.lokale.length + (if k.eingang.isSome then 1 else 0) = S.length) ∧
    (i + 1 = p.code.length →
      k.lokale.length + (if k.eingang.isSome then 1 else 0) = before.length) := by
  dsimp only
  have hlen : (stmt (result := result) (.directCall call)).code.length =
      (argsCode 0 call.args).code.length + 1 := stmt_directCall_code_laenge call
  unfold KontVonRuf
  simp only [Option.isSome, Bool.false_eq_true, if_false, Nat.add_zero]
  refine ⟨?_, trivial, trivial, ?_, ?_⟩
  · omega
  · intro hi S found
    omega
  · intro hend
    exact hlocal

/-- A bound direct call saves a continuation whose resume height includes the
    written result binding: the enclosing scope grows by exactly that binding. -/
theorem rufe_kont_gerichtet_bindDirect {result : Option (Ty .value)} {before : Scope}
    (name : Identifier) (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name)
    (written : WrittenType) (valid : written.valid before) (call : DirectCall before)
    {pc0 : Nat} {r : Rahmen}
    (hpc : r.pc = pc0 + (argsCode 0 call.args).code.length)
    (hlocal : r.lokale.length = before.length)
    (ok : (r.ruf call.name (call.args.map Sigma.fst) (some written.type)).stopp = none) :
    let i := (argsCode 0 call.args).code.length
    let p := stmt (result := result) (.bindDirect name ordinary written valid call)
    let k := KontVonRuf r (some written.type)
    k.pc = pc0 + i + 1 ∧ k.lokale = r.lokale ∧ k.eingang = some written.type ∧
    (i + 1 < p.code.length → ∀ S, p.quellScopeAt (i + 1) = some S →
      k.lokale.length + (if k.eingang.isSome then 1 else 0) = S.length) ∧
    (i + 1 = p.code.length →
      k.lokale.length + (if k.eingang.isSome then 1 else 0) =
        (written.binding name false false :: before).length) := by
  dsimp only
  have hlen : (stmt (result := result)
      (.bindDirect name ordinary written valid call)).code.length =
      (argsCode 0 call.args).code.length + 1 :=
    stmt_bindDirect_code_laenge name ordinary written valid call
  unfold KontVonRuf
  simp only [Option.isSome, if_true, Nat.add_one]
  refine ⟨?_, trivial, trivial, ?_, ?_⟩
  · omega
  · intro hi S found
    omega
  · intro hend
    simp only [List.length_cons]
    omega

/-- A successful discarded call keeps the continuation invariant: the new
    continuation is the one carried by the lemma above, the old ones are
    unchanged. -/
theorem contOK_nach_rufe_directCall {result : Option (Ty .value)} {before : Scope}
    (call : DirectCall before) {pc0 : Nat} {r : Rahmen}
    (hpc : r.pc = pc0 + (argsCode 0 call.args).code.length)
    (hlocal : r.lokale.length = before.length)
    (hold : ContOK (stmt (result := result) (.directCall call)) pc0 before.length r)
    (ok : (r.ruf call.name (call.args.map Sigma.fst) none).stopp = none) :
    ContOK (stmt (result := result) (.directCall call)) pc0 before.length
      (r.ruf call.name (call.args.map Sigma.fst) none) := by
  unfold ContOK
  rw [ruf_fortsetzungen r call.name (call.args.map Sigma.fst) none ok]
  intro k hk j hj
  cases hk with
  | head =>
      obtain ⟨hpcl, _, _, inside, heightEnd⟩ :=
        rufe_kont_gerichtet_directCall (result := result) call hpc hlocal ok
      have hj' : j = (argsCode 0 call.args).code.length + 1 := by omega
      subst j
      exact ⟨inside, heightEnd⟩
  | tail _ hkold => exact hold k hkold j hj

/-- The corresponding preservation for a bound direct call. -/
theorem contOK_nach_rufe_bindDirect {result : Option (Ty .value)} {before : Scope}
    (name : Identifier) (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name)
    (written : WrittenType) (valid : written.valid before) (call : DirectCall before)
    {pc0 : Nat} {r : Rahmen}
    (hpc : r.pc = pc0 + (argsCode 0 call.args).code.length)
    (hlocal : r.lokale.length = before.length)
    (hold : ContOK (stmt (result := result) (.bindDirect name ordinary written valid call))
      pc0 (written.binding name false false :: before).length r)
    (ok : (r.ruf call.name (call.args.map Sigma.fst) (some written.type)).stopp = none) :
    ContOK (stmt (result := result) (.bindDirect name ordinary written valid call))
      pc0 (written.binding name false false :: before).length
      (r.ruf call.name (call.args.map Sigma.fst) (some written.type)) := by
  unfold ContOK
  rw [ruf_fortsetzungen r call.name (call.args.map Sigma.fst) (some written.type) ok]
  intro k hk j hj
  cases hk with
  | head =>
      obtain ⟨hpcl, _, _, inside, heightEnd⟩ :=
        rufe_kont_gerichtet_bindDirect (result := result) name ordinary written valid call
          hpc hlocal ok
      have hj' : j = (argsCode 0 call.args).code.length + 1 := by omega
      subst j
      exact ⟨inside, heightEnd⟩
  | tail _ hkold => exact hold k hkold j hj

end Gabbro.Core.Ast.InternalState
