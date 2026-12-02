/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/KopfAsyncLuecke.lean
  Subject:   The static header-to-kernel premise of the mass placement proof
             fails for asynchronous function declarations.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.KeinGemessenKopf

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- An asynchronous function declaration emits a definition header, but its
    name has no synchronous kernel. Hence a definition head in the installed
    program need not be a declared kernel. -/
theorem kopfFindeKern_asyncLuecke :
    ¬ (∀ (u : Ast.Unit) (d : Nat) name ps res g skip m calls eff,
        (programm u).code[d]? = some (Befehl.definiere name ps res g skip m calls eff) →
        ∃ kern : FunktionsKern, findeKern u.2 name = some kern) := by
  intro all
  let name : Identifier := keywordName 'f' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let args : Surface.AsyncFunctionArgs [] := ⟨⟨name, directName_of_singleton rfl, [], none,
    (fun _ h => (List.not_mem_nil h).elim), none, .braces .done, List.nodup_nil,
    (fun h => Bool.noConfusion h), none, FnVertrag.leer []⟩, rfl⟩
  let params : List (Ty .value) := args.1.parameters.map fun p => (Parameter.written p).type
  let poll := asyncPollBody args.1.name params (functionCode args.1.result none args.1.body)
  let header := asyncFunctionHeader args.1.name params
    (writtenResult args.1.result) 0 (declaredEffects args.1.effects) poll
  let u : Ast.Unit := ⟨[], UnitBody.step (Decl.asyncFunction args) UnitBody.done⟩
  have atHead : (programm u).code[0]? = some header := by
    dsimp only [params, poll, header]
    simp only [programm, u, Fragment.anhaengen, Fragment.mitScope_code, unitBody,
      decl, Fragment.einzel, asyncFunctionFragment, List.nil_append, List.cons_append,
      List.getElem?_cons_zero, List.length_nil]
  obtain ⟨name, ps, res, g, skip, m, calls, eff, bEq⟩ : ∃ name ps res g skip m calls eff,
      header = Befehl.definiere name ps res g skip m calls eff := by
    simp only [header, asyncFunctionHeader, Fragment.functionHeader]
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  have atDef : (programm u).code[0]? = some (Befehl.definiere name ps res g skip m calls eff) := by
    rw [atHead, bEq]
  obtain ⟨kern, found⟩ := all u 0 name ps res g skip m calls eff atDef
  have noKern : findeKern u.2 name = none := by
    simp only [u, findeKern]
  rw [noKern] at found
  cases found

end Gabbro.Core.Beobachtung
