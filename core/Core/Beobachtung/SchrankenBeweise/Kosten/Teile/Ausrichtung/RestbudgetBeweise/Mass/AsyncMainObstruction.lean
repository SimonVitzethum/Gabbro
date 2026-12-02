/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/AsyncMainObstruction.lean
  Subject:   The async-main witness proposed for the mass-placement refutation
             halts at its own start and never saves a continuation under `main`.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.MassLage

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

def calleeName : Identifier :=
  keywordName 'g' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

def calleeOrdinary : directName calleeName :=
  directName_of_singleton (c := 'g') rfl

def callToCallee : DirectCall [] :=
  ⟨calleeName, calleeOrdinary, [⟨.bool, .trueLit⟩]⟩

def asyncMainArgs : Surface.AsyncFunctionArgs [] :=
  ⟨⟨mainName, mainName_direct, [], none,
    (fun _ h => (List.not_mem_nil h).elim), none,
    (.braces (.step (.directCall callToCallee) .done)),
    List.nodup_nil, (fun h => Bool.noConfusion h), none, FnVertrag.leer []⟩, rfl⟩

def syncCallee : Decl [] [] :=
  .function calleeName calleeOrdinary
    [⟨mainName, .bool, trivial, mainName_direct.1⟩]
    (some .bool) (by intro t h; cases List.mem_singleton.mp h; trivial) none
    (.braces (.step (.ret rfl .trueLit trivial) .done))
    (List.nodup_singleton _) (fun _ => rfl) none
    (FnVertrag.leer [⟨mainName, .bool, trivial, mainName_direct.1⟩])

/-- An async `main` whose body issues one ordinary call, followed by a
     synchronous callee with a kernel. -/
def asyncMainWitnessUnit : Ast.Unit :=
  ⟨[], UnitBody.step (Decl.asyncFunction asyncMainArgs)
    (UnitBody.step syncCallee UnitBody.done)⟩

/-- The async declaration contributes no synchronous kernel for `main`. -/
theorem asyncMainWitness_noKernel : findeKern asyncMainWitnessUnit.2 mainName = none := by
  dsimp only [asyncMainWitnessUnit, syncCallee]
  simp only [findeKern]
  split
  · rename_i same
    have eqn := beq_iff_eq.mp same
    have lengths := congrArg List.length eqn
    simp only [calleeName, mainName, keywordName, List.length_cons, List.length_nil] at lengths
    omega
  · rfl

/-- The frame after the two declaration headers of the witness have installed
     the function table, with the program counter at the `starte` instruction. -/
def asyncMainInstalled : Rahmen :=
  let code := (programm asyncMainWitnessUnit).code
  let installedMain := (code[0]?.getD Befehl.ende).auswerten (Rahmen.start [])
  (code[13]?.getD Befehl.ende).auswerten installedMain

/-- `starte main` on the installed witness halts: the async declaration
     registers the cold-frame layout as its sole parameter, which the entry
     argument preparation refuses. -/
theorem asyncMainWitness_starte_halts :
    ((Befehl.starte mainName).auswerten asyncMainInstalled).stopp.isSome = true := by
  rfl

/-- The halted start saves no continuation at all. -/
theorem asyncMainWitness_starte_noContinuation :
    ((Befehl.starte mainName).auswerten asyncMainInstalled).fortsetzungen = [] := by
  rfl

/-- The halted start never installs `main` as the active function name. -/
theorem asyncMainWitness_starte_noFunction :
    ((Befehl.starte mainName).auswerten asyncMainInstalled).funktion = none := by
  rfl

/-- No continuation produced by the witness start carries a function name. -/
theorem asyncMainWitness_starte_noNamedContinuation :
    ∀ k ∈ ((Befehl.starte mainName).auswerten asyncMainInstalled).fortsetzungen,
      ∀ name, k.funktion = some name → False := by
  rw [asyncMainWitness_starte_noContinuation]
  intro k mem
  cases mem

/-- The finite checker line does not by itself refuse the async-main witness:
     its open bound declaration passes the slack line. -/
def asyncMainWitnessBounds : UnitMitSchranken :=
  ⟨asyncMainWitnessUnit, Schrankendeklaration.leer⟩

theorem asyncMainWitness_slack :
    pruefeSchrankenEndlich asyncMainWitnessBounds [] Wirkungsklasse.kostenZeile = true := by
  rfl

end Gabbro.Core.Beobachtung
