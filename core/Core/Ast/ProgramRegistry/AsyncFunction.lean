module

public import Core.Ast.Semantik.Formbeweise

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog Waechter

theorem asyncFunction_am_ort (scope : Scope) : (asyncFunctionForm scope).RegelAmOrt :=
  fun _ => rfl

/-- Registration skips the poll code and retains the caller's local state.
    The registered entry takes a private frame and leads to the typed body. -/
def AsyncFunctionRegistrationAussage : Prop :=
  ∀ (scope : Scope) (args : Surface.AsyncFunctionArgs scope) (frame : Rahmen),
    let form := asyncFunctionForm scope
    let params := args.1.parameters.map (fun p => (Parameter.written p).type)
    let body := functionCode args.1.result none args.1.body
    let poll := asyncPollBody args.1.name params body
    let next := (form.befehl args).auswerten frame
    next.pc = frame.pc + (form.fragment args).code.length ∧
    next.lokale = frame.lokale ∧ next.temp = frame.temp ∧ next.fortsetzungen = frame.fortsetzungen ∧
    poll.code.drop 8 = body.code ∧
    ∃ entry : Funktion,
      next.funktionen = entry :: frame.funktionen ∧ entry.name = args.1.name ∧
      entry.adresse = frame.pc + 1 ∧
      entry.parameter = [(AsyncColdCall.ofParameters args.1.name params).layout.type] ∧
      entry.result = writtenResult args.1.result

theorem asyncFunctionRegistration : AsyncFunctionRegistrationAussage := by
  intro scope args frame
  exact ⟨rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem asyncFunction_erfuellbar : AsyncFunctionErfuellbarAussage := by
  intro platform start
  let name : Identifier := keywordName 'f' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)
  let args : Surface.AsyncFunctionArgs [] := ⟨⟨name, directName_of_singleton rfl, [], none,
    (fun _ h => (List.not_mem_nil h).elim), none, .braces .done, List.nodup_nil,
    (fun h => Bool.noConfusion h), none, Gabbro.Core.Ast.FnVertrag.leer []⟩, rfl⟩
  let form := asyncFunctionForm []
  let s := (I.startzustand (form.einheit platform args) start).2
  exact ⟨args, form.erfuellbar_aus_erreichbar platform start args s .start
    (form.realisiert (asyncFunction_am_ort []) platform args s rfl rfl rfl rfl)
    (fun _ impossible => by cases impossible)⟩

def asyncFunctionDeclEntry : RegistryEntry ``Decl.asyncFunction (declSchema ``Decl.asyncFunction) := by
  rw [declSchema,
    if_neg (differentLabels (a := "asyncFunction") (b := "constant") (by intro h; simp only [String.reduceEq] at h)),
    if_neg (differentLabels (a := "asyncFunction") (b := "function") (by intro h; simp only [String.reduceEq] at h)),
    if_neg (differentLabels (a := "asyncFunction") (b := "record") (by intro h; simp only [String.reduceEq] at h)),
    if_neg (differentLabels (a := "asyncFunction") (b := "tagged") (by intro h; simp only [String.reduceEq] at h)),
    if_neg (differentLabels (a := "asyncFunction") (b := "table") (by intro h; simp only [String.reduceEq] at h)),
    if_neg (differentLabels (a := "asyncFunction") (b := "effectGroup") (by intro h; simp only [String.reduceEq] at h)),
    if_neg (differentLabels (a := "asyncFunction") (b := "environment") (by intro h; simp only [String.reduceEq] at h)),
    if_pos rfl]
  exact Quellform.eintrag asyncFunctionForm AsyncFunctionErfuellbarAussage ``Decl.asyncFunction
    Surface.asyncFunction_entry asyncFunction_am_ort
    (fun _ a => decl_keine_invarianten (.asyncFunction a)) asyncFunction_erfuellbar

end Gabbro.Core.Ast.Semantik
