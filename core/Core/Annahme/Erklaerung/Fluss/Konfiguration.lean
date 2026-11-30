/-
  File:      core/Core/Annahme/Erklaerung/Fluss/Konfiguration.lean
  Subject:   A refusal under compile-time selection carries the failing configuration.

  PERFECT-MODEL §3.2 defines acceptance under compile-time selection as `AcceptedAllConfigs`:
  every declared configuration resolves the unit to an accepted one. When that conjunction is
  false, the checker reports a concrete configuration whose selected unit is refused. This module
  states that explanation, gives the decision procedure that delivers the configuration, proves
  it sound and complete over the finite declared list, and shows the premise bundle is inhabited.
-/
module

public import Core.Ast.LowLevel.Auswahl.Beweise

@[expose] public section

namespace Gabbro.Core.Annahme.Erklaerung.Fluss

open Gabbro.Core.Ast.LowLevel.Auswahl

/-- A witness explains a failed configuration: the configuration is declared by the unit and
    the unit resolved at it is not accepted. -/
def ExplainsConfig {α : Type} (acc : α → Prop) (E : SelUnit α) (c : Config) : Prop :=
  c ∈ Configs E ∧ ¬ acc (E.at c)

/-- Search the declared configurations in order and return the first whose selected unit is
    refused. The search is structural over the finite list; no compiler is run. -/
def findFailingConfigIn {α : Type} (acc : α → Prop) [DecidablePred acc]
    (E : SelUnit α) : List Config → Option Config
  | [] => none
  | c :: cs => if acc (resolveAt E.tree c) then findFailingConfigIn acc E cs else some c

/-- The search over the unit's declared configurations. -/
def findFailingConfig {α : Type} (acc : α → Prop) [DecidablePred acc]
    (E : SelUnit α) : Option Config := findFailingConfigIn acc E E.configs

/-- The search never invents a configuration: whatever it returns is declared and refused. -/
theorem findFailingConfigIn_sound {α : Type} (acc : α → Prop) [DecidablePred acc]
    (E : SelUnit α) : ∀ cs : List Config,
    findFailingConfigIn acc E cs = some c → c ∈ cs ∧ ¬ acc (resolveAt E.tree c) := by
  intro cs
  induction cs with
  | nil =>
      intro h
      simp only [findFailingConfigIn] at h
      cases h
  | cons d ds ih =>
      intro h
      by_cases hd : acc (resolveAt E.tree d)
      · simp only [findFailingConfigIn, if_pos hd] at h
        rcases ih h with ⟨mem, bad⟩
        exact ⟨List.mem_cons_of_mem d mem, bad⟩
      · simp only [findFailingConfigIn, if_neg hd] at h
        cases h
        exact ⟨List.mem_cons_self, hd⟩

/-- If some declared configuration is refused, the search finds one. -/
theorem findFailingConfigIn_complete {α : Type} (acc : α → Prop) [DecidablePred acc]
    (E : SelUnit α) : ∀ cs : List Config,
    (∃ c ∈ cs, ¬ acc (resolveAt E.tree c)) → ∃ c, findFailingConfigIn acc E cs = some c := by
  intro cs
  induction cs with
  | nil =>
      intro h
      rcases h with ⟨c, hc, _⟩
      simp only [List.not_mem_nil] at hc
  | cons d ds ih =>
      intro h
      by_cases hd : acc (resolveAt E.tree d)
      · simp only [findFailingConfigIn, if_pos hd]
        apply ih
        rcases h with ⟨c, hc, bad⟩
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact (bad hd).elim
        · exact ⟨c, hc, bad⟩
      · exact ⟨d, by simp only [findFailingConfigIn, if_neg hd]⟩

/-- Soundness of the packaged search. -/
theorem findFailingConfig_sound {α : Type} (acc : α → Prop) [DecidablePred acc]
    (E : SelUnit α) {c : Config} :
    findFailingConfig acc E = some c → ExplainsConfig acc E c := by
  intro h
  exact findFailingConfigIn_sound acc E E.configs h

/-- Completeness of the packaged search. -/
theorem findFailingConfig_complete {α : Type} (acc : α → Prop) [DecidablePred acc]
    (E : SelUnit α) :
    (∃ c ∈ E.configs, ¬ acc (resolveAt E.tree c)) →
      ∃ c, findFailingConfig acc E = some c := by
  exact findFailingConfigIn_complete acc E E.configs

/-- Every refusal of a selected unit is explained: the checker's reported configuration is
    declared and the unit resolved at it is refused. This is `checker_explains` restricted to
    the compile-time-selection refusal; the other refusal kinds are outside this slice. -/
def ExplainsConfigAussage {α : Type} (acc : α → Prop) [DecidablePred acc] : Prop :=
  ∀ (E : SelUnit α), ¬ AcceptedAllConfigs acc E →
    ∃ c : Config, findFailingConfig acc E = some c ∧ ExplainsConfig acc E c

theorem explains_config {α : Type} (acc : α → Prop) [DecidablePred acc] :
    ExplainsConfigAussage acc := by
  intro E h
  have hbad : ∃ c ∈ E.configs, ¬ acc (resolveAt E.tree c) := by
    classical
    change ¬ (∀ c ∈ Configs E, acc (E.at c)) at h
    rcases (Classical.not_forall.mp h) with ⟨c, hc⟩
    rcases (Classical.not_imp.mp hc) with ⟨hmem, hbadc⟩
    exact ⟨c, hmem, hbadc⟩
  rcases findFailingConfig_complete acc E hbad with ⟨c, hc⟩
  exact ⟨c, hc, findFailingConfig_sound acc E hc⟩

/-- The refusal premise bundle is inhabited: a unit whose only declared configuration selects
    a refused value, with the decision procedure delivering exactly that configuration. -/
def ExplainsConfigErfuellbarAussage : Prop :=
  ∃ (E : SelUnit Bool) (c : Config),
    findFailingConfig (fun b : Bool => b) E = some c ∧
      ExplainsConfig (fun b : Bool => b) E c ∧ ¬ AcceptedAllConfigs (fun b : Bool => b) E

theorem explainsConfig_erfuellbar : ExplainsConfigErfuellbarAussage := by
  let c : Config := fun _ => .bool true
  let E : SelUnit Bool :=
    { flags := []
      configs := [c]
      configsWf := by
        intro c' hc'
        simp only [List.mem_singleton] at hc'
        subst c'
        intro f hf
        simp only [List.not_mem_nil] at hf
      tree := .leaf false }
  refine ⟨E, c, ?_, ?_, ?_⟩
  · rfl
  · exact findFailingConfig_sound (fun b : Bool => b) E rfl
  · intro h
    have h' := h c (by simp only [E, Configs, List.mem_singleton])
    simp only [E, SelUnit.at, resolveAt] at h'
    cases h'

/-- The accepted premise bundle is inhabited: a unit whose configuration selects an accepted
    value has no failing configuration. -/
def ExplainsConfigAcceptedErfuellbarAussage : Prop :=
  ∃ (E : SelUnit Bool), findFailingConfig (fun b : Bool => b) E = none ∧
    AcceptedAllConfigs (fun b : Bool => b) E

theorem explainsConfig_accepted_erfuellbar : ExplainsConfigAcceptedErfuellbarAussage := by
  let c : Config := fun _ => .bool true
  let E : SelUnit Bool :=
    { flags := []
      configs := [c]
      configsWf := by
        intro c' hc'
        simp only [List.mem_singleton] at hc'
        subst c'
        intro f hf
        simp only [List.not_mem_nil] at hf
      tree := .leaf true }
  refine ⟨E, ?_, ?_⟩
  · cases hf : findFailingConfig (fun b : Bool => b) E with
    | none => rfl
    | some d =>
        have ex := findFailingConfig_sound (fun b : Bool => b) E hf
        have hm : d ∈ Configs E := ex.1
        change d ∈ E.configs at hm
        simp only [E, List.mem_singleton] at hm
        have heq : d = c := hm
        subst d
        have hbad := ex.2
        change ¬ (true = true) at hbad
        exact False.elim (hbad rfl)
  · intro c' hc'
    simp only [E, Configs, List.mem_singleton] at hc'
    subst c'
    change resolveAt E.tree c = true
    rfl

end Gabbro.Core.Annahme.Erklaerung.Fluss
