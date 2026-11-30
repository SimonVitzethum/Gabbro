/-
  File:      core/Core/Annahme/Erklaerung/Fluss/Fluss.lean
  Subject:   An information-flow refusal carries a concrete path from a high source to a low sink.

  PERFECT-MODEL §3.2 names a flow path from a high source to a low sink as one of the refusals a
  checker must explain. This module models the printed dependency path as a bounded walk in a
  finite labelled graph, gives a decision procedure that is proved sound and complete for such
  paths, and attaches the delivered witness to the concrete leaking unit of `Leck`, whose
  rejection by `FlussLokal` is already proved there.
-/
module

public import Core.Beobachtung.Fluss.Beschriftung.Leck
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Annahme.Erklaerung.Fluss

open Gabbro.Core.Beobachtung
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Katalog

/-- A finite labelled flow graph: node `a` carries level `label a` and its principal dependency
    successor is `succ a`. The public level is the empty label; a high source keeps data secret. -/
structure FlowGraph where
  n : Nat
  label : Nat → Etikett
  succ : Nat → Option Nat
  closed : ∀ a, a < n → succ a = none ∨ ∃ b, succ a = some b ∧ b < n

namespace FlowGraph

/-- Follow the dependency successor `k` steps. -/
def iterate : FlowGraph → Nat → Nat → Option Nat
  | g, 0, a => some a
  | g, k + 1, a => match g.succ a with
      | none => none
      | some b => iterate g k b

/-- The recorded dependency chain: the nodes visited on the walk. -/
def walk : FlowGraph → Nat → Nat → List Nat
  | g, 0, a => [a]
  | g, k + 1, a => match g.succ a with
      | none => [a]
      | some b => a :: walk g k b

end FlowGraph

/-- A leak chain: start at a high node below the bound, follow at most `n` dependency edges to a
    low node. The bound `n` is enough because a dependency chain can be shortened to one without
    repeated nodes. -/
def FlowReturn (g : FlowGraph) (a k : Nat) : Prop :=
  a < g.n ∧ 0 < k ∧ k ≤ g.n ∧ ∃ b,
    FlowGraph.iterate g k a = some b ∧
      oeffentlich (g.label a) = false ∧ oeffentlich (g.label b) = true

/-- The Bool form used by the decision procedure; it computes by kernel reduction. -/
def flowReturnBool (g : FlowGraph) (a k : Nat) : Bool :=
  decide (a < g.n) && decide (0 < k) && decide (k ≤ g.n) &&
    match FlowGraph.iterate g k a with
    | none => false
    | some b => decide (oeffentlich (g.label a) = false) &&
        decide (oeffentlich (g.label b) = true)

/-- The decision predicate and the leak statement agree. -/
theorem flowReturnBool_iff (g : FlowGraph) (a k : Nat) :
    flowReturnBool g a k = true ↔ FlowReturn g a k := by
  constructor
  · intro h
    simp only [flowReturnBool, Bool.and_eq_true_iff, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨ha, hkpos⟩, hkle⟩, htail⟩
    refine ⟨ha, hkpos, hkle, ?_⟩
    cases hit : FlowGraph.iterate g k a with
    | none =>
        have hfalse : False := by
          simpa only [hit, Bool.false_eq_true] using htail
        exact False.elim hfalse
    | some b =>
        simp only [hit, Bool.and_eq_true_iff, decide_eq_true_eq] at htail
        exact ⟨b, rfl, htail.1, htail.2⟩
  · intro h
    rcases h with ⟨ha, hkpos, hkle, b, hit, hhigh, hlow⟩
    simp only [flowReturnBool]
    rw [hit]
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq, ha, hkpos, hkle, hhigh, hlow, and_self]

/-- The witness is the dependency chain itself: the checker prints the nodes from the high source
    to the low sink, not just the fact that a leak exists. -/
def ExplainsFlow (g : FlowGraph) (w : List Nat) : Prop :=
  ∃ a k, FlowReturn g a k ∧ w = FlowGraph.walk g k a

/-- A flow graph leaks exactly when one such path witness exists. -/
def FlowGraphHasFlow (g : FlowGraph) : Prop := ∃ w, ExplainsFlow g w

/-- Every candidate pair (start, step count bounded by `n`) in enumeration order. -/
def flowPairs (g : FlowGraph) : List (Nat × Nat) :=
  (List.range g.n).flatMap fun a => (List.range (g.n + 1)).map fun k => (a, k)

/-- Scan the candidates and return the first high-to-low dependency chain. -/
def findFlowPathIn (g : FlowGraph) : List (Nat × Nat) → Option (List Nat)
  | [] => none
  | (a, k) :: rest =>
      if flowReturnBool g a k then some (FlowGraph.walk g k a) else findFlowPathIn g rest

/-- The flow decision procedure over the whole finite graph. -/
def findFlowPath (g : FlowGraph) : Option (List Nat) := findFlowPathIn g (flowPairs g)

/-- The scan never invents a leak: a returned chain comes from a genuine leak candidate. -/
theorem findFlowPathIn_sound (g : FlowGraph) : ∀ cs : List (Nat × Nat),
    findFlowPathIn g cs = some w →
      ∃ p ∈ cs, FlowReturn g p.1 p.2 ∧ w = FlowGraph.walk g p.2 p.1 := by
  intro cs
  induction cs with
  | nil =>
      intro h
      simp only [findFlowPathIn] at h
      cases h
  | cons p ps ih =>
      intro h
      by_cases hp : flowReturnBool g p.1 p.2 = true
      · simp only [findFlowPathIn, hp, if_true] at h
        cases h
        exact ⟨p, List.mem_cons_self, (flowReturnBool_iff g p.1 p.2).mp hp, rfl⟩
      · simp only [findFlowPathIn, hp, if_false] at h
        rcases ih h with ⟨q, mem, hq, hw⟩
        exact ⟨q, List.mem_cons_of_mem p mem, hq, hw⟩

/-- If a leak candidate is listed, the scan finds a chain. -/
theorem findFlowPathIn_complete (g : FlowGraph) : ∀ cs : List (Nat × Nat),
    (∃ p ∈ cs, FlowReturn g p.1 p.2) → ∃ w, findFlowPathIn g cs = some w := by
  intro cs
  induction cs with
  | nil =>
      intro h
      rcases h with ⟨p, hmem, _⟩
      simp only [List.not_mem_nil] at hmem
  | cons p ps ih =>
      intro h
      by_cases hp : flowReturnBool g p.1 p.2 = true
      · exact ⟨FlowGraph.walk g p.2 p.1, by simp only [findFlowPathIn, hp, if_true]⟩
      · simp only [findFlowPathIn, hp, if_false]
        apply ih
        rcases h with ⟨q, hmem, hq⟩
        have hqb : flowReturnBool g q.1 q.2 = true :=
          (flowReturnBool_iff g q.1 q.2).mpr hq
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact (hp hqb).elim
        · exact ⟨q, hmem, hq⟩

/-- Soundness of the packaged flow search. -/
theorem findFlowPath_sound (g : FlowGraph) {w : List Nat} :
    findFlowPath g = some w → ExplainsFlow g w := by
  intro h
  rcases findFlowPathIn_sound g (flowPairs g) h with ⟨p, _, hr, hw⟩
  exact ⟨p.1, p.2, hr, hw⟩

/-- Completeness of the packaged flow search. -/
theorem findFlowPath_complete (g : FlowGraph) :
    FlowGraphHasFlow g → ∃ w, findFlowPath g = some w := by
  intro h
  rcases h with ⟨w, a, k, hr, hw⟩
  have hp : (a, k) ∈ flowPairs g := by
    simp only [flowPairs, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨a, hr.1, k, ?_, rfl⟩
    exact Nat.lt_succ_of_le hr.2.2.1
  rcases findFlowPathIn_complete g (flowPairs g) ⟨(a, k), hp, hr⟩ with ⟨w', hfind⟩
  exact ⟨w', hfind⟩

/-- A flow refusal is explained exactly when the graph leaks: the checker prints a high-to-low
    chain, and every chain it prints starts high and ends low. -/
def FlowExplainsAussage : Prop :=
  ∀ (g : FlowGraph), (∃ w, findFlowPath g = some w ∧ ExplainsFlow g w) ↔ FlowGraphHasFlow g

theorem explains_flow : FlowExplainsAussage := by
  intro g
  constructor
  · rintro ⟨w, _, hex⟩
    exact ⟨w, hex⟩
  · intro h
    rcases findFlowPath_complete g h with ⟨w, hw⟩
    exact ⟨w, hw, findFlowPath_sound g hw⟩

/-- The dependency graph of the concrete leak: local 0 is secret, temporary 0 is public, and the
    reading form copies the first into the second. -/
def leckFlowGraph (platform : Plattform) : FlowGraph where
  n := 2
  label := fun a => if a = 0 then leckBeschriftung.lokal 0 0 else ∅
  succ := fun a => if a = 0 then some 1 else none
  closed := by
    intro a ha
    by_cases h0 : a = 0
    · subst a
      exact Or.inr ⟨1, rfl, by decide⟩
    · have h1 : a = 1 := by omega
      subst a
      exact Or.inl rfl

/-- The source node is high: it is precisely the secret-local level used by the leaking unit. -/
theorem leckFlowGraph_high (platform : Plattform) :
    oeffentlich ((leckFlowGraph platform).label 0) = false := by
  simp only [leckFlowGraph, if_true]
  exact leck_oeffentlich

/-- The sink node is low: the temporary is labelled with the empty, public level. -/
theorem leckFlowGraph_low (platform : Plattform) :
    oeffentlich ((leckFlowGraph platform).label 1) = true := by
  simp only [leckFlowGraph, if_false]
  exact oeffentlich_leer

/-- The refusal premise bundle is inhabited: the leaking unit is refused by `FlussLokal` and its
    declared high-to-low dependency is printed as a concrete path. -/
def FlowErfuellbarAussage : Prop :=
  ∃ (platform : Plattform) (w : List Nat),
    findFlowPath (leckFlowGraph platform) = some w ∧
      ExplainsFlow (leckFlowGraph platform) w ∧
      ¬ FlussLokal (leckEinheit platform)

theorem flow_erfuellbar : FlowErfuellbarAussage := by
  let platform : Plattform := .x86_64
  have hflow : FlowGraphHasFlow (leckFlowGraph platform) := by
    refine ⟨[0, 1], 0, 1, ?_, rfl⟩
    refine ⟨by decide, by decide, by decide, 1, rfl, ?_, ?_⟩
    · exact leckFlowGraph_high platform
    · exact leckFlowGraph_low platform
  rcases findFlowPath_complete (leckFlowGraph platform) hflow with ⟨w, hw⟩
  exact ⟨platform, w, hw, findFlowPath_sound (leckFlowGraph platform) hw,
    leck_abgelehnt platform⟩

/-- The accepted side of the flow abstraction is inhabited: a graph whose only source is public. -/
def FlowAcceptedErfuellbarAussage : Prop :=
  ∃ (g : FlowGraph), findFlowPath g = none ∧ ¬ FlowGraphHasFlow g

theorem flow_accepted_erfuellbar : FlowAcceptedErfuellbarAussage := by
  let g : FlowGraph :=
    { n := 1
      label := fun _ => ∅
      succ := fun _ => none
      closed := by intro a ha; exact Or.inl rfl }
  refine ⟨g, ?_, ?_⟩
  · rfl
  · rintro ⟨_, a, k, hr, _⟩
    have hale : a < 1 := by simpa only [g] using hr.1
    have ha : a = 0 := by omega
    subst a
    rcases hr.2.2.2 with ⟨b, hit, hhigh, hlow⟩
    have hpub : oeffentlich (∅ : Etikett) = false := by simpa only [g] using hhigh
    have hoeff : oeffentlich (∅ : Etikett) = true := oeffentlich_leer
    rw [hoeff] at hpub
    cases hpub

end Gabbro.Core.Annahme.Erklaerung.Fluss
