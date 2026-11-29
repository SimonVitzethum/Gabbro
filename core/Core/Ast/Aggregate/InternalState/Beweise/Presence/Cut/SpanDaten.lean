/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SpanDaten.lean
  Subject:   The span table of an elaborated program: one entry per top-level
             expression emission, together with the composition operations that
             carry absolute offsets. No definition, model or pinned statement
             changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.Anweisungsbefehl
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- One recorded top-level expression emission. `start`/`stop` are half-open
    offsets inside the code of the fragment that owns the entry. -/
structure SpanEntry where
  scope : Scope
  ty : Ty .value
  tree : Expr scope ty
  slot : Nat
  start : Nat
  stop : Nat

def SpanEntry.verschiebe (n : Nat) (s : SpanEntry) : SpanEntry :=
  { s with start := n + s.start, stop := n + s.stop }

/-- A fragment together with its span table and the three structural facts:
    each span is exactly the code of the expression that emitted it, lies in
    the code, and spans are pairwise disjoint and ordered. -/
structure CutFragment where
  code : List Befehl
  spans : List SpanEntry
  beleg : ∀ s ∈ spans, ∃ before after : List Befehl,
    code = before ++ (expr s.slot s.tree).code ++ after ∧
    before.length = s.start ∧
    s.stop = s.start + (expr s.slot s.tree).code.length
  innen : ∀ s ∈ spans, s.start ≤ s.stop ∧ s.stop ≤ code.length
  disj : spans.Pairwise (fun s t => s.stop ≤ t.start)

def CutFragment.leer : CutFragment where
  code := []
  spans := []
  beleg := by intro s hs; cases hs
  innen := by intro s hs; cases hs
  disj := by exact List.Pairwise.nil

def CutFragment.einzel (b : Befehl) : CutFragment where
  code := [b]
  spans := []
  beleg := by intro s hs; cases hs
  innen := by intro s hs; cases hs
  disj := by exact List.Pairwise.nil

/-- The span of a whole expression emission: a single entry covering its code. -/
def CutFragment.ausdruck (slot : Nat) {scope : Scope} {ty : Ty .value}
    (tree : Expr scope ty) : CutFragment where
  code := (expr slot tree).code
  spans := [⟨scope, ty, tree, slot, 0, (expr slot tree).code.length⟩]
  beleg := by
    intro s hs
    simp only [List.mem_singleton] at hs
    rcases hs with rfl
    refine ⟨[], [], ?_, ?_, ?_⟩
    · change (expr slot tree).code = [] ++ (expr slot tree).code ++ []
      simp only [List.nil_append, List.append_nil]
    · change 0 = 0
      rfl
    · change (expr slot tree).code.length = 0 + (expr slot tree).code.length
      omega
  innen := by
    intro s hs
    simp only [List.mem_singleton] at hs
    rcases hs with rfl
    change 0 ≤ (expr slot tree).code.length ∧ (expr slot tree).code.length ≤ (expr slot tree).code.length
    exact ⟨Nat.zero_le _, Nat.le_refl _⟩
  disj := by exact List.pairwise_singleton (fun s t : SpanEntry => s.stop ≤ t.start) _

/-- Append the second fragment behind the first; its offsets shift by the
    first fragment's code length. -/
def CutFragment.anhaengen (a b : CutFragment) : CutFragment where
  code := a.code ++ b.code
  spans := a.spans ++ b.spans.map (SpanEntry.verschiebe a.code.length)
  beleg := by
    intro s hs
    simp only [List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨s', hs', rfl⟩
    · obtain ⟨pre, post, hcode, hpre, hstop⟩ := a.beleg s hs
      exact ⟨pre, post ++ b.code, by rw [hcode, List.append_assoc], hpre, hstop⟩
    · obtain ⟨pre, post, hcode, hpre, hstop⟩ := b.beleg s' hs'
      refine ⟨a.code ++ pre, post, ?_, ?_, ?_⟩
      · rw [hcode]
        simp only [List.append_assoc, SpanEntry.verschiebe]
      · simp only [List.length_append, SpanEntry.verschiebe, hpre]
      · simp only [SpanEntry.verschiebe, hstop]
        omega
  innen := by
    intro s hs
    simp only [List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨s', hs', rfl⟩
    · have h := a.innen s hs
      simp only [List.length_append, SpanEntry.verschiebe]
      constructor <;> omega
    · have h := b.innen s' hs'
      simp only [List.length_append, SpanEntry.verschiebe]
      constructor <;> omega
  disj := by
    rw [List.pairwise_append]
    refine ⟨a.disj, ?_, ?_⟩
    · exact b.disj.map (SpanEntry.verschiebe a.code.length) (by
        intro s t h
        simp only [SpanEntry.verschiebe]
        omega)
    · intro s hs t' ht'
      rcases List.mem_map.mp ht' with ⟨s', hs', rfl⟩
      have hsIn := a.innen s hs
      simp only [SpanEntry.verschiebe]
      omega

theorem CutFragment.code_anhaengen (a b : CutFragment) :
    (a.anhaengen b).code = a.code ++ b.code := rfl

theorem CutFragment.spans_anhaengen (a b : CutFragment) :
    (a.anhaengen b).spans =
      a.spans ++ b.spans.map (SpanEntry.verschiebe a.code.length) := rfl

end Gabbro.Core.Ast.InternalState
