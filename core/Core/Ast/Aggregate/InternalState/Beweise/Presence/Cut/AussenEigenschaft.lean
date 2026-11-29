/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/AussenEigenschaft.lean
  Subject:   The outer case of the program-wide expression cut as a property of
             span-carrying fragments: a jump emitted at a position outside every
             recorded span never targets the strict interior of a recorded span.
             The predicate carries an offset, so it composes under append without
             ever shifting a target backwards. No definition, model or pinned
             statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SpanCode
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- A fragment is outer-safe at an offset `n` when every jump of a command at a
    position in no recorded span has all its absolute targets outside the strict
    interior of every absolutely placed recorded span. -/
def CutFragment.aussen (f : CutFragment) : Prop :=
  ∀ (n : Nat) (i : Nat) (cmd : Befehl) (t : Nat),
    f.code[i]? = some cmd →
    t ∈ schnittSprungZiele cmd (n + i) →
    (∀ s ∈ f.spans, ¬(s.start ≤ i ∧ i < s.stop)) →
    ∀ s ∈ f.spans, t ≤ n + s.start ∨ n + s.stop ≤ t

/-- Every command position of the fragment lies strictly inside one of its
    spans. This discharges the cross-appended side of the outer property
    vacuously. -/
def CutFragment.ganzInSpannen (f : CutFragment) : Prop :=
  ∀ i cmd, f.code[i]? = some cmd → ∃ s ∈ f.spans, s.start ≤ i ∧ i < s.stop

/-- Every back edge of the fragment is valid at its own position. By
    `schnittSprungZiele_ge` this means no jump targets before the fragment's
    start, whatever offset the fragment is placed at. -/
def CutFragment.keinRueckAus (f : CutFragment) : Prop :=
  ∀ i cmd, f.code[i]? = some cmd → schnittRueckDistanz cmd i

/-- Jumps of the left fragment avoid the spans of the right fragment, which
    starts exactly after the left fragment's code. -/
def CutFragment.hkL (a b : CutFragment) : Prop :=
  ∀ (n : Nat) (i : Nat) (cmd : Befehl) (t : Nat),
    a.code[i]? = some cmd → t ∈ schnittSprungZiele cmd (n + i) →
    (∀ s ∈ a.spans, ¬(s.start ≤ i ∧ i < s.stop)) →
    ∀ s ∈ b.spans, t ≤ (n + a.code.length) + s.start ∨ (n + a.code.length) + s.stop ≤ t

/-- Jumps of the right fragment avoid the spans of the left fragment. -/
def CutFragment.hkR (a b : CutFragment) : Prop :=
  ∀ (n : Nat) (i : Nat) (cmd : Befehl) (t : Nat),
    b.code[i]? = some cmd → t ∈ schnittSprungZiele cmd (n + a.code.length + i) →
    (∀ s ∈ b.spans, ¬(s.start ≤ i ∧ i < s.stop)) →
    ∀ s ∈ a.spans, t ≤ n + s.start ∨ n + s.stop ≤ t

theorem CutFragment.aussen.keineSpannen {f : CutFragment} (h : f.spans = []) : f.aussen := by
  intro n i cmd t lookup ht hfrei s hs
  rw [h] at hs
  cases hs

theorem CutFragment.aussen.leer : CutFragment.leer.aussen := by
  apply CutFragment.aussen.keineSpannen
  rfl

theorem CutFragment.aussen.einzel (b : Befehl) : (CutFragment.einzel b).aussen := by
  apply CutFragment.aussen.keineSpannen
  rfl

theorem CutFragment.aussen.vonFragment (f : Fragment) : (CutFragment.vonFragment f).aussen := by
  apply CutFragment.aussen.keineSpannen
  rfl

theorem CutFragment.aussen.ausdruck (slot : Nat) {scope : Scope} {ty : Ty .value}
    (tree : Expr scope ty) : (CutFragment.ausdruck slot tree).aussen := by
  intro n i cmd t lookup ht hfrei s hs
  simp only [CutFragment.ausdruck, List.mem_singleton] at hs
  rcases hs with rfl
  have hi : i < (expr slot tree).code.length := (List.getElem?_eq_some_iff.mp lookup).1
  exfalso
  exact hfrei ⟨scope, ty, tree, slot, 0, (expr slot tree).code.length⟩
    (by simp only [CutFragment.ausdruck, List.mem_singleton]) ⟨Nat.zero_le _, hi⟩

theorem CutFragment.ganzInSpannen.ausdruck (slot : Nat) {scope : Scope} {ty : Ty .value}
    (tree : Expr scope ty) : (CutFragment.ausdruck slot tree).ganzInSpannen := by
  intro i cmd lookup
  have hi : i < (expr slot tree).code.length := (List.getElem?_eq_some_iff.mp lookup).1
  exact ⟨⟨scope, ty, tree, slot, 0, (expr slot tree).code.length⟩,
    by simp only [CutFragment.ausdruck, List.mem_singleton], Nat.zero_le _, hi⟩

/-- When the left fragment is fully covered by its spans, no jump of it can be
    emitted outside all spans, so it cannot target a span of the right part. -/
theorem CutFragment.hkL.vonGanzInSpannen {a b : CutFragment} (h : a.ganzInSpannen) :
    a.hkL b := by
  intro n i cmd t lookup ht hfrei s hs
  rcases h i cmd lookup with ⟨s', hs'a, hin⟩
  exact False.elim (hfrei s' hs'a hin)

theorem CutFragment.hkL.vonLeerCode {a b : CutFragment} (h : a.code = []) : a.hkL b := by
  intro n i cmd t lookup ht hfrei s hs
  rw [h] at lookup
  simp only [List.getElem?_nil, reduceCtorEq] at lookup

/-- When no jump of the right fragment leaves it backwards, every target lies
    at or after the right fragment's start, hence past every span of the left
    fragment. -/
theorem CutFragment.hkR.vonKeinZiel {a b : CutFragment}
    (h : ∀ i cmd, b.code[i]? = some cmd → schnittSprungZiele cmd i = []) : a.hkR b := by
  intro n i cmd t lookup ht hfrei s hs
  have hz := schnittSprungZiele_verschoben_leer (h i cmd lookup) (n := n + a.code.length)
  rw [hz] at ht
  cases ht

theorem CutFragment.hkR.vonGanzInSpannen {a b : CutFragment} (h : b.ganzInSpannen) :
    a.hkR b := by
  intro n i cmd t lookup ht hfrei s hs
  rcases h i cmd lookup with ⟨s', hs', hin⟩
  exact False.elim (hfrei s' hs' hin)

theorem CutFragment.hkR.vonKeinRueckAus {a b : CutFragment} (h : b.keinRueckAus) :
    a.hkR b := by
  intro n i cmd t lookup ht hfrei s hs
  have ht0 : t ∈ schnittSprungZiele cmd ((n + a.code.length) + i) := by
    simpa only [Nat.add_assoc] using ht
  have hn : n + a.code.length ≤ t := schnittSprungZiele_ge (h i cmd lookup) ht0
  have hsStop : s.stop ≤ a.code.length := (a.innen s hs).2
  exact Or.inr (by omega)

/-- Append preserves the outer property once the two cross-part obligations are
    supplied. The offset form means no target ever has to be shifted backwards. -/
theorem CutFragment.aussen.anhaengen {a b : CutFragment}
    (ha : a.aussen) (hb : b.aussen) (hkL : a.hkL b) (hkR : a.hkR b) :
    (a.anhaengen b).aussen := by
  intro n i cmd t lookup ht hfrei s hs
  simp only [CutFragment.code_anhaengen] at lookup
  simp only [CutFragment.spans_anhaengen, List.mem_append, List.mem_map] at hs
  by_cases hleft : i < a.code.length
  · have inA : a.code[i]? = some cmd := (List.getElem?_append_left hleft).symm.trans lookup
    have hfreiA : ∀ s ∈ a.spans, ¬(s.start ≤ i ∧ i < s.stop) := by
      intro s hsA h
      exact hfrei s (List.mem_append_left _ hsA) h
    rcases hs with hsA | ⟨s', hsB, rfl⟩
    · exact ha n i cmd t inA ht hfreiA s hsA
    · have hout := hkL n i cmd t inA ht hfreiA s' hsB
      simp only [SpanEntry.verschiebe]
      omega
  · have ile : a.code.length ≤ i := Nat.le_of_not_gt hleft
    let j := i - a.code.length
    have iEq : i = a.code.length + j := by omega
    have inB : b.code[j]? = some cmd := by
      rw [List.getElem?_append_right ile] at lookup
      exact lookup
    have ht' : t ∈ schnittSprungZiele cmd (n + a.code.length + j) := by
      have eqpos : n + i = n + a.code.length + j := by omega
      simpa only [eqpos] using ht
    have hfreiB : ∀ s ∈ b.spans, ¬(s.start ≤ j ∧ j < s.stop) := by
      intro s hsB h
      have hsShift : SpanEntry.verschiebe a.code.length s ∈
          b.spans.map (SpanEntry.verschiebe a.code.length) := List.mem_map.mpr ⟨s, hsB, rfl⟩
      apply hfrei (SpanEntry.verschiebe a.code.length s) (List.mem_append_right _ hsShift)
      simp only [SpanEntry.verschiebe]
      omega
    rcases hs with hsA | ⟨s', hsB, rfl⟩
    · exact hkR n j cmd t inB ht' hfreiB s hsA
    · have hbout := hb (n + a.code.length) j cmd t inB ht' hfreiB s' hsB
      simp only [SpanEntry.verschiebe]
      rcases hbout with hle | hge' <;> omega

theorem CutFragment.keinRueckAus.leer : CutFragment.leer.keinRueckAus := by
  intro i cmd lookup
  simp only [CutFragment.leer, List.getElem?_nil, reduceCtorEq] at lookup

theorem CutFragment.keinRueckAus.einzel (b : Befehl) (h : schnittRueckDistanz b 0) :
    (CutFragment.einzel b).keinRueckAus := by
  intro i cmd lookup
  cases i with
  | zero =>
      have : b = cmd := Option.some.inj
        (by simpa only [CutFragment.einzel, List.getElem?_cons_zero] using lookup)
      subst cmd
      exact h
  | succ i => simp only [CutFragment.einzel, List.getElem?_cons_succ,
      List.getElem?_nil, reduceCtorEq] at lookup

theorem CutFragment.keinRueckAus.vonFragment (f : Fragment)
    (h : ∀ i cmd, f.code[i]? = some cmd → schnittRueckDistanz cmd i) :
    (CutFragment.vonFragment f).keinRueckAus := by
  intro i cmd lookup
  exact h i cmd (by simpa only [CutFragment.vonFragment] using lookup)

theorem CutFragment.keinRueckAus.ausdruck (slot : Nat) {scope : Scope} {ty : Ty .value}
    (tree : Expr scope ty) : (CutFragment.ausdruck slot tree).keinRueckAus := by
  intro i cmd lookup
  exact (expr_zieleBeschraenkt slot tree i cmd lookup).2

theorem CutFragment.keinRueckAus.anhaengen {a b : CutFragment}
    (ha : a.keinRueckAus) (hb : b.keinRueckAus) : (a.anhaengen b).keinRueckAus := by
  intro i cmd lookup
  simp only [CutFragment.code_anhaengen] at lookup
  by_cases hleft : i < a.code.length
  · exact ha i cmd ((List.getElem?_append_left hleft).symm.trans lookup)
  · have ile : a.code.length ≤ i := Nat.le_of_not_gt hleft
    let j := i - a.code.length
    have iEq : i = a.code.length + j := by omega
    have inB : b.code[j]? = some cmd := by
      rw [List.getElem?_append_right ile] at lookup
      exact lookup
    rw [iEq]
    exact schnittRueckDistanz_add (hb j cmd inB) a.code.length

theorem CutFragment.hkL.vonLeerSpannen {a b : CutFragment} (h : b.spans = []) : a.hkL b := by
  intro n i cmd t lookup ht hfrei s hs
  rw [h] at hs
  cases hs

theorem schnittRueckDistanz.vonKeinZiel0 {b : Befehl}
    (h : schnittSprungZiele b 0 = []) : schnittRueckDistanz b 0 := by
  cases b <;> simp only [schnittSprungZiele, schnittRueckDistanz, List.cons_ne_nil] at h ⊢

theorem schnittSprungZiele_verschoben_leer {cmd : Befehl} {i n : Nat}
    (h : schnittSprungZiele cmd i = []) : schnittSprungZiele cmd (n + i) = [] := by
  cases cmd <;> simp only [schnittSprungZiele, List.cons_ne_nil] at h ⊢
  case waehleVariante source name labels cases branches =>
    cases branches <;> simp only [List.map_nil, List.map_cons, List.cons_ne_nil] at h ⊢

theorem CutFragment.hkL.vonKeinZiel {a b : CutFragment}
    (h : ∀ i cmd, a.code[i]? = some cmd → schnittSprungZiele cmd i = []) : a.hkL b := by
  intro n i cmd t lookup ht hfrei s hs
  have hz := schnittSprungZiele_verschoben_leer (h i cmd lookup) (n := n)
  rw [hz] at ht
  cases ht

/-- The left-append obligation of a concatenation follows from the obligations
    of its parts against the whole remaining suffix. -/
theorem CutFragment.hkL.anhaengen {a b c : CutFragment}
    (hac : a.hkL (b.anhaengen c)) (hbc : b.hkL c) : (a.anhaengen b).hkL c := by
  intro n i cmd t lookup ht hfrei s hs
  simp only [CutFragment.code_anhaengen] at lookup
  by_cases hleft : i < a.code.length
  · have inA : a.code[i]? = some cmd := (List.getElem?_append_left hleft).symm.trans lookup
    have hfreiA : ∀ s ∈ a.spans, ¬(s.start ≤ i ∧ i < s.stop) := by
      intro s hsA h
      exact hfrei s (List.mem_append_left _ hsA) h
    have hsShift : SpanEntry.verschiebe b.code.length s ∈ (b.anhaengen c).spans := by
      simp only [CutFragment.spans_anhaengen, List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨s, hs, rfl⟩)
    have hout := hac n i cmd t inA ht hfreiA
      (SpanEntry.verschiebe b.code.length s) hsShift
    simp only [SpanEntry.verschiebe] at hout
    simp only [CutFragment.code_anhaengen, List.length_append]
    omega
  · let j := i - a.code.length
    have ile : a.code.length ≤ i := Nat.le_of_not_gt hleft
    have inB : b.code[j]? = some cmd := by
      rw [List.getElem?_append_right ile] at lookup
      exact lookup
    have hfreiB : ∀ s ∈ b.spans, ¬(s.start ≤ j ∧ j < s.stop) := by
      intro s hsB h
      apply hfrei (SpanEntry.verschiebe a.code.length s)
      · simp only [CutFragment.spans_anhaengen, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨s, hsB, rfl⟩)
      · simp only [SpanEntry.verschiebe]
        omega
    have ht' : t ∈ schnittSprungZiele cmd ((n + a.code.length) + j) := by
      have eqpos : n + i = (n + a.code.length) + j := by omega
      simpa only [eqpos] using ht
    have hout := hbc (n + a.code.length) j cmd t inB ht' hfreiB s hs
    simp only [CutFragment.code_anhaengen, List.length_append]
    omega

/-- The invariant carried through elaboration. Back-edge validity is handled
    where it is needed, at the concrete append site, so the invariant itself is
    just outer safety. -/
def CutFragment.spanGut (f : CutFragment) : Prop := f.aussen

theorem CutFragment.spanGut.anhaengen {a b : CutFragment}
    (ha : a.spanGut) (hb : b.spanGut) (hkL : a.hkL b) (hkR : a.hkR b) :
    (a.anhaengen b).spanGut :=
  CutFragment.aussen.anhaengen ha hb hkL hkR

theorem CutFragment.spanGut.ausdruck (slot : Nat) {scope : Scope} {ty : Ty .value}
    (tree : Expr scope ty) : (CutFragment.ausdruck slot tree).spanGut :=
  CutFragment.aussen.ausdruck slot tree

theorem CutFragment.spanGut.leer : CutFragment.leer.spanGut :=
  CutFragment.aussen.leer

theorem CutFragment.spanGut.einzel (b : Befehl) : (CutFragment.einzel b).spanGut :=
  CutFragment.aussen.einzel b

theorem CutFragment.spanGut.vonFragment (f : Fragment) : (CutFragment.vonFragment f).spanGut :=
  CutFragment.aussen.vonFragment f

end Gabbro.Core.Ast.InternalState
