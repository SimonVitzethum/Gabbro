module

public import Core.Ast.Semantik.Runtime.Frame
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

/-- The inclusive interval inferred for an operand before lowering. -/
structure Interval where
  lo : Int
  hi : Int

def Interval.point (n : Int) : Interval := ⟨n, n⟩


def Interval.Contains (i : Interval) (n : Int) : Prop := i.lo ≤ n ∧ n ≤ i.hi

/-- A single element is the half-open span [i, i+1). A length is the span [0, n).
    The extent denotes the available storage or live length of the particular receiver. -/
structure Span (A : Type) where
  first : A
  past : A
  extent : A

def Span.index (i size : Int) : Span Int := ⟨i, i + 1, size⟩

def Span.length (n size : Int) : Span Int := ⟨0, n, size⟩

def Span.InBounds (s : Span Int) : Prop :=
  0 ≤ s.first ∧ s.first ≤ s.past ∧ s.past ≤ s.extent

def Span.Abstracts (a : Span Interval) (s : Span Int) : Prop :=
  a.first.Contains s.first ∧ a.past.Contains s.past ∧ a.extent.Contains s.extent

def Span.ExcludesOverflow (a : Span Interval) : Prop :=
  0 ≤ a.first.lo ∧ a.first.hi ≤ a.past.lo ∧ a.past.hi ≤ a.extent.lo

/-- The shared endpoint test for slices and lengths. Dynamic sizes contribute their proved
    lower bound, which can be smaller than the capacity of their representation. -/
def Span.check (a : Span Interval) : Bool :=
  decide (0 ≤ a.first.lo) && decide (a.first.hi ≤ a.past.lo) &&
    decide (a.past.hi ≤ a.extent.lo)

def SpanCheckAussage : Prop :=
  ∀ a : Span Interval, a.check = true ↔ a.ExcludesOverflow

theorem spanCheck : SpanCheckAussage := by
  intro a
  simp only [Span.check, Span.ExcludesOverflow, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem Span.inBounds_of_check {a : Span Interval} {s : Span Int}
    (facts : a.Abstracts s) (checked : a.check = true) : s.InBounds := by
  have endpoints := (spanCheck a).mp checked
  exact ⟨Int.le_trans endpoints.1 facts.1.1,
    Int.le_trans facts.1.2 (Int.le_trans endpoints.2.1 facts.2.1.1),
    Int.le_trans facts.2.1.2 (Int.le_trans endpoints.2.2 facts.2.2.1)⟩

/-- Index and slot endpoints are correlated. Checking them independently would reject
    a non-singleton index interval even when every index in it fits. -/
def checkIndex (i size : Interval) : Bool :=
  decide (0 ≤ i.lo) && decide (i.hi < size.lo)

def IndexCheckAussage : Prop :=
  ∀ (i size : Interval) (n extent : Int), i.Contains n → size.Contains extent →
    checkIndex i size = true → (Span.index n extent).InBounds

theorem indexCheck : IndexCheckAussage := by
  intro i size n extent hn hs checked
  simp only [checkIndex, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact ⟨Int.le_trans checked.1 hn.1, by change n ≤ n + 1; omega,
    by change n + 1 ≤ extent
       have := hn.2
       have := hs.1
       have := checked.2
       omega⟩

theorem spanChecks_erfuellbar :
    checkIndex ⟨1, 3⟩ (Interval.point 4) = true ∧
    checkIndex (Interval.point 0) (Interval.point 0) = false ∧
    (Span.mk (Interval.point 1) ⟨2, 3⟩ (Interval.point 4)).check = true ∧
    (Span.mk (Interval.point 0) (Interval.point 0) (Interval.point 0)).check = true :=
  ⟨rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Ast.InternalState
