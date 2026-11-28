module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A row that pays `n` extra ticks up front. -/
theorem kostenRestZeile_wert_zahle (row : KostenRestZeile) (n : Nat)
    (counts : Nat → Option Nat) :
    (row.zahle n).wert counts = n + row.wert counts := by
  simp only [KostenRestZeile.zahle, KostenRestZeile.wert]
  omega

/-- Summation over the pass list is monotone in the counter map. -/
private theorem kostenRestSummen_mono (l : List (Nat × Nat)) (f g : Nat → Nat)
    (h : ∀ t, f t ≤ g t) :
    (l.map fun (t, pass) => f t * pass).sum ≤
      (l.map fun (t, pass) => g t * pass).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]
  | cons (t, pass) rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (Nat.mul_le_mul_right pass (h t)) ih

/-- The value of a row cannot go down when no counter goes down. -/
theorem kostenRestZeile_wert_mono (row : KostenRestZeile)
    {counts counts' : Nat → Option Nat}
    (h : ∀ t, (counts t).getD 0 ≤ (counts' t).getD 0) :
    row.wert counts ≤ row.wert counts' := by
  unfold KostenRestZeile.wert
  exact Nat.add_le_add_left
    (kostenRestSummen_mono row.paesse
      (fun t => (counts t).getD 0) (fun t => (counts' t).getD 0) h) _

/-- Consuming one pass at the head entry of a row lowers its value by at least
    the head pass count. -/
theorem kostenRestZeile_wert_umPass (row : KostenRestZeile)
    (counts : Nat → Option Nat) (pc pass n : Nat) (tailP : List (Nat × Nat))
    (hpa : row.paesse = (pc, pass) :: tailP) (read : counts pc = some (n + 1)) :
    row.wert (Function.update counts pc (some n)) + pass ≤ row.wert counts := by
  have hle : ∀ t,
      (Function.update counts pc (some n) t).getD 0 ≤ (counts t).getD 0 := by
    intro t
    by_cases eq : t = pc
    · subst t
      simp only [Function.update_self, read, Option.getD_some]
    · simp only [Function.update_noteq eq]
  rw [KostenRestZeile.wert, hpa]
  simp only [List.map_cons, List.sum_cons, Function.update_self, read, Option.getD_some]
  have tailLe := kostenRestSummen_mono tailP
    (fun t => (Function.update counts pc (some n) t).getD 0)
    (fun t => (counts t).getD 0) hle
  rw [KostenRestZeile.wert, hpa]
  simp only [List.map_cons, List.sum_cons, Function.update_self, read, Option.getD_some]
  omega

/-- The amortised step of a loop test: a body row with a bounded constant and
    the same pass list fits under the test row once one pass is consumed. -/
theorem kostenRestZeile_testSchritt (atTest bodyRow : KostenRestZeile)
    (counts counts' : Nat → Option Nat) (pc pass n : Nat)
    (tailP : List (Nat × Nat))
    (hpa : atTest.paesse = (pc, pass) :: tailP)
    (hbpa : bodyRow.paesse = atTest.paesse)
    (hf : bodyRow.fest + 1 ≤ atTest.fest + pass)
    (read0 : counts pc = some (n + 1)) (read1 : counts' pc = some n)
    (hle : ∀ t, (counts' t).getD 0 ≤ (counts t).getD 0) :
    bodyRow.wert counts' + 1 ≤ atTest.wert counts := by
  have tailLe := kostenRestSummen_mono tailP
    (fun t => (counts' t).getD 0) (fun t => (counts t).getD 0) hle
  rw [KostenRestZeile.wert, hpa, hbpa]
  simp only [List.map_cons, List.sum_cons, read0, read1, Option.getD_some]
  rw [KostenRestZeile.wert, hpa]
  simp only [List.map_cons, List.sum_cons, read0, Option.getD_some]
  omega

/-- Leaving a loop: a row on the outer tail fits under the test row. -/
theorem kostenRestZeile_testAusgang (atTest exitRow : KostenRestZeile)
    (counts counts' : Nat → Option Nat) (pc pass n : Nat)
    (tailP : List (Nat × Nat))
    (hpa : atTest.paesse = (pc, pass) :: tailP)
    (hepa : exitRow.paesse = tailP) (hf : exitRow.fest + 1 ≤ atTest.fest)
    (read0 : counts pc = some (n + 1))
    (hle : ∀ t, (counts' t).getD 0 ≤ (counts t).getD 0) :
    exitRow.wert counts' + 1 ≤ atTest.wert counts := by
  have tailLe := kostenRestSummen_mono tailP
    (fun t => (counts' t).getD 0) (fun t => (counts t).getD 0) hle
  rw [KostenRestZeile.wert, hepa]
  rw [KostenRestZeile.wert, hpa]
  simp only [List.map_cons, List.sum_cons, read0, Option.getD_some]
  omega

end Gabbro.Core.Beobachtung
