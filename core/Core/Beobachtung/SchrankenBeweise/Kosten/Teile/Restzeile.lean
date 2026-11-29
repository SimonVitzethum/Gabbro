module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restprofil
public import Core.Beobachtung.SchrankenBeweise.Kosten.SchleifenBudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Paying n ticks into a row adds n to its value at every counter state. -/
theorem kostenRestZeile_zahle_wert (row : KostenRestZeile) (n : Nat)
    (counts : Nat → Option Nat) :
    (row.zahle n).wert counts = n + row.wert counts := by
  simp only [KostenRestZeile.zahle, KostenRestZeile.wert, Nat.add_assoc]

/-- The straight-line reservation has exactly one row per tick. -/
theorem kostenRestZeile_vor_laenge (row : KostenRestZeile) (ticks : Nat) :
    (row.vor ticks).length = ticks := by
  simp only [KostenRestZeile.vor, List.length_map, List.length_range]

/-- The row at offset i of a straight-line reservation keeps ticks - i ticks. -/
theorem kostenRestZeile_vor_get (row : KostenRestZeile) {ticks i : Nat} (inside : i < ticks) :
    (row.vor ticks)[i]? = some (row.zahle (ticks - i)) := by
  simp only [KostenRestZeile.vor, List.getElem?_map, List.getElem?_range inside, Option.map_some]

/-- A successful option bind comes from some input and a successful body. -/
theorem option_bind_some_exists {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => simp only [Option.bind_none] at h; cases h
  | some a => exact ⟨a, rfl, by simpa only [Option.bind_some] using h⟩

/-- Mapping after a bind distributes over the option. -/
theorem option_map_bind_map {α β γ} (x : Option α) (f : α → Option β) (g : β → γ) :
    (x.bind f).map g = x.map (fun a => (f a).map g) := by
  cases x with
  | none => rfl
  | some a =>
    cases h : f a with
    | none => simp only [h, Option.bind_eq_bind, Option.bind_some, Option.map_none, Option.bind_none]
    | some b => simp only [h, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def]

/-- Two option maps agree when their bodies agree at every input. -/
theorem option_map_eq_of_forall {α β} {f g : α → Option β} (x : Option α)
    (h : ∀ a, f a = g a) : x.map f = x.map g := by
  cases x with
  | none => rfl
  | some a => simp only [Option.map_some, h a]

end Gabbro.Core.Beobachtung
