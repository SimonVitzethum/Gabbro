module

public import Core.Annahme.Klausel.Vertrag.Pruefung
public import Core.Ast.Program.Progress

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel
open Vc

/-- Read a machine value as a clause value. Integers and booleans carry over;
    every other machine value reads as `0`, so the map is total and generic. -/
def dynamischWert (d : Dynamisch) : Val :=
  match alsGanzzahl d with
  | some g => .int g.zahl.wert
  | none =>
      match alsBoolean d with
      | some b => .bool b
      | none => .int 0

/-- Read one temporary slot of a frame as a clause value. -/
def tempVal (frame : Rahmen) (slot : Nat) : Val :=
  ((frame.temp slot).map dynamischWert).getD (.int 0)

/-- The clause environment of the first `slots` temporaries of a frame.
    Both snapshots agree: temporaries carry no old state. -/
def tempUmgebung (frame : Rahmen) (slots : Nat) : Env :=
  ⟨(List.range slots).map (tempVal frame), (List.range slots).map (tempVal frame), []⟩

/-- The clause values of the first `slots` locals of a frame. -/
def lokalWerte (frame : Rahmen) (slots : Nat) : List Val :=
  (List.range slots).map (fun s => (((frame.lokale[s]?).join.map dynamischWert).getD (.int 0)))

/-- Temporary environments have the requested length. -/
theorem tempUmgebung_laenge (frame : Rahmen) (slots : Nat) :
    (tempUmgebung frame slots).now.length = slots := by
  simp only [tempUmgebung, List.length_map, List.length_range]

/-- Local value lists have the requested length. -/
theorem lokalWerte_laenge (frame : Rahmen) (slots : Nat) :
    (lokalWerte frame slots).length = slots := by
  simp only [lokalWerte, List.length_map, List.length_range]

/-- Membership in a concatenated mapping. -/
theorem mem_bindList {α β : Type} (l : List α) (f : α → List β) (x : β) (a : α)
    (ha : a ∈ l) (hmem : x ∈ f a) : x ∈ bindList l f := by
  induction l with
  | nil => exact (List.not_mem_nil ha).elim
  | cons hd tl ih =>
      rcases List.mem_cons.mp ha with rfl | haTl
      · exact List.mem_append.mpr (Or.inl hmem)
      · exact List.mem_append.mpr (Or.inr (ih haTl))

/-- The example assignment also lies in the wider integer domain. -/
theorem beispielUmgebung_gross :
    (⟨[.int 5], [.int 5], []⟩ : Env) ∈ environments ⟨[.int 0 15], []⟩ := by
  have h5 : Val.int 5 ∈ sortValues (.int 0 15) := by
    have hcond : ¬ ((15 : Int) < 0) := by omega
    simp only [sortValues, intRange, if_neg hcond]
    exact List.mem_map.mpr
      ⟨5, List.mem_map.mpr ⟨5, List.mem_range.mpr (by decide), rfl⟩, rfl⟩
  have hnow : ([Val.int 5] : List Val) ∈ prodLists [sortValues (.int 0 15)] := by
    simp only [prodLists]
    refine mem_bindList _ _ _ [] (List.mem_singleton.mpr rfl) ?_
    exact List.mem_map.mpr ⟨Val.int 5, h5, rfl⟩
  simp only [environments, List.map_cons, List.map_nil]
  refine mem_bindList _ _ _ ([Val.int 5]) hnow ?_
  refine mem_bindList _ _ _ ([Val.int 5]) hnow ?_
  simp only [prodLists]
  exact List.mem_singleton.mpr rfl

/-- Substitution pairs only mention argument terms. -/
theorem ersetzPaareAux_snd_mem : ∀ (m : Nat) (ts : List Term) (p : Nat × Term),
    p ∈ ersetzPaareAux m ts → p.2 ∈ ts := by
  intro m ts
  induction ts generalizing m with
  | nil =>
      intro p hmem
      exact (List.not_mem_nil hmem).elim
  | cons hd tl ih =>
      intro p hmem
      simp only [ersetzPaareAux, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih (m + 1) p hmem))

/-- A boolean upper bound over a list is a genuine bound at every member. -/
theorem all_lt_of_all (l : List Nat) (n : Nat) (h : l.all (· < n) = true) :
    ∀ j ∈ l, j < n := by
  intro j hmem
  have h1 := (List.all_eq_true.mp h) j hmem
  exact decide_eq_true_eq.mp h1

end Gabbro.Core.Annahme.Klausel.Vertrag
