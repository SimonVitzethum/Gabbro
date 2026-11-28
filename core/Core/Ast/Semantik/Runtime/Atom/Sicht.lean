module

public import Core.Beobachtung.Fluss.Quellregel
public import Core.Ast.Semantik.Runtime.Frame

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine

/-- Declared flow levels of a source fragment (PLAN B15: levels on types and places).
    The tables are indexed by the program counter, so one frame component may change its
    level along the code. A temporary is addressed by its slot, a local by its position from
    the top of the scope stack, exactly as the instructions address them. The entry levels
    are `lokal 0`: the locals at the first cut are the entry bindings in scope order.
    `ergebnis` is the level of the returned value. Control state (`pc`, stop reason, counters,
    continuation metadata, function table, platform data) has no table: it is always public.
    The source view uses the call site's labels for the saved values in a continuation. -/
structure Beschriftung where
  temp : Nat → Nat → Beobachtung.Etikett := fun _ _ => ∅
  lokal : Nat → Nat → Beobachtung.Etikett := fun _ _ => ∅
  ergebnis : Beobachtung.Etikett := ∅

/-- The declaration with every component public. -/
def Beschriftung.alleOeffentlich : Beschriftung := {}

/-- Mask the entries of a local stack whose level is not public; `i` is the position of the head. -/
def maskiereLokal (label : Nat → Beobachtung.Etikett) :
    Nat → List (Option Dynamisch) → List (Option Dynamisch)
  | _, [] => []
  | i, x :: xs =>
    (if Beobachtung.oeffentlich (label i) = true then x else none) :: maskiereLokal label (i + 1) xs

/-- The public view of a frame at its own program counter: secret temporaries, locals and
    the result are replaced by `none`, everything else is kept. Two frames are public-equal
    exactly when their views are equal. -/
def Rahmen.sicht (β : Beschriftung) (r : Rahmen) : Rahmen :=
  { r with
    temp := fun s => if Beobachtung.oeffentlich (β.temp r.pc s) = true then r.temp s else none
    lokale := maskiereLokal (β.lokal r.pc) 0 r.lokale
    rueckgabe := if Beobachtung.oeffentlich β.ergebnis = true then r.rueckgabe else none }

theorem oeffentlich_leer : Beobachtung.oeffentlich (∅ : Beobachtung.Etikett) = true := by
  simp only [Beobachtung.oeffentlich, decide_eq_true_eq]

theorem maskiereLokal_leer (i : Nat) (xs : List (Option Dynamisch)) :
    maskiereLokal (fun _ => (∅ : Beobachtung.Etikett)) i xs = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [maskiereLokal, oeffentlich_leer, if_true, ih]

/-- With every component public the view is the frame itself. -/
theorem sicht_alleOeffentlich (r : Rahmen) : r.sicht .alleOeffentlich = r := by
  simp only [Rahmen.sicht, Beschriftung.alleOeffentlich, oeffentlich_leer, if_true, maskiereLokal_leer]

/-- Equal views have equal program counters: control is never masked. -/
theorem sicht_pc {β : Beschriftung} {r₁ r₂ : Rahmen} (h : r₁.sicht β = r₂.sicht β) :
    r₁.pc = r₂.pc :=
  (congrArg Rahmen.pc h : (r₁.sicht β).pc = (r₂.sicht β).pc)

/-- A continuation saves the caller at the instruction before the resumed position. -/
def _root_.Gabbro.Core.Beobachtung.quellFortsetzungSicht
    (β : Beschriftung) (k : Fortsetzung) : Fortsetzung :=
  let aufruf := k.pc - 1
  { k with
    temp := fun slot => if Beobachtung.oeffentlich (β.temp aufruf slot) then k.temp slot else none
    lokale := maskiereLokal (β.lokal aufruf) 0 k.lokale }

/-- Erase secret saved values while retaining the metadata of the call stack. -/
def Rahmen.maskiereFortsetzungen (β : Beschriftung) (r : Rahmen) : Rahmen :=
  { r with fortsetzungen := r.fortsetzungen.map (Beobachtung.quellFortsetzungSicht β) }

/-- Apply the source observation to the saved values as well as the current frame. -/
def Rahmen.quellSicht (β : Beschriftung) (r : Rahmen) : Rahmen :=
  (r.maskiereFortsetzungen β).sicht β

end Gabbro.Core.Ast.Semantik
