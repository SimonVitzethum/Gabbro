/-
  File:      core/Core/Ast/Expression/XKind/Pruefer.lean
  Subject:   THE CHECKER FOR THE EXTENDED PREDICATES (unit-level acceptance).

  `pruefeEinheitX` conjoins the loader premise on the memory plan
  (`pruefeStartX`), the crash-recovery premise on the constantly zero
  restart content (`pruefeNeustartX`) and preservation per command
  (`pruefeBefehlErhaltX` instantiated with each command's write
  footprint), exactly as `pruefeEinheit` conjoins the three premises for
  `Praedikat`. The agreement theorems tie each conjunct to the meaning;
  `gilt_nachX` lifts preservation across the frame transfer, mirroring
  `Praedikat.gilt_nach`. This is the Local acceptance rule for clause
  tables carrying extended invariants; instantiating the environment
  from the table plans belongs to the table-substrate slice and is never
  done here.
-/
module

public import Core.Ast.Expression.XKind.Proofs
public import Core.Ast.Semantik.Runtime.ExpressionCode

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

/-- The checker decides the crash-recovery premise: the restart content is
    constantly `0`. -/
def pruefeNeustartX (qs : List XPraedikat) (e : XUmgebung) : Bool :=
  pruefeStartX (fun _ => 0) e qs

/-- The restart check agrees with the meaning. -/
theorem pruefeNeustartX_richtig (qs : List XPraedikat) (e : XUmgebung) :
    pruefeNeustartX qs e = true ↔ ∀ q ∈ qs, q.haelt (fun _ => 0) e := by
  simp only [pruefeNeustartX, pruefeStartX_richtig]

/-- The whole checker for a fragment with extended invariants: the loader
    premise on the memory plan, the crash-recovery premise, and preservation
    per command. -/
def pruefeEinheitX (p : Fragment) (e : XUmgebung)
    (qs : List XPraedikat) : Bool :=
  pruefeStartX p.speicher.initial e qs && pruefeNeustartX qs e &&
    p.code.all fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich

/-- A passing unit satisfies every declared extended predicate on its memory
    plan. -/
theorem pruefeEinheitX_start (p : Fragment) (e : XUmgebung)
    (qs : List XPraedikat) (ok : pruefeEinheitX p e qs = true) :
    ∀ q ∈ qs, q.haelt p.speicher.initial e := by
  simp only [pruefeEinheitX, Bool.and_eq_true] at ok
  obtain ⟨⟨hstart, _⟩, _⟩ := ok
  exact (pruefeStartX_richtig _ _ _).mp hstart

/-- A passing unit satisfies every declared extended predicate after crash
    recovery. -/
theorem pruefeEinheitX_neustart (p : Fragment) (e : XUmgebung)
    (qs : List XPraedikat) (ok : pruefeEinheitX p e qs = true) :
    ∀ q ∈ qs, q.haelt (fun _ => 0) e := by
  simp only [pruefeEinheitX, Bool.and_eq_true] at ok
  obtain ⟨⟨_, hrestart⟩, _⟩ := ok
  exact (pruefeNeustartX_richtig _ _).mp hrestart

/-- A passing unit preserves every declared extended predicate across each of
    its commands: the command writes no observed cell. -/
theorem pruefeEinheitX_befehl (p : Fragment) (e : XUmgebung)
    (qs : List XPraedikat) (b : Befehl) (hmem : b ∈ p.code)
    (ok : pruefeEinheitX p e qs = true) :
    pruefeBefehlErhaltX qs e b.schreibtMoeglich = true := by
  simp only [pruefeEinheitX, Bool.and_eq_true] at ok
  obtain ⟨_, hcode⟩ := ok
  simp only [List.all_eq_true] at hcode
  exact hcode b hmem

/-- Preservation across the frame transfer for extended predicates whose
    observed cells the command does not write. -/
theorem XPraedikat.gilt_nachX (q : XPraedikat) (e : XUmgebung) (b : Befehl)
    (c : Maschine.Kontext) (s : Zustand)
    (h : ∀ z ∈ q.beobachtet e, b.schreibtMoeglich z = false) :
    q.gilt s e → q.gilt (b.nach c s) e := by
  intro hq
  simp only [XPraedikat.gilt] at hq ⊢
  exact q.haelt_stabil _ _ e
    (fun z mem => (b.fussabdruck_treu c s z (h z mem)).symm) hq

/-- The checker accepts the empty extended predicate list on every
    fragment. -/
theorem pruefeEinheitX_leer (p : Fragment) (e : XUmgebung) :
    pruefeEinheitX p e [] = true := by
  have h1 : pruefeStartX p.speicher.initial e [] = true := rfl
  have h2 : pruefeNeustartX [] e = true := rfl
  have h3 : p.code.all (fun b => pruefeBefehlErhaltX [] e b.schreibtMoeglich) = true :=
    List.all_eq_true.mpr (fun b _ => rfl)
  simp only [pruefeEinheitX, Bool.and_eq_true]
  exact ⟨⟨h1, h2⟩, h3⟩

end Gabbro.Core.Ast.Semantik
