module

public import Core.Ziel.Korrektheit.Waechter.WaechterAnalyse
public import Core.Ast.Semantik.Runtime.ExpressionCode
public import Core.Ast.Semantik.Runtime.Walk
public import Core.Annahme.Waechter

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik Gabbro.Core.Annahme Gabbro.Core.Maschine

/-- Forward instructions whose protocol step is internal. They do not install call targets
    or access memory. With an empty function table, `starte` stops the frame. -/
def waechterLinearBefehl (b : Befehl) : Bool :=
  vorwaertsBefehl b && match b.klasse with
    | .lokal | .ruf => true
    | _ => false

/-- The frame-local head, independently of whether the context is currently scheduled. -/
def linearKopf (code : List Befehl) (r : Rahmen) : Option Befehl :=
  if r.stopp.isNone && r.rueckgabe.isNone then code[r.pc]? else none

def linearBedarfEntscheidbar (op : PartielleOperation) (args : Operanden op) :
    Decidable (waechterBedarf op args) := by
  cases op
  all_goals dsimp only [Operanden] at args
  case entpacken => exact Nat.decEq args (Nat.succ 0)
  case teilfolge => rcases args with ⟨first, last, bytes⟩; simp only [waechterBedarf]; infer_instance
  all_goals rcases args with ⟨a, b⟩; simp only [waechterBedarf]; infer_instance

/-- Check the same concrete guard row used at an ideal cut, when the operands are present. -/
def linearBedarf (b : Befehl) (r : Rahmen) : Bool :=
  match b.guard r with
  | none => true
  | some ⟨op, args⟩ => @decide _ (linearBedarfEntscheidbar op args)

/-- Check the guards on a single frame path. The fuel bounds instruction steps;
    a live head at the fuel limit is refused. -/
def linearPruefe (code : List Befehl) : Nat → Rahmen → Bool
  | 0, r => (linearKopf code r).isNone
  | fuel + 1, r => match linearKopf code r with
    | none => true
    | some b => linearBedarf b r && linearPruefe code fuel (b.auswerten r)

/-- The normalized boot frame at a possible source entry. -/
def linearStart (p : Fragment) (pc : Nat) : Rahmen :=
  { Rahmen.start p.eingang with pc := pc }

/-- An interrupt entry may have any in-range source position. Checking the finite set of
    positions covers every value returned by the context-entry map, including its default. -/
def linearNebenstarts (p : Fragment) : Bool :=
  (List.range p.code.length).all fun pc =>
    pc == 0 || linearPruefe p.code (p.code.length - pc) (linearStart p pc)

/-- The forward fragment whose possible secondary entry positions are independently safe. -/
def waechterLinearFragment (p : Fragment) : Bool :=
  p.code.all waechterLinearBefehl && linearNebenstarts p

def linearHauptstart (p : Fragment) : Bool :=
  linearPruefe p.code p.code.length (linearStart p 0)

/-- The checker decides when the intervals prove validity, the initial forward path
    exhibits a failing guard, or every forward path from a secondary entry is safe. -/
def waechterFragment (p : Fragment) : Bool :=
  pruefeIntervalle p.code ||
    (p.code.all waechterLinearBefehl && (!linearHauptstart p || linearNebenstarts p))

/-- Check the initial context after admitting the forward fragment. The static interval
    analysis also supports code outside that fragment. -/
def waechterPruefe (p : Fragment) : Bool :=
  pruefeIntervalle p.code || (waechterLinearFragment p && linearHauptstart p)

theorem waechterPruefe_von_Intervallen {p : Fragment} (checked : pruefeIntervalle p.code = true) :
    waechterPruefe p = true := by
  simp only [waechterPruefe, checked, Bool.true_or]

theorem waechterFragment_von_Intervallen {p : Fragment} (checked : pruefeIntervalle p.code = true) :
    waechterFragment p = true := by
  simp only [waechterFragment, checked, Bool.true_or]

end Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse
