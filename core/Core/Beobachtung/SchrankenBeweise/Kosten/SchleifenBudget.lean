module

public import Core.Beobachtung.SchrankenBeweise.KostenSchaetzer
public import Core.Ast.Program.Loops

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

theorem fragmentKosten_laenge (p : Fragment) : fragmentKosten p = p.code.length := by
  have count (code : List Befehl) (start : Nat) :
      code.foldl (fun acc b => acc + befehlKosten b) start = start + code.length := by
    induction code generalizing start with
    | nil => exact (Nat.add_zero start).symm
    | cons b rest ih =>
      rw [List.foldl_cons, ih]
      simp only [befehlKosten, Wirkungsklasse.kostenZeile_kosten, List.length_cons]
      omega
  exact (count p.code 0).trans (Nat.zero_add _)

/-- At a typed while entry, the estimated test, setup and back-edge costs
     cover the loop whenever its body meets the estimated invocation cost. -/
theorem schaetzeWhile_terminiert (a : Surface.BoundedWhileArgs scope result)
    (oracle : Identifier → Nat → Option Nat) (frame : Rahmen) (env : Umgebung scope)
    (initial : frame.pc = 0) (active : frame.Aktiv) (typed : frame.traegt env)
    (checked : frame.WaechterHalten ((boundedWhileForm scope result).fragment a).code)
    (bodyBudget : Nat) (estimatedBody : schaetzeBracedBlock oracle a.body = some bodyBudget)
    (body : let f := (boundedWhileForm scope result).fragment a
      let test := (boundedWhileForm scope result).position a
      SchleifenKoerper f.code frame 0 f.code.length (test + 1) (f.code.length - 1) bodyBudget)
    (estimate : Nat)
    (estimated : schaetzeStmt oracle (.whileBounded a.condition a.bound a.staticBound
      a.nonnegative a.overflow a.body) = some estimate) :
    let f := (boundedWhileForm scope result).fragment a
    Binnen f.code estimate frame (SchleifenAusgang 0 f.code.length frame) := by
  obtain ⟨cost, out, spent, walk, exit⟩ :=
    boundedWhile_terminiert a frame env initial active typed bodyBudget checked body
  have passes : (a.bound.wert env).wert.toNat ≤ boundSchranke a.bound :=
    Int.toNat_le_toNat (a.bound.wert env).oben
  have tests := Nat.mul_le_mul_right ((expr 0 a.condition).code.length + 1)
    (Nat.add_le_add_right passes 1)
  have backEdges := Nat.mul_le_mul_right (bodyBudget + 1) passes
  simp only [schaetzeStmt, estimatedBody, Option.bind_eq_bind, Option.bind_some,
    Wirkungsklasse.kostenZeile_kosten, fragmentKosten_laenge, Option.some.injEq] at estimated
  exact ⟨cost, out, by omega, walk, exit⟩

/-- At a typed range entry, the two endpoint evaluations, branch, increment
    and cleanup are covered by the static estimate of the range. -/
theorem schaetzeFor_terminiert (a : Surface.ForRangeArgs scope result)
    (oracle : Identifier → Nat → Option Nat) (frame : Rahmen) (env : Umgebung scope)
    (initial : frame.pc = 0) (active : frame.Aktiv) (typed : frame.traegt env)
    (checked : frame.WaechterHalten ((forRangeForm scope result).fragment a).code)
    (bodyBudget : Nat) (estimatedBody : schaetzeBracedBlock oracle a.body = some bodyBudget)
    (body : let f := (forRangeForm scope result).fragment a
      let test := (forRangeForm scope result).position a
      SchleifenKoerper f.code frame 0 f.code.length (test + 1) (f.code.length - 2) bodyBudget)
    (estimate : Nat)
    (estimated : schaetzeStmt oracle (.forRange a.name a.ordinary a.lower a.upper a.staticBounds
      a.overflow a.body) = some estimate) :
    let f := (forRangeForm scope result).fragment a
    Binnen f.code estimate frame (SchleifenAusgang 0 f.code.length frame) := by
  obtain ⟨cost, out, spent, walk, exit⟩ :=
    forRange_terminiert a frame env initial active typed bodyBudget checked body
  have passes : ((a.upper.wert env).wert - (a.lower.wert env).wert).toNat ≤
      forSchranke a.lower a.upper :=
    Int.toNat_le_toNat (Int.sub_le_sub (a.upper.wert env).oben (a.lower.wert env).unten)
  have loopCost := Nat.mul_le_mul_right (bodyBudget + 2) passes
  simp only [schaetzeStmt, estimatedBody, Option.bind_eq_bind, Option.bind_some,
    Wirkungsklasse.kostenZeile_kosten, fragmentKosten_laenge, Nat.mul_one, Option.some.injEq] at estimated
  have expanded : forSchranke a.lower a.upper * (bodyBudget + 2) =
      forSchranke a.lower a.upper * (bodyBudget + 1) + forSchranke a.lower a.upper := by
    rw [show bodyBudget + 2 = (bodyBudget + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  exact ⟨cost, out, by omega, walk, exit⟩

end Gabbro.Core.Beobachtung
