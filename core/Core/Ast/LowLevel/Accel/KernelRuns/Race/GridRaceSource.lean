module

public import Core.Ast.LowLevel.Accel.KernelRuns.Race.GridRaceSound

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

theorem gridTagRest_eq_map (body : PerfBody) (u : Bool) :
    gridTagRest body u = body.map fun stmt => (stmt, u) := by
  induction body with
  | nil => rfl
  | cons head tail ih =>
      simp only [gridTagRest, List.map_cons, ih]

end Gabbro.Core.Ast.LowLevel.AccelRuns
