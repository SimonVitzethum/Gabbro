module

public import Core.Trusted.Proofs.Axiomatic.IndepBBase
public import Core.Trusted.Proofs.Axiomatic.IndepBActive
public import Core.Trusted.Proofs.Axiomatic.IndepBCrash
public import Core.Trusted.Proofs.Axiomatic.IndepBTime
public import Core.Trusted.Proofs.Axiomatic.IndepBBarrier
public import Core.Trusted.Proofs.Axiomatic.IndepBJump
public import Core.Trusted.Proofs.Axiomatic.IndepBFlowKey
public import Core.Trusted.Proofs.Axiomatic.IndepBKey
public import Core.Trusted.Proofs.Axiomatic.IndepBEraseTakeBack
public import Core.Trusted.Proofs.Axiomatic.IndepBTakeBack
public import Core.Trusted.Proofs.Axiomatic.IndepBBudgetWF
public meta import Lean.Elab.Command
import Lean.Expr

namespace IndepBProbe

open Lean Elab Lean.Elab.Command

def collect (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := match e with
    | .app (.app (.app (.const n _) goal) _) _ =>
      if n == ``of_decide_eq_true then acc.push goal else acc
    | _ => acc
  match e with
  | .app f a => collect f (collect a acc)
  | .lam _ _ b _ => collect b acc
  | .forallE _ d b _ => collect d (collect b acc)
  | .letE _ t v b _ => collect t (collect v (collect b acc))
  | .mdata _ b => collect b acc
  | .proj _ _ b => collect b acc
  | _ => acc

end IndepBProbe

open Lean Elab Lean.Elab.Command IndepBProbe in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut found : Array (String × String × Bool) := #[]
  let mut ndecls := 0
  for (name, info) in env.constants do
    let s := name.toString
    if s.contains "Probe" then continue
    let inScope :=
      match env.getModuleIdxFor? name with
      | some idx =>
        match env.header.modules[idx]? with
        | some mod => ("IndepB" |> mod.toString.contains) || mod.toString == "Core.Trusted.Proofs.Axiomatic.IndepBProbe"
        | none => false
      | none => false
    if !inScope then continue
    ndecls := ndecls + 1
    if let some body := info.value? then
      for goal in collect body #[] do
        let head := goal.getAppFn.constName?.map toString |>.getD "?"
        found := found.push (s, head, goal.hasFVar || goal.hasLooseBVars || goal.hasMVar)
  for (s, head, hasVar) in found do
    logError m!"DECIDE {s} head={head} hasVar={hasVar}"
  logError m!"done, {found.size} of_decide nodes in {ndecls} decls"
