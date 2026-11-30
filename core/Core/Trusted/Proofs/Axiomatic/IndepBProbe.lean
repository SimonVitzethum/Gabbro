module

public import Core.Trusted.Proofs.Axiomatic.IndepBEraseTakeBack
public import Core.Trusted.Proofs.Axiomatic.IndepBTakeBack
public meta import Lean.Elab.Command
import Lean.Expr

namespace IndepBProbe

open Lean Elab Lean.Elab.Command

def collect : Expr → Array Expr → Array Expr
  | .app (.app (.app (.const n _) goal) _) _, acc =>
    if n == ``of_decide_eq_true then acc.push goal else acc
  | .app f a, acc => collect f (collect a acc)
  | .lam _ _ b _, acc => collect b acc
  | .forallE _ d b _, acc => collect d (collect b acc)
  | .letE _ t v b _, acc => collect t (collect v (collect b acc))
  | .mdata _ b, acc => collect b acc
  | .proj _ _ b, acc => collect b acc
  | _, acc => acc

end IndepBProbe

open Lean Elab Lean.Elab.Command IndepBProbe in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut found : Array (String × String × Bool) := #[]
  for (name, info) in env.constants do
    let s := name.toString
    if s.contains "xErase_memory" || s.contains "xTake_memory" then
      if let some body := info.value? then
        for goal in collect body #[] do
          let head := goal.getAppFn.constName?.map toString |>.getD "?"
          found := found.push (s, head, goal.hasFVar || goal.hasLooseBVars || goal.hasMVar)
  for (s, head, hasVar) in found do
    logError m!"DECIDE {s} head={head} hasVar={hasVar}"
  logError m!"done, {found.size} of_decide nodes"
