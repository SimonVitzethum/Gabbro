module

public import Core.Trusted.Proofs.Axiomatic.IndepBEraseTakeBack
public import Core.Trusted.Proofs.Axiomatic.IndepBTakeBack
import Lean.Elab.Command

open Lean Elab Lean.Elab.Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut found : Array (String × String × Bool) := #[]
  for (name, info) in env.constants do
    let s := name.toString
    if s.contains "xErase_memory" || s.contains "xTake_memory" then
      if let some body := info.value? then
        let goals := runST fun _ => do
          let acc ← ST.mkRef (α := Array Expr) #[]
          let _ ← body.forEach' fun e => do
            if let .app (.app (.app (.const n _) goal) _) _ := e then
              if n == ``of_decide_eq_true then
                acc.modify (·.push goal)
            pure true
          acc.get
        for goal in goals do
          let head := goal.getAppFn.constName?.map toString |>.getD "?"
          found := found.push (s, head, goal.hasFVar || goal.hasLooseBVars || goal.hasMVar)
  for (s, head, hasVar) in found do
    logInfo m!"DECIDE {s} head={head} hasVar={hasVar}"
  logInfo m!"done, {found.size} of_decide nodes"
