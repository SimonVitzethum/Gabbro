module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Stale310Thread

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  NV:310 over B: the stale execution `x310` of `r309stale` breaks
  `AnswersCurrentB` at its store: register `4` depends on the event index `5`
  of the first answer, while the last answer taken for question `7` is the
  second answer at index `10`.
-/

/-- Planting the memory faults of the stale execution touches neither answers,
    taken answers, open branches nor handle answers: there are no faults. -/
theorem applyFaults310_proj : ∀ (i : Nat) (sh : Shadow Nat),
    (Shadow.applyFaults x310 i sh).ans = sh.ans ∧ (Shadow.applyFaults x310 i sh).taken = sh.taken ∧
    (Shadow.applyFaults x310 i sh).ctl = sh.ctl ∧ (Shadow.applyFaults x310 i sh).capAns = sh.capAns := by
  have aux : ∀ (l : List Nat) (sh : Shadow Nat),
      ((l.foldl (fun sh j => if sh.faultsTo ≤ j then
          (match x310.event j with
          | some (.fault l _) => { sh with memAns := fun w => if w = l then [x310.size] else sh.memAns w, faultsTo := j + 1 }
          | _ => { sh with faultsTo := j + 1 }) else sh) sh).ans = sh.ans ∧
      ((l.foldl (fun sh j => if sh.faultsTo ≤ j then
          (match x310.event j with
          | some (.fault l _) => { sh with memAns := fun w => if w = l then [x310.size] else sh.memAns w, faultsTo := j + 1 }
          | _ => { sh with faultsTo := j + 1 }) else sh) sh).taken = sh.taken ∧
      ((l.foldl (fun sh j => if sh.faultsTo ≤ j then
          (match x310.event j with
          | some (.fault l _) => { sh with memAns := fun w => if w = l then [x310.size] else sh.memAns w, faultsTo := j + 1 }
          | _ => { sh with faultsTo := j + 1 }) else sh) sh).ctl = sh.ctl ∧
      ((l.foldl (fun sh j => if sh.faultsTo ≤ j then
          (match x310.event j with
          | some (.fault l _) => { sh with memAns := fun w => if w = l then [x310.size] else sh.memAns w, faultsTo := j + 1 }
          | _ => { sh with faultsTo := j + 1 }) else sh) sh).capAns = sh.capAns := by
    intro l
    induction l with
    | nil => intro sh; exact ⟨rfl, rfl, rfl, rfl⟩
    | cons j l ih =>
      intro sh
      simp only [List.foldl_cons]
      split
      · split
        · exact ih _
        · exact ih _
      · exact ih _
  intro i sh
  exact aux (List.range i) sh

/-- The shadow after the constant. -/
noncomputable def shB1 {M : CodeModel} : Shadow Nat :=
  ShadowVisits.clearFor x310 0 0
    ((Shadow.applyFaults x310 0 Shadow.empty).step (tB0 (M := M)).pc (.const 3 7)
      ((M.code r309stale).joinAt (tB0 (M := M)).pc) (tB1 (M := M)).lab
      (fun m => (((tB0 (M := M)).msg m).map Prod.fst).toList) (tookB (tB0 (M := M)) (tB1 (M := M)) (.const 3 7))
      ((.const 3 7).memWords (fun r => ((tB0 (M := M)).cap r).base) (tB0 (M := M)).addr)
      (x310.size + 1) (2 ^ 64)) (.const 3 7) (tB0 (M := M)) (tB1 (M := M))

/-- The shadow after the ask. -/
noncomputable def shB2 {M : CodeModel} : Shadow Nat :=
  ShadowVisits.clearForEv x310 2 0
    ((Shadow.applyFaults x310 2 (shB1 (M := M))).step (tB1 (M := M)).pc (.ask 3)
      ((M.code r309stale).joinAt (tB1 (M := M)).pc) (tB2 (M := M)).lab
      (fun m => (((tB1 (M := M)).msg m).map Prod.fst).toList) (tookB (tB1 (M := M)) (tB2 (M := M)) (.ask 3))
      ((.ask 3).memWords (fun r => ((tB1 (M := M)).cap r).base) (tB1 (M := M)).addr)
      (x310.size + 1) (2 ^ 64)) (.ask 0 7) (.ask 3) (tB1 (M := M)) (tB2 (M := M))

/-- The shadow after the first take. -/
noncomputable def shB3 {M : CodeModel} : Shadow Nat :=
  ShadowVisits.clearFor x310 6 0
    ((Shadow.applyFaults x310 6 (shB2 (M := M))).step (tB2 (M := M)).pc (.take 9 3)
      ((M.code r309stale).joinAt (tB2 (M := M)).pc) (tB3 (M := M)).lab
      (fun m => (((tB2 (M := M)).msg m).map Prod.fst).toList) (tookB (tB2 (M := M)) (tB3 (M := M)) (.take 9 3))
      ((.take 9 3).memWords (fun r => ((tB2 (M := M)).cap r).base) (tB2 (M := M)).addr)
      (x310.size + 1) (2 ^ 64)) (.take 9 3) (tB2 (M := M)) (tB3 (M := M))

/-- The shadow after the payload read. -/
noncomputable def shB4 {M : CodeModel} : Shadow Nat :=
  ShadowVisits.clearFor x310 8 0
    ((Shadow.applyFaults x310 8 (shB3 (M := M))).step (tB3 (M := M)).pc (.msgPayload 4 9)
      ((M.code r309stale).joinAt (tB3 (M := M)).pc) (tB4 (M := M)).lab
      (fun m => (((tB3 (M := M)).msg m).map Prod.fst).toList) (tookB (tB3 (M := M)) (tB4 (M := M)) (.msgPayload 4 9))
      ((.msgPayload 4 9).memWords (fun r => ((tB3 (M := M)).cap r).base) (tB3 (M := M)).addr)
      (x310.size + 1) (2 ^ 64)) (.msgPayload 4 9) (tB3 (M := M)) (tB4 (M := M))

/-- The shadow after the second take: register `4` depends on event `5`, and
    question `7` has taken event `10`. -/
noncomputable def shB5 {M : CodeModel} : Shadow Nat :=
  ShadowVisits.clearFor x310 11 0
    ((Shadow.applyFaults x310 11 (shB4 (M := M))).step (tB4 (M := M)).pc (.take 9 3)
      ((M.code r309stale).joinAt (tB4 (M := M)).pc) (tB5 (M := M)).lab
      (fun m => (((tB4 (M := M)).msg m).map Prod.fst).toList) (tookB (tB4 (M := M)) (tB5 (M := M)) (.take 9 3))
      ((.take 9 3).memWords (fun r => ((tB4 (M := M)).cap r).base) (tB4 (M := M)).addr)
      (x310.size + 1) (2 ^ 64)) (.take 9 3) (tB4 (M := M)) (tB5 (M := M))

/-- The shadow after the store. -/
noncomputable def shB6 {M : CodeModel} : Shadow Nat :=
  ShadowVisits.clearForEv x310 13 0
    ((Shadow.applyFaults x310 13 (shB5 (M := M))).step (tB5 (M := M)).pc (.store 0 5 4 .rlx 0 8 none)
      ((M.code r309stale).joinAt (tB5 (M := M)).pc) (tB6 (M := M)).lab
      (fun m => (((tB5 (M := M)).msg m).map Prod.fst).toList)
      (tookB (tB5 (M := M)) (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none))
      ((.store 0 5 4 .rlx 0 8 none).memWords (fun r => ((tB5 (M := M)).cap r).base) (tB5 (M := M)).addr)
      (x310.size + 1) (2 ^ 64)) (.access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1)
      (.store 0 5 4 .rlx 0 8 none) (tB5 (M := M)) (tB6 (M := M))

end Gabbro.Core.Goal.M1.RefNamed
