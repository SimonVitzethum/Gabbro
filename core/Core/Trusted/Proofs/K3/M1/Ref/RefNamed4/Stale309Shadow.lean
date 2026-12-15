module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Stale309States

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The shadow of the stale run of `r309stale` (NV:309) at the store: register `4`
  depends on the first answer `A`, no branch is open, and the last answer taken
  for question `7` is the second answer `B`.
-/

theorem r309stale_pre0 {M : CodeModel} :
    preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 0 = r309staleU0 (M := M) := rfl

theorem r309stale_pre1 {M : CodeModel} :
    preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 1 = r309staleU1 (M := M) := rfl

theorem r309stale_pre2 {M : CodeModel} :
    preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 2 = r309staleU2 (M := M) := rfl

theorem r309stale_pre3 {M : CodeModel} :
    preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 3 = r309staleU3 (M := M) := rfl

theorem r309stale_pre4 {M : CodeModel} :
    preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 4 = r309staleU4 (M := M) := rfl

theorem r309stale_pre5 {M : CodeModel} :
    preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 5 = r309staleU5 (M := M) := rfl

theorem r309stale_pre6 {M : CodeModel} :
    preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 6 = r309staleU6 (M := M) := rfl

theorem r309stale_pre7 {M : CodeModel} :
    preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 7 = r309staleU7 (M := M) := rfl

theorem r309staleU3_newest {M : CodeModel} :
    newestReceived (r309staleU3 (M := M)).ref 0 7 = some r309staleAnsA := by
  simp only [newestReceived, r309staleU3_received, List.filter_cons, List.filter_nil,
    decide_eq_true_eq, reduceCtorEq, ↓reduceIte, List.getLast?_some, Option.map_some]

theorem r309staleU6_newest {M : CodeModel} :
    newestReceived (r309staleU6 (M := M)).ref 0 7 = some r309staleAnsB := by
  simp only [newestReceived, r309staleU6_received, List.filter_cons, List.filter_nil,
    decide_eq_true_eq, reduceCtorEq, ↓reduceIte, List.getLast?_cons_cons, Option.map_some]

theorem r309staleU3_reg3 {M : CodeModel} :
    ((r309staleU3 (M := M)).ctl 0).reg 3 = 7 := by rfl

theorem r309staleU6_reg3 {M : CodeModel} :
    ((r309staleU6 (M := M)).ctl 0).reg 3 = 7 := by rfl

theorem r309staleU4_msg9' {M : CodeModel} :
    ((r309staleU4 (M := M)).ctl 0).msg 9 = some r309staleAnsA := r309staleU4_msg9

/-- The label of the store step of the stale run. -/
theorem r309stale_tr7_label {M : CodeModel} :
    ((r309staleTr (M := M))[7]?).map Prod.fst =
      some (some (.act 0 (some (r309staleStoreStep M (r309staleU7 (M := M)) 0))
        true 1 0 0 false)) := by
  simp only [r309staleTr, List.getElem?_cons_succ]
  rfl

end Gabbro.Core.Goal.M1.RefNamed
