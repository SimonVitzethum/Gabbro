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
  simp only [newestReceived, r309staleU3_received]
  rfl

theorem r309staleU6_newest {M : CodeModel} :
    newestReceived (r309staleU6 (M := M)).ref 0 7 = some r309staleAnsB := by
  simp only [newestReceived, r309staleU6_received]
  rfl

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

/-- The instruction of the stale run at step `0`. -/
theorem r309stale_instr0 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r309stale).instr ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 0).ctl 0).pc =
      some (.const 3 7) := by
  rw [r309stale_pre0, r309staleU0_pc hE]
  simp only [r309stale_code hE, ↓reduceIte]

/-- The instruction of the stale run at step `1`. -/
theorem r309stale_instr1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r309stale).instr ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 1).ctl 0).pc =
      some (.ask 3) := by
  rw [r309stale_pre1, r309staleU1_pc hE]
  simp only [r309stale_code hE, ↓reduceIte, show ¬ ((2 : Nat) = 1) by omega]

/-- The instruction of the stale run at step `3`. -/
theorem r309stale_instr3 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r309stale).instr ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 3).ctl 0).pc =
      some (.take 9 3) := by
  rw [r309stale_pre3, r309staleU3_pc hE]
  simp only [r309stale_code hE, ↓reduceIte, show ¬ ((3 : Nat) = 1) by omega,
    show ¬ ((3 : Nat) = 2) by omega]

/-- The instruction of the stale run at step `4`. -/
theorem r309stale_instr4 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r309stale).instr ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 4).ctl 0).pc =
      some (.msgPayload 4 9) := by
  rw [r309stale_pre4, r309staleU4_pc hE]
  simp only [r309stale_code hE, ↓reduceIte, show ¬ ((4 : Nat) = 1) by omega,
    show ¬ ((4 : Nat) = 2) by omega, show ¬ ((4 : Nat) = 3) by omega]

/-- The instruction of the stale run at step `6`. -/
theorem r309stale_instr6 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r309stale).instr ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 6).ctl 0).pc =
      some (.take 9 3) := by
  rw [r309stale_pre6, r309staleU6_pc hE]
  simp only [r309stale_code hE, ↓reduceIte, show ¬ ((5 : Nat) = 1) by omega,
    show ¬ ((5 : Nat) = 2) by omega, show ¬ ((5 : Nat) = 3) by omega,
    show ¬ ((5 : Nat) = 4) by omega]

/-- At the store, register `4` of the shadow depends on the first answer. -/
theorem r309stale_shadow7_ans4 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 7 0).ans 4) =
      [r309staleAnsA] := by
  simp only [shadowOf, r309staleTr, r309stale_pre0, r309stale_pre1, r309stale_pre3,
    r309stale_pre4, r309stale_pre6, r309stale_instr0 hE, r309stale_instr1 hE,
    r309stale_instr3 hE, r309stale_instr4 hE, r309stale_instr6 hE, Shadow.step,
    Shadow.inAns, Shadow.at, Shadow.ctlAns, Instr.flow, Instr.memWords, Instr.memAddr,
    Shadow.empty, r309staleU3_newest, r309staleU6_newest, r309staleU3_reg3,
    r309staleU6_reg3, r309staleU4_msg9', List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, ↓reduceIte, reduceCtorEq]

/-- At the store, register `5` of the shadow depends on nothing. -/
theorem r309stale_shadow7_ans5 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 7 0).ans 5) =
      [] := by
  simp only [shadowOf, r309staleTr, r309stale_pre0, r309stale_pre1, r309stale_pre3,
    r309stale_pre4, r309stale_pre6, r309stale_instr0 hE, r309stale_instr1 hE,
    r309stale_instr3 hE, r309stale_instr4 hE, r309stale_instr6 hE, Shadow.step,
    Shadow.inAns, Shadow.at, Shadow.ctlAns, Instr.flow, Instr.memWords, Instr.memAddr,
    Shadow.empty, r309staleU3_newest, r309staleU6_newest, r309staleU3_reg3,
    r309staleU6_reg3, r309staleU4_msg9', List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, ↓reduceIte, reduceCtorEq]

/-- At the store, no branch is open in the shadow. -/
theorem r309stale_shadow7_ctl {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 7 0).ctl) =
      [] := by
  simp only [shadowOf, r309staleTr, r309stale_pre0, r309stale_pre1, r309stale_pre3,
    r309stale_pre4, r309stale_pre6, r309stale_instr0 hE, r309stale_instr1 hE,
    r309stale_instr3 hE, r309stale_instr4 hE, r309stale_instr6 hE, Shadow.step,
    Shadow.inAns, Shadow.at, Shadow.ctlAns, Instr.flow, Instr.memWords, Instr.memAddr,
    Shadow.empty, r309staleU3_newest, r309staleU6_newest, r309staleU3_reg3,
    r309staleU6_reg3, r309staleU4_msg9', List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, ↓reduceIte, reduceCtorEq]

/-- At the store, the last answer taken for question `7` is the second answer. -/
theorem r309stale_shadow7_taken {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 7 0).taken 7) =
      some r309staleAnsB := by
  simp only [shadowOf, r309staleTr, r309stale_pre0, r309stale_pre1, r309stale_pre3,
    r309stale_pre4, r309stale_pre6, r309stale_instr0 hE, r309stale_instr1 hE,
    r309stale_instr3 hE, r309stale_instr4 hE, r309stale_instr6 hE, Shadow.step,
    Shadow.inAns, Shadow.at, Shadow.ctlAns, Instr.flow, Instr.memWords, Instr.memAddr,
    Shadow.empty, r309staleU3_newest, r309staleU6_newest, r309staleU3_reg3,
    r309staleU6_reg3, r309staleU4_msg9', List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, ↓reduceIte, reduceCtorEq]

end Gabbro.Core.Goal.M1.RefNamed
