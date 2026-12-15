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

/-- Successor shadow at an environment receive: the shadow does not move. -/
theorem r309stale_shadow_succ_env {M : CodeModel} {k : Nat} {m : Msg}
    (hlab : ((r309staleTr (M := M))[k]?).map Prod.fst =
      some (some (.env (.recv 0 m)))) :
    shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) (k + 1) 0 =
      shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) k 0 := by
  simp only [shadowOf, hlab]

/-- Successor shadow at the constant of the stale run. -/
theorem r309stale_shadow_succ_const {M : CodeModel} {k : Nat} {r : Option Step}
    {v : Bool} {d : Nat} {cell : Nat} {w : Nat} {rd : Bool}
    (hlab : ((r309staleTr (M := M))[k]?).map Prod.fst =
      some (some (.act 0 r v d cell w rd)))
    (hins : (M.code r309stale).instr
      ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).pc =
      some (.const 3 7)) :
    shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) (k + 1) 0 =
      (shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) k 0).step
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).pc (.const 3 7)
        ((M.code r309stale).joinAt ((preState (r309staleU0 (M := M))
          (r309staleTr (M := M)) k).ctl 0).pc)
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) (k + 1)).ctl 0).lab
        (fun m => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).msg m
          |>.toList)
        none
        (Instr.memWords (.const 3 7)
          (fun q => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).cap q
            |>.loc)
          ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).addr)
        ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64) := by
  simp only [shadowOf, hlab, hins, if_true]

/-- Successor shadow at the ask of the stale run. -/
theorem r309stale_shadow_succ_ask {M : CodeModel} {k : Nat} {r : Option Step}
    {v : Bool} {d : Nat} {cell : Nat} {w : Nat} {rd : Bool}
    (hlab : ((r309staleTr (M := M))[k]?).map Prod.fst =
      some (some (.act 0 r v d cell w rd)))
    (hins : (M.code r309stale).instr
      ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).pc =
      some (.ask 3)) :
    shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) (k + 1) 0 =
      (shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) k 0).step
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).pc (.ask 3)
        ((M.code r309stale).joinAt ((preState (r309staleU0 (M := M))
          (r309staleTr (M := M)) k).ctl 0).pc)
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) (k + 1)).ctl 0).lab
        (fun m => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).msg m
          |>.toList)
        none
        (Instr.memWords (.ask 3)
          (fun q => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).cap q
            |>.loc)
          ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).addr)
        ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64) := by
  simp only [shadowOf, hlab, hins, if_true]

/-- Successor shadow at a take of the stale run. -/
theorem r309stale_shadow_succ_take {M : CodeModel} {k : Nat} {r : Option Step}
    {v : Bool} {d : Nat} {cell : Nat} {w : Nat} {rd : Bool}
    (hlab : ((r309staleTr (M := M))[k]?).map Prod.fst =
      some (some (.act 0 r v d cell w rd)))
    (hins : (M.code r309stale).instr
      ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).pc =
      some (.take 9 3)) :
    shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) (k + 1) 0 =
      (shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) k 0).step
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).pc (.take 9 3)
        ((M.code r309stale).joinAt ((preState (r309staleU0 (M := M))
          (r309staleTr (M := M)) k).ctl 0).pc)
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) (k + 1)).ctl 0).lab
        (fun m => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).msg m
          |>.toList)
        (some (((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).reg 3,
          newestReceived (preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ref 0
            (((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).reg 3)))
        (Instr.memWords (.take 9 3)
          (fun q => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).cap q
            |>.loc)
          ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).addr)
        ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64) := by
  simp only [shadowOf, hlab, hins, if_true]

/-- Successor shadow at the payload read of the stale run. -/
theorem r309stale_shadow_succ_payload {M : CodeModel} {k : Nat} {r : Option Step}
    {v : Bool} {d : Nat} {cell : Nat} {w : Nat} {rd : Bool}
    (hlab : ((r309staleTr (M := M))[k]?).map Prod.fst =
      some (some (.act 0 r v d cell w rd)))
    (hins : (M.code r309stale).instr
      ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).pc =
      some (.msgPayload 4 9)) :
    shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) (k + 1) 0 =
      (shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) k 0).step
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).pc (.msgPayload 4 9)
        ((M.code r309stale).joinAt ((preState (r309staleU0 (M := M))
          (r309staleTr (M := M)) k).ctl 0).pc)
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) (k + 1)).ctl 0).lab
        (fun m => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).msg m
          |>.toList)
        none
        (Instr.memWords (.msgPayload 4 9)
          (fun q => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).cap q
            |>.loc)
          ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).addr)
        ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64) := by
  simp only [shadowOf, hlab, hins, if_true]

end Gabbro.Core.Goal.M1.RefNamed
