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
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) (k + 1)).ctl 0).capLab
        (fun m => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).msg m
          |>.toList)
        none
        (Instr.memWords (.const 3 7)
          (fun q => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).cap q
            |>.loc)
          ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).addr)
        0 0 ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64) := by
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
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) (k + 1)).ctl 0).capLab
        (fun m => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).msg m
          |>.toList)
        none
        (Instr.memWords (.ask 3)
          (fun q => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).cap q
            |>.loc)
          ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).addr)
        0 0 ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64) := by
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
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) (k + 1)).ctl 0).capLab
        (fun m => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).msg m
          |>.toList)
        (some (((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).reg 3,
          newestReceived (preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ref 0
            (((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).reg 3)))
        (Instr.memWords (.take 9 3)
          (fun q => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).cap q
            |>.loc)
          ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).addr)
        ((newestReceived (preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ref 0
          (((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).reg 3)).elim
            0 Msg.label)
        0 ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64) := by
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
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) (k + 1)).ctl 0).capLab
        (fun m => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).msg m
          |>.toList)
        none
        (Instr.memWords (.msgPayload 4 9)
          (fun q => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).cap q
            |>.loc)
          ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) k).ctl 0).addr)
        0 0 ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64) := by
  simp only [shadowOf, hlab, hins, if_true]

/-- The shadow after the constant: nothing depends on an answer yet. -/
theorem r309stale_shadow1 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 1 0).ans 4) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 1 0).ans 5) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 1 0).ctl) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 1 0).taken 7) =
      none ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 1 0).capAns 0) = [] := by
  have hlab : ((r309staleTr (M := M))[0]?).map Prod.fst =
      some (some (.act 0 none false 1 0 0 false)) := rfl
  have e1 : shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 1 0 =
      (shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 0 0).step
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 0).ctl 0).pc (.const 3 7)
        ((M.code r309stale).joinAt ((preState (r309staleU0 (M := M))
          (r309staleTr (M := M)) 0).ctl 0).pc)
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 1).ctl 0).lab
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 1).ctl 0).capLab
        (fun m => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 0).ctl 0).msg m
          |>.toList)
        none
        (Instr.memWords (.const 3 7)
          (fun q => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 0).ctl 0).cap q
            |>.loc)
          ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 0).ctl 0).addr)
        0 0 ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64) :=
    r309stale_shadow_succ_const hlab (r309stale_instr0 hE)
  have e0 : shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 0 0 =
      Shadow.empty := rfl
  rw [e1, e0]
  simp only [Shadow.step, Shadow.inAns, Instr.flow, Shadow.at, Shadow.ctlAns, Shadow.empty,
    Instr.memWords, Instr.memAddr, Option.toList_none, List.flatMap_nil, List.map_nil,
    List.append_nil, List.nil_append, List.filter_nil, List.foldl_nil, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false, ↓reduceIte,
    show ¬ ((4 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 3) by omega,
    show ((3 : Nat) = 3) by rfl]
  exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro⟩

/-- The shadow after the ask: unchanged in the tracked components. -/
theorem r309stale_shadow2 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 2 0).ans 4) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 2 0).ans 5) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 2 0).ctl) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 2 0).taken 7) =
      none ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 2 0).capAns 0) = [] := by
  have hlab : ((r309staleTr (M := M))[1]?).map Prod.fst =
      some (some (.act 0 (some (r309staleAskStep M (r309staleU1 (M := M)) 0))
        true 1 0 0 false)) := rfl
  have e2 : shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 2 0 =
      (shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 1 0).step
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 1).ctl 0).pc (.ask 3)
        ((M.code r309stale).joinAt ((preState (r309staleU0 (M := M))
          (r309staleTr (M := M)) 1).ctl 0).pc)
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 2).ctl 0).lab
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 2).ctl 0).capLab
        (fun m => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 1).ctl 0).msg m
          |>.toList)
        none
        (Instr.memWords (.ask 3)
          (fun q => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 1).ctl 0).cap q
            |>.loc)
          ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 1).ctl 0).addr)
        0 0 ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64) :=
    r309stale_shadow_succ_ask hlab (r309stale_instr1 hE)
  obtain ⟨h4, h5, hctl, htaken, hcap⟩ := r309stale_shadow1 hE
  rw [e2]
  simp only [Shadow.step, Shadow.inAns, Instr.flow, Shadow.at, Shadow.ctlAns,
    Instr.memWords, Instr.memAddr, Option.toList_none, List.flatMap_nil, List.map_nil,
    List.append_nil, List.nil_append, List.filter_nil, List.foldl_nil, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false, ↓reduceIte, h4, h5, hctl, htaken, hcap,
    show ¬ ((4 : Nat) = 3) by omega]
  exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro⟩

/-- The shadow after the first receive: unchanged. -/
theorem r309stale_shadow3 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 3 0).ans 4) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 3 0).ans 5) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 3 0).ctl) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 3 0).taken 7) =
      none ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 3 0).capAns 0) = [] := by
  have hlab : ((r309staleTr (M := M))[2]?).map Prod.fst =
      some (some (.env (.recv 0 r309staleAnsA))) := rfl
  have e3 : shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 3 0 =
      shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 2 0 :=
    r309stale_shadow_succ_env hlab
  rw [e3]
  exact r309stale_shadow2 hE

/-- The shadow after the first take: question `7` has taken answer `A`. -/
theorem r309stale_shadow4 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 4 0).ans 4) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 4 0).ans 5) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 4 0).ctl) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 4 0).taken 7) =
      some r309staleAnsA ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 4 0).capAns 0) = [] := by
  have hlab : ((r309staleTr (M := M))[3]?).map Prod.fst =
      some (some (.act 0 none false 1 0 0 true)) := rfl
  have e4 : shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 4 0 =
      (shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 3 0).step
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 3).ctl 0).pc (.take 9 3)
        ((M.code r309stale).joinAt ((preState (r309staleU0 (M := M))
          (r309staleTr (M := M)) 3).ctl 0).pc)
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 4).ctl 0).lab
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 4).ctl 0).capLab
        (fun m => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 3).ctl 0).msg m
          |>.toList)
        (some (((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 3).ctl 0).reg 3,
          newestReceived (preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 3).ref 0
            (((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 3).ctl 0).reg 3)))
        (Instr.memWords (.take 9 3)
          (fun q => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 3).ctl 0).cap q
            |>.loc)
          ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 3).ctl 0).addr)
        ((newestReceived (preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 3).ref 0
          (((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 3).ctl 0).reg 3)).elim
            0 Msg.label)
        0 ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64) :=
    r309stale_shadow_succ_take hlab (r309stale_instr3 hE)
  obtain ⟨h4, h5, hctl, htaken, hcap⟩ := r309stale_shadow3 hE
  rw [e4]
  simp only [Shadow.step, Shadow.inAns, Instr.flow, Shadow.at, Shadow.ctlAns,
    Instr.memWords, Instr.memAddr, Option.toList_none, List.flatMap_nil, List.map_nil,
    List.append_nil, List.nil_append, List.filter_nil, List.foldl_nil, h4, h5, hctl, htaken, hcap,
    r309stale_pre3, r309staleU3_reg3, r309staleU3_newest, ↓reduceIte]
  exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro⟩

/-- The shadow after the payload read: register `4` depends on answer `A`. -/
theorem r309stale_shadow5 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 5 0).ans 4) =
      [r309staleAnsA] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 5 0).ans 5) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 5 0).ctl) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 5 0).taken 7) =
      some r309staleAnsA ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 5 0).capAns 0) = [] := by
  have hlab : ((r309staleTr (M := M))[4]?).map Prod.fst =
      some (some (.act 0 none false 1 0 0 false)) := rfl
  have e5 : shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 5 0 =
      (shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 4 0).step
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 4).ctl 0).pc (.msgPayload 4 9)
        ((M.code r309stale).joinAt ((preState (r309staleU0 (M := M))
          (r309staleTr (M := M)) 4).ctl 0).pc)
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 5).ctl 0).lab
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 5).ctl 0).capLab
        (fun m => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 4).ctl 0).msg m
          |>.toList)
        none
        (Instr.memWords (.msgPayload 4 9)
          (fun q => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 4).ctl 0).cap q
            |>.loc)
          ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 4).ctl 0).addr)
        0 0 ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64) :=
    r309stale_shadow_succ_payload hlab (r309stale_instr4 hE)
  obtain ⟨h4, h5, hctl, htaken, hcap⟩ := r309stale_shadow4 hE
  rw [e5]
  simp only [Shadow.step, Shadow.inAns, Instr.flow, Shadow.at, Shadow.ctlAns,
    Instr.memWords, Instr.memAddr, Option.toList_none, List.flatMap_nil, List.map_nil,
    List.append_nil, List.nil_append, List.filter_nil, List.foldl_nil, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false, ↓reduceIte, h4, h5, hctl, htaken, hcap,
    r309stale_pre4, r309staleU4_msg9', Option.toList_some, reduceCtorEq,
    show ¬ ((5 : Nat) = 4) by omega]
  exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro⟩

/-- The shadow after the second receive: unchanged. -/
theorem r309stale_shadow6 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 6 0).ans 4) =
      [r309staleAnsA] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 6 0).ans 5) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 6 0).ctl) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 6 0).taken 7) =
      some r309staleAnsA ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 6 0).capAns 0) = [] := by
  have hlab : ((r309staleTr (M := M))[5]?).map Prod.fst =
      some (some (.env (.recv 0 r309staleAnsB))) := rfl
  have e6 : shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 6 0 =
      shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 5 0 :=
    r309stale_shadow_succ_env hlab
  rw [e6]
  exact r309stale_shadow5 hE

/-- The shadow at the store: register `4` depends on `A`, question `7` has taken `B`. -/
theorem r309stale_shadow7 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 7 0).ans 4) =
      [r309staleAnsA] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 7 0).ans 5) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 7 0).ctl) = [] ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 7 0).taken 7) =
      some r309staleAnsB ∧
    ((shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 7 0).capAns 0) = [] := by
  have hlab : ((r309staleTr (M := M))[6]?).map Prod.fst =
      some (some (.act 0 none false 1 0 0 true)) := rfl
  have e7 : shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 7 0 =
      (shadowOf (M.code r309stale) (r309staleU0 (M := M)) (r309staleTr (M := M)) 6 0).step
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 6).ctl 0).pc (.take 9 3)
        ((M.code r309stale).joinAt ((preState (r309staleU0 (M := M))
          (r309staleTr (M := M)) 6).ctl 0).pc)
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 7).ctl 0).lab
        ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 7).ctl 0).capLab
        (fun m => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 6).ctl 0).msg m
          |>.toList)
        (some (((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 6).ctl 0).reg 3,
          newestReceived (preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 6).ref 0
            (((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 6).ctl 0).reg 3)))
        (Instr.memWords (.take 9 3)
          (fun q => ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 6).ctl 0).cap q
            |>.loc)
          ((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 6).ctl 0).addr)
        ((newestReceived (preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 6).ref 0
          (((preState (r309staleU0 (M := M)) (r309staleTr (M := M)) 6).ctl 0).reg 3)).elim
            0 Msg.label)
        0 ⟨2 ^ 64, 0, 2 ^ 64⟩ (2 ^ 64) :=
    r309stale_shadow_succ_take hlab (r309stale_instr6 hE)
  obtain ⟨h4, h5, hctl, htaken, hcap⟩ := r309stale_shadow6 hE
  rw [e7]
  simp only [Shadow.step, Shadow.inAns, Instr.flow, Shadow.at, Shadow.ctlAns,
    Instr.memWords, Instr.memAddr, Option.toList_none, List.flatMap_nil, List.map_nil,
    List.append_nil, List.nil_append, List.filter_nil, List.foldl_nil, h4, h5, hctl, htaken, hcap,
    r309stale_pre6, r309staleU6_reg3, r309staleU6_newest, ↓reduceIte]
  exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro⟩

end Gabbro.Core.Goal.M1.RefNamed
