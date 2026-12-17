module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists3.ListsB37

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The threads of the erasure-ordered execution over machine B:
  context `0` allocates, spawns context `1` and stores; context `1`
  erases.
-/

/-- The thread of context `0` in the erasure-ordered execution. -/
theorem threadEraseB12_0 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread xEraseB12 (M.code rB12) hw 0 (TCtl.init (M.code rB12) 0)
      ((idxFrom 0 [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN,
          touchEvN, spawnEvB11, tickEvN, touchEvN]) ++
        (idxFrom 12 [storeEvB12, tickEvN, touchEvN])) := by
  have hcode : M.code rB12 = elaborateText rB12 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf rB12D rB12S) = []
      rw [devicesOfText_printTextOf rB12_declPrintable rB12_textOk rB12_ne]
      rfl)
  have hpc0 : (TCtl.init (M.code rB12) 0).pc = 1 := by
    show (M.code rB12).entry 0 = 1
    rw [hcode]
    exact entry_printTextOf_default rB12_declPrintable rB12_textOk rB12_ne 0 (by rfl)
  have hinstr0 : (M.code rB12).instr (TCtl.init (M.code rB12) 0).pc =
      some (.const 0 512) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr rB12_textOk rB12_ne (i := 0)
      (s := .const (.num 0) 512) (by simp only [rB12S, List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand,
      show rB12D.length + 0 = 1 from rfl] using h0
  set t1 : TCtl := ((((TCtl.init (M.code rB12) 0).atJoin (M.code rB12).joinAt).put 0 512
    ((TCtl.init (M.code rB12) 0).atJoin (M.code rB12).joinAt).ctlLab).next) with ht1def
  have hpc1 : t1.pc = 2 := by
    show (TCtl.init (M.code rB12) 0).pc + 1 = 2
    rw [hpc0]
  have hinstr1 : (M.code rB12).instr t1.pc =
      some (.allocS 1 3 0 0 0 0 (fun _ => some (0, 1)) false) := by
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr rB12_textOk rB12_ne (i := 1)
      (s := .allocS (.num 1) (.num 3) (.num 0) 0 0 0 false)
      (by simp only [rB12S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand,
      show rB12D.length + 1 = 2 from rfl] using h0
  have hreg0 : (t1.atJoin (M.code rB12).joinAt).reg 0 = 512 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, ↓reduceIte,
      show (512 : Nat) % 2 ^ 64 = 512 from rfl]
  have hlab0 : (t1.atJoin (M.code rB12).joinAt).lab 0 = 0 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, ↓reduceIte, TCtl.init, TCtl.ctlLab,
      List.filter_nil, List.foldl_nil]
  have hctlLab1 : (t1.atJoin (M.code rB12).joinAt).ctlLab = 0 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, TCtl.ctlLab, TCtl.init,
      List.filter_nil, List.foldl_nil]
  set t2 : TCtl := ({ (t1.atJoin (M.code rB12).joinAt) with
    cap := fun r => if r = 1 then (⟨0, 0, true⟩ : Handle)
      else (t1.atJoin (M.code rB12).joinAt).cap r,
    capLab := fun r => if r = 1 then
        joinLabel (joinLabel ((t1.atJoin (M.code rB12).joinAt).lab 0)
          ((t1.atJoin (M.code rB12).joinAt).ctlLab)) (xEraseB12.shapeAt 2)
      else (t1.atJoin (M.code rB12).joinAt).capLab r,
    pc := (t1.atJoin (M.code rB12).joinAt).pc + 1 }).put 3 1
    (joinLabel (joinLabel ((t1.atJoin (M.code rB12).joinAt).lab 0)
      ((t1.atJoin (M.code rB12).joinAt).ctlLab)) (xEraseB12.shapeAt 2)) with ht2def
  have hpc2 : t2.pc = 3 := by
    show (TCtl.init (M.code rB12) 0).pc + 1 + 1 = 3
    rw [hpc0]
  have hreg3t2 : ((t2).atJoin (M.code rB12).joinAt).reg 3 ≠ 0 := by
    show t2.reg 3 ≠ 0
    rw [ht2def]
    simp only [TCtl.put, ↓reduceIte]
    omega
  set t2b : TCtl := (t2.atJoin (M.code rB12).joinAt).branched 3 5 with ht2bdef
  have hpc2b : t2b.pc = 5 := rfl
  have hinstrB : (M.code rB12).instr t2.pc = some (.branch 3 5) := by
    rw [hpc2, hcode]
    have h0 := elaborateText_printTextOf_instr rB12_textOk rB12_ne (i := 2)
      (s := .branch (.num 3) 5)
      (by simp only [rB12S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand,
      show rB12D.length + 2 = 3 from rfl] using h0
  have hinstr2 : (M.code rB12).instr t2b.pc = some (.const 2 1) := by
    rw [hpc2b, hcode]
    have h0 := elaborateText_printTextOf_instr rB12_textOk rB12_ne (i := 4)
      (s := .const (.num 2) 1)
      (by simp only [rB12S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand,
      show rB12D.length + 4 = 5 from rfl] using h0
  set t3 : TCtl := (((t2b.atJoin (M.code rB12).joinAt).put 2 1
    ((t2b.atJoin (M.code rB12).joinAt).ctlLab)).next) with ht3def
  have hpc3 : t3.pc = 6 := by
    show t2b.pc + 1 = 6
    rw [hpc2b]
  have hinstr3 : (M.code rB12).instr t3.pc = some (.spawn 2 0) := by
    rw [hpc3, hcode]
    have h0 := elaborateText_printTextOf_instr rB12_textOk rB12_ne (i := 5)
      (s := .spawn (.num 2) 0)
      (by simp only [rB12S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand,
      show rB12D.length + 5 = 6 from rfl] using h0
  set t4 : TCtl := (((t3.atJoin (M.code rB12).joinAt).next)) with ht4def
  have hpc4 : t4.pc = 7 := by
    show t3.pc + 1 = 7
    rw [hpc3]
  have hinstr4 : (M.code rB12).instr t4.pc =
      some (.store 1 1 1 .na 0 1 none) := by
    rw [hpc4, hcode]
    have h0 := elaborateText_printTextOf_instr rB12_textOk rB12_ne (i := 6)
      (s := .store (.num 1) (.num 1) (.num 1) .na 0 1 none)
      (by simp only [rB12S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand,
      show rB12D.length + 6 = 7 from rfl, Option.map_none] using h0
  have hu3 : xEraseB12.uarchAt 3 (hw.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu5 : xEraseB12.uarchAt 5 (hw.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu8 : xEraseB12.uarchAt 8 (hw.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu11 : xEraseB12.uarchAt 11 (hw.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu7 : xEraseB12.uarchAt 7 (hw.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu10 : xEraseB12.uarchAt 10 (hw.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu13 : xEraseB12.uarchAt 13 (hw.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hlab0 : (t1.atJoin (M.code rB12).joinAt).lab 0 = 0 := rfl
  have hctl0 : (t1.atJoin (M.code rB12).joinAt).ctlLab = 0 := rfl; have hshape2 : xEraseB12.shapeAt 2 = 0 := rfl
  have hemits1 : Emits xEraseB12 hw (fun ins' => hw.dur ins' 0 (t1.view ins')) 0 2
      (t1.atJoin (M.code rB12).joinAt) (.allocS 1 3 0 0 0 0 (fun _ => some (0, 1)) false)
      allocEv16 t2 := by
    rw [ht2def]
    convert Emits.allocS (x := xEraseB12) (hw := hw)
      (dur := fun ins' => hw.dur ins' 0 (t1.view ins')) (c := 0) (i := 2)
      (t := (t1.atJoin (M.code rB12).joinAt))
      1 3 0 0 0 0 (fun _ => some (0, 1)) false 0 0 0 (eraseB12_dom 2)
      (by rw [hreg0]; omega) (fun _ _ => rfl)
      (by rw [hreg0]; have h512 := pow64_ge_512; omega)
      (by
        intro b n hc
        rw [show xEraseB12.durRegion = none from rfl] at hc
        cases hc)
      rfl using 2
<<<<<<< HEAD
    simp only [allocEv16, hdur, hreg0, hlab0, hctlLab1, cellKindOf, CellKind.withExec,
      joinLabel_zero_right, joinLabel_zero_left, show xEraseB12.shapeAt 2 = 0 from rfl]
=======
    all_goals simp only [allocEv16, hdur, hreg0, cellKindOf, CellKind.withExec, hlab0,
      hctl0, hshape2, joinLabel, Nat.or_zero, Nat.zero_or]
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
  have hemitsSpawn : Emits xEraseB12 hw (fun ins' => hw.dur ins' 0 (t3.view ins')) 0 9
      (t3.atJoin (M.code rB12).joinAt) (.spawn 2 0) spawnEvB11
      ((t3.atJoin (M.code rB12).joinAt).next) :=
    Emits.spawn 2 0
  have hemitsStore : Emits xEraseB12 hw (fun ins' => hw.dur ins' 0 (t4.view ins')) 0 12
      (t4.atJoin (M.code rB12).joinAt) (.store 1 1 1 .na 0 1 none) storeEvB12
      ((t4.atJoin (M.code rB12).joinAt).next) := by
    convert Emits.store (x := xEraseB12) (hw := hw)
      (dur := fun ins' => hw.dur ins' 0 (t4.view ins')) (c := 0) (i := 12)
      (t := (t4.atJoin (M.code rB12).joinAt))
      1 1 1 .na 0 1 none none rfl using 2
    have hj3 : (M.code rB12).joinAt 3 = some 9 := by rw [hcode]; exact rB12_joinAt3
    have hl3t2 : t2.lab 3 = 0 := by
      rw [ht2def]
      simp only [TCtl.put, ↓reduceIte, if_true, TCtl.atJoin, ht1def, TCtl.next, TCtl.put,
<<<<<<< HEAD
        TCtl.init, TCtl.ctlLab, List.filter_nil, List.foldl_nil, joinLabel_zero_right,
        show xEraseB12.shapeAt 2 = 0 from rfl]
=======
        TCtl.init, TCtl.ctlLab, List.filter_nil, List.foldl_nil, joinLabel_zero_right, hshape2]
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
    rw [ht4def, ht3def, ht2bdef, ht2def, ht1def]
    simp only [storeEvB12, hdur, joinLabel, TCtl.next, TCtl.atJoin, TCtl.branched, TCtl.put,
      TCtl.init, TCtl.addr, wrapLoc, ↓reduceIte, if_true, TCtl.ctlLab, List.filter_cons,
      List.filter_nil, List.foldl_cons, List.foldl_nil, List.find?_nil, Option.map_none,
<<<<<<< HEAD
      Option.getD_none, hj3, hpc2b, hpc3, hpc4, hl3t2, show xEraseB12.shapeAt 2 = 0 from rfl,
=======
      Option.getD_none, hj3, hpc2b, hpc3, hpc4, hl3t2, hshape2,
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      show ((some (9 : Nat)) != some 5) = true from rfl,
      show ((some (9 : Nat)) != some 6) = true from rfl,
      show ((some (9 : Nat)) != some 7) = true from rfl,
      Nat.zero_or, Nat.or_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mod, Nat.or_self,
      joinLabel_zero_right,
      show (0 : Nat) % 2 ^ 64 = 0 from rfl, show ¬ (0 : Nat) = 1 by omega,
      show ¬ (1 : Nat) = 0 by omega, show ¬ (2 : Nat) = 1 by omega,
      show ¬ (0 : Nat) = 2 by omega, show ¬ (1 : Nat) = 2 by omega,
      show ¬ (0 : Nat) = 3 by omega, show ¬ (2 : Nat) = 3 by omega,
      show ¬ (1 : Nat) = 3 by omega, show (M.code rB12).entry 0 = 1 from hpc0,
      show ((some (9 : Nat)) != some 6) = true from rfl,
      show ((some (9 : Nat)) != some 7) = true from rfl]
  exact thread_silent_tick_touch0 rfl hinstr0 (Silent.const 0 512) (eraseB12_dom 0) rfl
    (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
    (thread_emit_tick_touch0 rfl hinstr1 hemits1 (eraseB12_dom 2) hu3 (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0)
      (thread_silent_tick_touch0 rfl hinstrB (Silent.branchTaken 3 5 hreg3t2) (eraseB12_dom 5) hu5
        (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
        (thread_silent_tick_touch0 rfl hinstr2 (Silent.const 2 1) (eraseB12_dom 7) hu7
          (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
          (thread_emit_tick_touch0 rfl hinstr3 hemitsSpawn (eraseB12_dom 9) hu10
            (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
            (thread_emit_tick_touch0 rfl hinstr4 hemitsStore (eraseB12_dom 12) hu13
              (hdur _ _ _) rfl (htouch _ _ _) (tcell 0) (Thread.done _))))))

/-- The thread of context `1` in the erasure-ordered execution. -/
theorem threadEraseB12_1 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread xEraseB12 (M.code rB12) hw 1 (TCtl.init (M.code rB12) 1)
      (idxFrom 15 [eraseEvB12, tickEvB11, touchEvB11]) := by
  have hcode : M.code rB12 = elaborateText rB12 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf rB12D rB12S) = []
      rw [devicesOfText_printTextOf rB12_declPrintable rB12_textOk rB12_ne]
      rfl)
  have hpc1 : (TCtl.init (M.code rB12) 1).pc = 8 := by
    show (M.code rB12).entry 1 = 8
    rw [hcode]
    exact entry_printTextOf rB12_declPrintable rB12_textOk rB12_ne 1
  have hinstr : (M.code rB12).instr (TCtl.init (M.code rB12) 1).pc =
      some (.erase 1) := by
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr rB12_textOk rB12_ne (i := 7)
      (s := .erase (.num 1))
      (by simp only [rB12S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand,
      show rB12D.length + 7 = 8 from rfl] using h0
  have hu14 : xEraseB12.uarchAt 14 (hw.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hu16 : xEraseB12.uarchAt 16 (hw.timingCell 0) = 0 := by
    rw [tcell 0]
    rfl
  have hemits : Emits xEraseB12 hw
      (fun ins' => hw.dur ins' 0 ((TCtl.init (M.code rB12) 1).view ins')) 1 15
      ((TCtl.init (M.code rB12) 1).atJoin (M.code rB12).joinAt) (.erase 1) eraseEvB12
      (((TCtl.init (M.code rB12) 1).atJoin (M.code rB12).joinAt).next) := by
    convert Emits.erase (x := xEraseB12) (hw := hw)
      (dur := fun ins' => hw.dur ins' 0 ((TCtl.init (M.code rB12) 1).view ins'))
      (c := 1) (i := 15) (t := ((TCtl.init (M.code rB12) 1).atJoin (M.code rB12).joinAt))
      1 using 2
    simp only [eraseEvB12, hdur, TCtl.atJoin, TCtl.init]
  exact thread_emit_tick_touch1 rfl hinstr hemits eraseB12_dom1_13 hu16 (hdur _ _ _) rfl
    (htouch _ _ _) (tcell 0) (Thread.done _)

end Gabbro.Core.Goal.M1.RefAB3
