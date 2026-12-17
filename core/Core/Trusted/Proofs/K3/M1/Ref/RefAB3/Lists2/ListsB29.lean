module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB28
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB30
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuter (NV:230) on the crash-scoped text `rB11`: context
  `0` allocates base `0`, generation `0`, spawns context `1`, a crash
  intervenes, context `0` runs its segment again and spawns context
  `1` again, and context `1` frees the empty handle (base `0`,
  generation `0`) of its fresh start (`CrashScoped`, index `33`).
-/
/-- NV:230 index `33` (`CrashScoped`): the free of `rB11` by context
    `1` after the crash uses the cell created at base `0`,
    generation `0` before the crash. -/
theorem k3m1_nv230_j33 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts rB11 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 33 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  set h' : Hw := { h with crashes := true } with hh'def
  have hplat' : h'.PlatformOk :=
    platformOk_with hplat false false true false false (fun _ => true)
  have hblind' : h'.blindHost = false := hblind
  have hholds' : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 32] : List Nat), (catalogue i).holds h' := by
    intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact hholds 3 List.mem_cons_self
        | exact hholds 5 (List.mem_cons_of_mem _ List.mem_cons_self)
        | exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        | exact hholds 10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
        | exact hholds 12 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        | exact hholds 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))))
        | exact hholds 32 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hdur : ∀ ins w v, h'.dur ins w v = 1 := fun ins w v => by
    show h.dur ins w v = 1; rw [hdurE]
  have htouch : ∀ w ins t, h'.touch w ins t = 0 := fun w ins t => by
    show h.touch w ins t = 0; rw [htouchE]
  have tcell : ∀ d, h'.timingCell d = 0 := fun d => by
    show h.timingCell d = 0; rw [htcellE]
  have hrow : ∀ i ∈ rowsOfText rB11, (catalogue i).holds h' := by
    intro i hi
    have h1 : rowsOfText rB11 = [] := by
      show rowsOfText (printTextOf rB11D rB11S) = []
      rw [rowsOfText_printTextOf rB11_declPrintable rB11_textOk rB11_ne]
      simp only [rB11D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi; exact absurd hi List.not_mem_nil
  have hos : osOfText rB11 = 0 := by
    show osOfText (printTextOf rB11D rB11S) = 0
    rw [osOfText_printTextOf rB11_declPrintable rB11_textOk rB11_ne]; rfl
  have hrowsH : M.rowsHold rB11 h' :=
    rowsHold_printHeader hE rB11_declPrintable rB11_textOk rB11_ne hplat' hblind'
      hholds' hrow hos
  have hcode : M.code rB11 = elaborateText rB11 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf rB11D rB11S) = []
      rw [devicesOfText_printTextOf rB11_declPrintable rB11_textOk rB11_ne]; rfl)
  have hpc0 : (TCtl.init (M.code rB11) 0).pc = 1 := by
    show (M.code rB11).entry 0 = 1; rw [hcode]
    exact entry_printTextOf_default rB11_declPrintable rB11_textOk rB11_ne 0 (by rfl)
  have hpc1 : (TCtl.init (M.code rB11) 1).pc = 7 := by
    show (M.code rB11).entry 1 = 7
    rw [hcode]; exact entry_printTextOf rB11_declPrintable rB11_textOk rB11_ne 1
  have hinstr0 : (M.code rB11).instr (TCtl.init (M.code rB11) 0).pc =
      some (.const 0 512) := by
    rw [hpc0, hcode]; have h0 := elaborateText_printTextOf_instr rB11_textOk rB11_ne (i := 0)
      (s := .const (.num 0) 512) (by simp only [rB11S, List.getElem?_cons_zero])
    simpa only [rB11, elaborateStmt, elaborateOperand, show rB11D.length + 0 = 1 from rfl] using h0
  set t1 : TCtl := ((((TCtl.init (M.code rB11) 0).atJoin (M.code rB11).joinAt).put 0 512
    ((TCtl.init (M.code rB11) 0).atJoin (M.code rB11).joinAt).ctlLab).next) with ht1def
  have hpc1' : t1.pc = 2 := by show (TCtl.init (M.code rB11) 0).pc + 1 = 2; rw [hpc0]
  have hinstr1 : (M.code rB11).instr t1.pc =
      some (.allocS 1 3 0 0 0 0 (fun _ => some (0, 1)) false) := by
    rw [hpc1', hcode]
    have h0 := elaborateText_printTextOf_instr rB11_textOk rB11_ne (i := 1)
      (s := .allocS (.num 1) (.num 3) (.num 0) 0 0 0 false)
      (by simp only [rB11S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB11, elaborateStmt, elaborateOperand, show rB11D.length + 1 = 2 from rfl] using h0
  set t2 : TCtl := ({ (t1.atJoin (M.code rB11).joinAt) with
    cap := fun r => if r = 1 then (⟨0, 0, true⟩ : Handle)
      else (t1.atJoin (M.code rB11).joinAt).cap r,
    capLab := fun r => if r = 1 then
        joinLabel (joinLabel ((t1.atJoin (M.code rB11).joinAt).lab 0)
          ((t1.atJoin (M.code rB11).joinAt).ctlLab)) (xCrashB11.shapeAt 2)
      else (t1.atJoin (M.code rB11).joinAt).capLab r,
    pc := (t1.atJoin (M.code rB11).joinAt).pc + 1 }).put 3 1
    (joinLabel (joinLabel ((t1.atJoin (M.code rB11).joinAt).lab 0)
      ((t1.atJoin (M.code rB11).joinAt).ctlLab)) (xCrashB11.shapeAt 2)) with ht2def
  have hpc2 : t2.pc = 3 := by show (TCtl.init (M.code rB11) 0).pc + 1 + 1 = 3; rw [hpc0]
  have hreg3t2 : ((t2).atJoin (M.code rB11).joinAt).reg 3 ≠ 0 := by
    show t2.reg 3 ≠ 0
    rw [ht2def]; simp only [TCtl.put, ↓reduceIte]; omega
  set t2b : TCtl := (t2.atJoin (M.code rB11).joinAt).branched 3 5 with ht2bdef
  have hpc2b : t2b.pc = 5 := rfl
  have hinstrB : (M.code rB11).instr t2.pc = some (.branch 3 5) := by
    rw [hpc2, hcode]
    have h0 := elaborateText_printTextOf_instr rB11_textOk rB11_ne (i := 2) (s := .branch (.num 3) 5)
      (by simp only [rB11S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB11, elaborateStmt, elaborateOperand, show rB11D.length + 2 = 3 from rfl] using h0
  have hinstr2 : (M.code rB11).instr t2b.pc = some (.const 2 1) := by
    rw [hpc2b, hcode]
    have h0 := elaborateText_printTextOf_instr rB11_textOk rB11_ne (i := 4) (s := .const (.num 2) 1)
      (by simp only [rB11S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB11, elaborateStmt, elaborateOperand, show rB11D.length + 4 = 5 from rfl] using h0
  set t3 : TCtl := (((t2b.atJoin (M.code rB11).joinAt).put 2 1
    (t2b.atJoin (M.code rB11).joinAt).ctlLab).next) with ht3def
  have hpc3 : t3.pc = 6 := by show t2b.pc + 1 = 6; rw [hpc2b]
  have hinstr3 : (M.code rB11).instr t3.pc = some (.spawn 2 0) := by
    rw [hpc3, hcode]
    have h0 := elaborateText_printTextOf_instr rB11_textOk rB11_ne (i := 5) (s := .spawn (.num 2) 0)
      (by simp only [rB11S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB11, elaborateStmt, elaborateOperand, show rB11D.length + 5 = 6 from rfl] using h0
  have hinstrFree : (M.code rB11).instr (TCtl.init (M.code rB11) 1).pc =
      some (.free 1) := by
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr rB11_textOk rB11_ne (i := 6) (s := .free (.num 1))
      (by simp only [rB11S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB11, elaborateStmt, elaborateOperand, show rB11D.length + 6 = 7 from rfl] using h0
  have hreg0 : (t1.atJoin (M.code rB11).joinAt).reg 0 = 512 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, ↓reduceIte,
      show (512 : Nat) % 2 ^ 64 = 512 from rfl]
<<<<<<< HEAD
  have hlab0 : (t1.atJoin (M.code rB11).joinAt).lab 0 = 0 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, ↓reduceIte, TCtl.init, TCtl.ctlLab,
      List.filter_nil, List.foldl_nil]
  have hctlLab1 : (t1.atJoin (M.code rB11).joinAt).ctlLab = 0 := by
    rw [ht1def]
    simp only [TCtl.next, TCtl.atJoin, TCtl.put, TCtl.ctlLab, TCtl.init,
      List.filter_nil, List.foldl_nil]
=======
  have hlab0 : (t1.atJoin (M.code rB11).joinAt).lab 0 = 0 := rfl
  have hctl0 : (t1.atJoin (M.code rB11).joinAt).ctlLab = 0 := rfl
  have hshape2 : xCrashB11.shapeAt 2 = 0 := rfl; have hshape15 : xCrashB11.shapeAt 15 = 0 := rfl
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
  have hemits1 : Emits xCrashB11 h' (fun ins' => h'.dur ins' 0 (t1.view ins')) 0 2
      (t1.atJoin (M.code rB11).joinAt) (.allocS 1 3 0 0 0 0 (fun _ => some (0, 1)) false)
      allocEv16 t2 := by
    convert Emits.allocS (x := xCrashB11) (hw := h')
      (dur := fun ins' => h'.dur ins' 0 (t1.view ins')) (c := 0) (i := 2)
      (t := (t1.atJoin (M.code rB11).joinAt)) 1 3 0 0 0 0 (fun _ => some (0, 1)) false 0 0 0
      (crashB11_dom 2) (by rw [hreg0]; omega) (fun _ _ => rfl)
      (by rw [hreg0]; have h512 := pow64_ge_512; omega)
<<<<<<< HEAD
      (by
        intro b n hc; rw [show xCrashB11.durRegion = none from rfl] at hc; cases hc)
      rfl using 2
    simp only [allocEv16, hdur, hreg0, hlab0, hctlLab1, cellKindOf, CellKind.withExec,
      joinLabel_zero_right, joinLabel_zero_left, show xCrashB11.shapeAt 2 = 0 from rfl]
=======
      (by intro b n hc; rw [show xCrashB11.durRegion = none from rfl] at hc; cases hc) rfl using 2
    all_goals simp only [allocEv16, hdur, hreg0, cellKindOf, CellKind.withExec, hlab0,
      hctl0, hshape2, joinLabel, Nat.or_zero, Nat.zero_or]
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
  have hemitsSpawn : Emits xCrashB11 h' (fun ins' => h'.dur ins' 0 (t3.view ins')) 0 9
      (t3.atJoin (M.code rB11).joinAt) (.spawn 2 0) spawnEvB11
      ((t3.atJoin (M.code rB11).joinAt).next) :=
    Emits.spawn 2 0
  set t2post : TCtl := ({ (t1.atJoin (M.code rB11).joinAt) with
    cap := fun r => if r = 1 then (⟨0, 1, true⟩ : Handle)
      else (t1.atJoin (M.code rB11).joinAt).cap r,
    capLab := fun r => if r = 1 then
        joinLabel (joinLabel ((t1.atJoin (M.code rB11).joinAt).lab 0)
          ((t1.atJoin (M.code rB11).joinAt).ctlLab)) (xCrashB11.shapeAt 15)
      else (t1.atJoin (M.code rB11).joinAt).capLab r,
    pc := (t1.atJoin (M.code rB11).joinAt).pc + 1 }).put 3 1
    (joinLabel (joinLabel ((t1.atJoin (M.code rB11).joinAt).lab 0)
      ((t1.atJoin (M.code rB11).joinAt).ctlLab)) (xCrashB11.shapeAt 15)) with ht2postdef
  have hpc2post : t2post.pc = 3 := by show (TCtl.init (M.code rB11) 0).pc + 1 + 1 = 3; rw [hpc0]
  have hreg3t2post : ((t2post).atJoin (M.code rB11).joinAt).reg 3 ≠ 0 := by
    show t2post.reg 3 ≠ 0
    rw [ht2postdef]; simp only [TCtl.put, ↓reduceIte]; omega
  set t2postB : TCtl := (t2post.atJoin (M.code rB11).joinAt).branched 3 5 with ht2postBdef
  have hpc2postB : t2postB.pc = 5 := rfl
  have hinstrBpost : (M.code rB11).instr t2post.pc = some (.branch 3 5) := by
    rw [hpc2post, hcode]
    have h0 := elaborateText_printTextOf_instr rB11_textOk rB11_ne (i := 2) (s := .branch (.num 3) 5)
      (by simp only [rB11S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB11, elaborateStmt, elaborateOperand, show rB11D.length + 2 = 3 from rfl] using h0
  set t3post : TCtl := (((t2postB.atJoin (M.code rB11).joinAt).put 2 1
    (t2postB.atJoin (M.code rB11).joinAt).ctlLab).next) with ht3postdef
  have hinstr2post : (M.code rB11).instr t2postB.pc = some (.const 2 1) := by
    rw [hpc2postB, hcode]
    have h0 := elaborateText_printTextOf_instr rB11_textOk rB11_ne (i := 4) (s := .const (.num 2) 1)
      (by simp only [rB11S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB11, elaborateStmt, elaborateOperand, show rB11D.length + 4 = 5 from rfl] using h0
  have hinstr3post : (M.code rB11).instr t3post.pc = some (.spawn 2 0) := by
    have hpc3post : t3post.pc = 6 := by
      show t2postB.pc + 1 = 6
      rw [hpc2postB]
    rw [hpc3post, hcode]
    have h0 := elaborateText_printTextOf_instr rB11_textOk rB11_ne (i := 5) (s := .spawn (.num 2) 0)
      (by simp only [rB11S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB11, elaborateStmt, elaborateOperand, show rB11D.length + 5 = 6 from rfl] using h0
  have hemits1post : Emits xCrashB11 h' (fun ins' => h'.dur ins' 0 (t1.view ins')) 0 15
      (t1.atJoin (M.code rB11).joinAt) (.allocS 1 3 0 0 0 0 (fun _ => some (0, 1)) false)
      allocEvB11 t2post := by
    convert Emits.allocS (x := xCrashB11) (hw := h')
      (dur := fun ins' => h'.dur ins' 0 (t1.view ins')) (c := 0) (i := 15)
      (t := (t1.atJoin (M.code rB11).joinAt)) 1 3 0 0 0 0 (fun _ => some (0, 1)) false 0 1 0
      (crashB11_dom 15) (by rw [hreg0]; omega) (fun _ _ => rfl)
      (by rw [hreg0]; have h512 := pow64_ge_512; omega)
<<<<<<< HEAD
      (by
        intro b n hc; rw [show xCrashB11.durRegion = none from rfl] at hc; cases hc)
      rfl using 2
    simp only [allocEvB11, hdur, hreg0, hlab0, hctlLab1, cellKindOf, CellKind.withExec,
      joinLabel_zero_right, joinLabel_zero_left, show xCrashB11.shapeAt 15 = 0 from rfl]
=======
      (by intro b n hc; rw [show xCrashB11.durRegion = none from rfl] at hc; cases hc) rfl using 2
    all_goals simp only [allocEvB11, hdur, hreg0, cellKindOf, CellKind.withExec, hlab0,
      hctl0, hshape15, joinLabel, Nat.or_zero, Nat.zero_or]
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
  have hemitsSpawnPost : Emits xCrashB11 h' (fun ins' => h'.dur ins' 0 (t3post.view ins')) 0 22
      (t3post.atJoin (M.code rB11).joinAt) (.spawn 2 0) spawnEvB11
      ((t3post.atJoin (M.code rB11).joinAt).next) :=
    Emits.spawn 2 0
  have hemitsFree : Emits xCrashB11 h'
      (fun ins' => h'.dur ins' 0 ((TCtl.init (M.code rB11) 1).view ins')) 1 25
      ((TCtl.init (M.code rB11) 1).atJoin (M.code rB11).joinAt) (.free 1) freeEvB11
      (((TCtl.init (M.code rB11) 1).atJoin (M.code rB11).joinAt).next) := by
    have hcell : xCrashB11.CellLabel noHandle 0 :=
<<<<<<< HEAD
      Or.inl ⟨2, 512, 0, .data, 0, ⟨0, 1, (fun _ => some (0, 1)), 0, rfl⟩⟩
    have h0 := Emits.free (x := xCrashB11) (hw := h')
      (dur := fun ins' => h'.dur ins' 0 ((TCtl.init (M.code rB11) 1).view ins')) (c := 1) (i := 25)
      (t := ((TCtl.init (M.code rB11) 1).atJoin (M.code rB11).joinAt)) 1 0 hcell
    convert h0 using 2
=======
      Or.inl ⟨2, 512, 0, .data, 0, ⟨0, 1, fun _ => some (0, 1), 0, rfl⟩⟩
    convert Emits.free (x := xCrashB11) (hw := h')
      (dur := fun ins' => h'.dur ins' 0 ((TCtl.init (M.code rB11) 1).view ins')) (c := 1) (i := 25)
      (t := ((TCtl.init (M.code rB11) 1).atJoin (M.code rB11).joinAt)) 1 0 hcell using 2
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
    simp only [freeEvB11, hdur, TCtl.atJoin, TCtl.init, TCtl.ctlLab, List.filter_nil,
      List.foldl_nil, joinLabel, Nat.or_zero, Nat.zero_or]
  have hthread0 : Thread xCrashB11 (M.code rB11) h' 0 (TCtl.init (M.code rB11) 0)
      ((idxFrom 0 [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN,
          touchEvN, spawnEvB11, tickEvN, touchEvN]) ++ [(12, Ev.crash)] ++
        (idxFrom 13 [tickEvN, touchEvN, allocEvB11, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN,
          touchEvN, spawnEvB11, tickEvN, touchEvN])) :=
    thread_silent_tick_touch0 rfl hinstr0 (Silent.const 0 512) (crashB11_dom 0) rfl (hdur _ _ _) rfl
      (htouch _ _ _) (tcell 0)
      (thread_emit_tick_touch0 rfl hinstr1 hemits1 (crashB11_dom 2) (crashB11_uarch3 (hw := h') tcell) (hdur _ _ _) rfl
        (htouch _ _ _) (tcell 0)
        (thread_silent_tick_touch0 rfl hinstrB (Silent.branchTaken 3 5 hreg3t2) (crashB11_dom 5)
          (crashB11_uarch6 (hw := h') tcell) (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
          (thread_silent_tick_touch0 rfl hinstr2 (Silent.const 2 1) (crashB11_dom 7)
            (crashB11_uarch8 (hw := h') tcell) (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
            (thread_emit_tick_touch0 rfl hinstr3 hemitsSpawn (crashB11_dom 9)
              (crashB11_uarch10 (hw := h') tcell) (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
              (Thread.crash
                (thread_silent_tick_touch0 rfl hinstr0 (Silent.const 0 512) (crashB11_dom 13)
                  (crashB11_uarch14 (hw := h') tcell) (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
                  (thread_emit_tick_touch0 rfl hinstr1 hemits1post (crashB11_dom 15)
                    (crashB11_uarch16 (hw := h') tcell) (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
                    (thread_silent_tick_touch0 rfl hinstrBpost (Silent.branchTaken 3 5 hreg3t2post)
                      (crashB11_dom 18) (crashB11_uarch19 (hw := h') tcell) (hdur _ _ _) rfl
                      (htouch _ _ _) (tcell 0)
                      (thread_silent_tick_touch0 rfl hinstr2post (Silent.const 2 1) (crashB11_dom 20)
                        (crashB11_uarch21 (hw := h') tcell) (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
                        (thread_emit_tick_touch0 rfl hinstr3post hemitsSpawnPost (crashB11_dom 22)
                          (crashB11_uarch23 (hw := h') tcell) (hdur _ _ _) rfl (htouch _ _ _)
                          (tcell 0) (Thread.done _)))))))))))
  have hthread1 : Thread xCrashB11 (M.code rB11) h' 1 (TCtl.init (M.code rB11) 1)
      ([(12, Ev.crash)] ++ (idxFrom 25 [freeEvB11, tickEvB11, touchEvB11])) :=
    Thread.crash (thread_emit_tick_touch1 rfl hinstrFree hemitsFree crashB11_dom1_21
      (crashB11_uarch26 (hw := h') tcell) (hdur _ _ _) rfl (htouch _ _ _) (tcell 0)
      (Thread.done _))
  have houtall : ∀ c, (M.decl rB11).outside c = false := by
    intro c; show (Decl.ofText (printTextOf rB11D rB11S)).outside c = false
    rw [decl_outside_printTextOf rB11_declPrintable rB11_textOk rB11_ne]; rfl
  have hdoms : ∀ c, M.initDom rB11 c = 0 := by
    intro c; show domainsOfText rB11 c = 0
    rw [show rB11 = printTextOf rB11D rB11S from rfl,
      domainsOfText_printTextOf rB11_declPrintable rB11_textOk rB11_ne]
    rfl
  have hdurable : durableOfText rB11 = none := by
    rw [show rB11 = printTextOf rB11D rB11S from rfl,
      durableOfText_printTextOf rB11_declPrintable rB11_textOk rB11_ne]; rfl
  have hruntime : Runtime xCrashB11 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro a b s g o l kd p hc
        obtain ⟨c, du, ly, _, ha⟩ := hc
        have h2 := pow64_ge_512
        obtain ⟨-, hs, hb⟩ := crashB11_allocEv ha; omega
      · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 hc2 hne _ _
        obtain ⟨c, du, ly, _, ha1⟩ := hc1; obtain ⟨c', du', ly', _, ha2⟩ := hc2
        obtain ⟨ha1i, hs1, -⟩ := crashB11_allocEv ha1; obtain ⟨ha2i, hs2, -⟩ := crashB11_allocEv ha2
        rcases ha1i with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases ha2i with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd rfl hne
        · refine ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
          exact ⟨12, rfl,
            ofList_wellFormed_any.crashIn 12 2 rfl (by omega),
            ofList_wellFormed_any.crashOut 12 15 rfl ⟨allocEvB11, rfl⟩ (by omega)⟩
        · refine ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
          exact ⟨12, rfl,
            ofList_wellFormed_any.crashIn 12 2 rfl (by omega),
            ofList_wellFormed_any.crashOut 12 15 rfl ⟨allocEvB11, rfl⟩ (by omega)⟩
        · exact absurd rfl hne
    · intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ hne ha hb
      obtain ⟨ha1, -, -⟩ := crashB11_allocEv ha; obtain ⟨ha2, -, -⟩ := crashB11_allocEv hb
      rcases ha1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ha2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact absurd rfl hne
      · omega
      · omega
      · exact absurd rfl hne
    · intro j hh e a d w hj
      exact (crashB11_no_access hj).elim
    · intro j hh e a d w hj
      exact (crashB11_no_access hj).elim
    · intro i j c c' l r r' hi; exact (crashB11_no_lockAcquire hi).elim
    · intro j hh e a d hj
      exact (crashB11_no_access hj).elim
    · intro k i hk hi1 hik
      have hk10 : k = 12 := by
        have hc := evsCrashB11_cases hk
        rcases hc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
          ⟨rfl, hcase⟩ <;>
          first
            | rfl
            | simp only [tickEvN, touchEvN, allocEv16, allocEvB11, spawnEvB11, freeEvB11,
                tickEvB11, touchEvB11, reduceCtorEq] at hcase
      subst hk10
      by_cases hlt : i < 12
      · exact Or.inl (ofList_wellFormed_any.crashIn 12 i rfl hlt)
      · have hgt : 12 < i := by omega
        have hi24 : i < evsCrashB11.length := hi1
        refine Or.inr (ofList_wellFormed_any.crashOut 12 i rfl
          ⟨evsCrashB11[i]'hi24, ?_⟩ hgt)
        rw [ofList_event]; exact List.getElem?_eq_getElem hi24
    · intro i j c c' l hi; exact (crashB11_no_lockWait hi).elim
    · intro w₁ w₂ a₂ c₁ c₂ l r₂ hw1; exact (crashB11_no_lockWait hw1).elim
    · refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h,
        fun i j k h1 h2 => Nat.lt_trans h1 h2, ?_,
        fun i j _ _ hb => ofList_wellFormed_any.hbForward i j hb, ?_⟩
      · intro i j _ _ hij
        rcases Nat.lt_trichotomy i j with h | h | h
        · exact Or.inl h
        · exact absurd h hij
        · exact Or.inr h
      · intro j hh e a d w v hj
        exact (crashB11_no_access hj).elim
    · intro j c c' hj; exact (crashB11_no_join hj).elim
    · intro a c l r ha; exact (crashB11_no_lockAcquire ha).elim
    · intro w₁ w₂ c l hw1; exact (crashB11_no_lockWait hw1).elim
  have hexecs : M.execsB rB11 h' xCrashB11 := by
    refine ⟨⟨?_, ?_, hruntime, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact ofList_wellFormed_any
    · funext c
      show (0 : Nat) = M.initDom rB11 c
      exact (hdoms c).symm
    · intro i l v hi
      exact (crashB11_no_fault hi).elim
    · intro i _
      rfl
    · intro hm
      rw [show h'.mca = false from hmcaE] at hm; cases hm
    · intro i cell w hi
      exact (crashB11_no_noise hi).elim
    · intro i l hi
      have hce : False := by
        have hc := evsCrashB11_cases hi
        rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
          simp only [freeEvB11, tickEvB11, touchEvB11, allocEv16, allocEvB11, spawnEvB11,
            tickEvN, touchEvN, reduceCtorEq] at hcase
      exact hce.elim
    · intro c
      by_cases hc0 : c = 0
      · subst hc0
        refine ⟨(idxFrom 0 [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN,
            touchEvN, tickEvN, touchEvN, spawnEvB11, tickEvN, touchEvN]) ++ [(12, Ev.crash)] ++
          (idxFrom 13 [tickEvN, touchEvN, allocEvB11, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN]), heventsCrash0, ?_, ?_⟩
        · intro _
          refine ⟨hthread0, ?_, ?_, ?_⟩
          · intro hcontra
            exact (hcontra rfl).elim
          · intro j c₀ hs hj; exact (crashB11_no_preempt hj).elim
          · intro j c₀ hs hj; exact (crashB11_no_preempt hj).elim
        · intro hout
          rw [houtall 0] at hout; cases hout
      · by_cases hc1 : c = 1
        · subst hc1
          refine ⟨[(12, Ev.crash)] ++ (idxFrom 25 [freeEvB11, tickEvB11, touchEvB11]),
            heventsCrash1, ?_, ?_⟩
          · intro _
            refine ⟨hthread1, ?_, ?_, ?_⟩
            · intro _ p hp hpne
              rcases List.mem_append.mp hp with hp | hp
              · have hpeq : p = (12, Ev.crash) := List.mem_singleton.mp hp
                subst hpeq; exact (hpne rfl).elim
              · obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
                have hjlen : j < 3 := (List.getElem_of_getElem? hj).1
                have hevm : e ∈ [freeEvB11, tickEvB11, touchEvB11] :=
                  List.mem_of_getElem? hj
                have hevq : evsCrashB11[25 + j]? = some e := by
                  have hbound : 25 ≤ 25 + j := by omega
                  show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN,
                      touchEvN, tickEvN, touchEvN, spawnEvB11, tickEvN, touchEvN] ++ [Ev.crash] ++
                    [tickEvN, touchEvN, allocEvB11, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
                      spawnEvB11, tickEvN, touchEvN] ++
                    [freeEvB11, tickEvB11, touchEvB11])[25 + j]? = some e
                  rw [List.getElem?_append_right hbound]
                  simpa only [List.length_append, List.length_cons, List.length_nil,
                    Nat.add_sub_cancel_left] using hj
                refine ⟨22, 0, 0, rfl, ?_, ?_⟩
                · refine Hb.sw (Or.inr (Or.inr (Or.inl
                    ⟨0, 1, 0, e, by omega, rfl, hevq, ?_, ?_⟩)))
                  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                      or_false] at hevm
                    rcases hevm with rfl | rfl | rfl <;> rfl
                  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                      or_false] at hevm
                    rcases hevm with rfl | rfl | rfl <;> rfl
                · rintro ⟨k, hk, h1, -⟩
                  have hk10 : k = 12 := by
                    have hc := evsCrashB11_cases hk
                    rcases hc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
                      ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
                      ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
                      ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ |
                      ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ <;>
                      first
                        | rfl
                        | simp only [tickEvN, touchEvN, allocEv16, allocEvB11, spawnEvB11,
                            freeEvB11, tickEvB11, touchEvB11, reduceCtorEq] at hcase
                  subst hk10; exact absurd (ofList_wellFormed_any.hbForward 22 12 h1) (by omega)
            · intro j c₀ hs hj; exact (crashB11_no_preempt hj).elim
            · intro j c₀ hs hj; exact (crashB11_no_preempt hj).elim
          · intro hout
            rw [houtall 1] at hout; cases hout
        · refine ⟨[(12, Ev.crash)], heventsCrashOther hc0 hc1, ?_, ?_⟩
          · intro _
            refine ⟨Thread.crash (Thread.done _), ?_, ?_, ?_⟩
            · intro _ p hp hpne
              have hpeq : p = (12, Ev.crash) := List.mem_singleton.mp hp
              subst hpeq; exact (hpne rfl).elim
            · intro j c₀ hs hj; exact (crashB11_no_preempt hj).elim
            · intro j c₀ hs hj; exact (crashB11_no_preempt hj).elim
          · intro hout
            rw [houtall c] at hout; cases hout
    · show (none : Option (Nat × Nat)) = durableOfText rB11
      exact hdurable.symm
    · intro i c m hi; exact (crashB11_no_recv hi).elim
    · intro i hh e a d hi _; exact (crashB11_no_access hi).elim
    · intro i l v hi; exact (crashB11_no_fault hi).elim
    · intro i c base size gen owner label kind purpose du ly shp hi hout
      have hc0 : c = 0 := by
        have hc := evsCrashB11_cases hi
        rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
          ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [allocEv16, Ev.alloc.injEq] at hcase
          obtain ⟨rfl, -⟩ := hcase; rfl
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [spawnEvB11, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [allocEvB11, Ev.alloc.injEq] at hcase
          obtain ⟨rfl, -⟩ := hcase; rfl
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [spawnEvB11, reduceCtorEq] at hcase
        · simp only [tickEvN, reduceCtorEq] at hcase
        · simp only [touchEvN, reduceCtorEq] at hcase
        · simp only [freeEvB11, reduceCtorEq] at hcase
        · simp only [tickEvB11, reduceCtorEq] at hcase
        · simp only [touchEvB11, reduceCtorEq] at hcase
      subst hc0; rw [houtall 0] at hout; cases hout
  refine ⟨rB11, h', by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    rB11_wellFormed, hrowsH, (hholds 3 List.mem_cons_self), xCrashB11, hexecs, ?_⟩
  intro hg
  have h33 : CrashScoped xCrashB11 (M.decl rB11).outside (durableOfText rB11) := hg
  have hcon := h33.1 25 freeEvB11 1 ⟨0, 0, false⟩ rfl (Or.inl ⟨rfl, rfl⟩) (houtall 1)
    2 512 0 0 .data 0 ⟨0, 1, fun _ => some (0, 1), 0, rfl⟩; exact hcon ⟨12, rfl,
    ofList_wellFormed_any.crashIn 12 2 rfl (by omega),
    ofList_wellFormed_any.crashOut 12 25 rfl ⟨freeEvB11, rfl⟩ (by omega)⟩

end Gabbro.Core.Goal.M1.RefAB3
