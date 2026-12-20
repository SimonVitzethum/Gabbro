module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Exec
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Acts
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290Adv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Draws
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Reach
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB

open Classical in
/-- NV:292, kind `0`: a refused well-formed text with an `ends` bound only,
    breaking the probabilistic guarantees over B. -/
theorem k3m1_nv292_k0 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r290e = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) 0 ∧
      h.cpuFaults = false ∧ h.freshRandom = false ∧ (M.decl p).random 0 = [1, 1] ∧
      ¬ ProbGuaranteesB (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated h.freshRandom 0
        (M.initDom p) := by
  obtain ⟨h0, hplat, -, hcpuF, -, hblindH, -, -, -, -, -, -, hdur, htouch, -, htc, hholds⟩ :=
    refHwExists
  set h0' : Hw := { h0 with freshRandom := false } with hh0'def
  have hholds' : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 18, 19, 20, 24, 27] : List Nat), (catalogue i).holds h0' := by
    intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hholds 3 List.mem_cons_self
    · exact hholds 5 (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hholds 10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hholds 12 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact hholds 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · exact hholds 19 (by decide)
    · exact hholds 20 (by decide)
    · exact hholds 24 (by decide)
    · exact hholds 27 (by decide)
  have hrows : M.rowsHold r290e h0' :=
    rowsHold_r290 (r290e_rowsOf hE) (r290e_os (M := M)) hplat hholds' hblindH
  have ht : ∀ c, (M.decl r290e).terminates c = false := by
    intro c
    show (Decl.ofText (printTextOf r290eD r290S)).terminates c = false
    rw [decl_terminates_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    rfl
  have hx : ∀ c, (M.decl r290e).expected c = none := by
    intro c
    show (Decl.ofText (printTextOf r290eD r290S)).expected c = none
    rw [decl_expected_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    rfl
  have hpv : ∀ q, (M.decl r290e).privacy q = none := by
    intro q
    show (Decl.ofText (printTextOf r290eD r290S)).privacy q = none
    rw [decl_privacy_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    rfl
  have hg : ∀ q, (M.decl r290e).guess q = none := by
    intro q
    show (Decl.ofText (printTextOf r290eD r290S)).guess q = none
    rw [decl_guess_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    rfl
  have hends : (M.decl r290e).ends = [(0, 10, 1, 2)] := by
    show (Decl.ofText (printTextOf r290eD r290S)).ends = [(0, 10, 1, 2)]
    rw [decl_ends_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    rfl
  have honly : ProbOnly (M.decl r290e) 0 :=
    ⟨fun hk => (hk rfl).elim, fun _ => ht, fun _ => hx, fun _ => hpv, fun _ => hg⟩
  have hexecs : ∀ n, M.execsB r290e h0' (prefixExec n) :=
    fun n => execsB_loop_prefix (r290e_code hE) r290e_outside (r290e_entry hE)
      r290e_domains r290e_durable_none (show h0'.dur = (fun _ _ _ => 1) from hdur) (show h0'.touch = (fun _ _ _ => 0) from htouch) (show h0'.timingCell = (fun _ => 0) from htc) n
  have hdom0 : M.initDom r290e = fun _ => 0 := funext r290e_domains
  have hrand : (M.decl r290e).random 0 = [1, 1] := by
    show (Decl.ofText (printTextOf r290eD r290S)).random 0 = [1, 1]
    rw [decl_random_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    simp only [r290eD, List.foldl_cons, List.foldl_nil]
    rfl
  refine ⟨r290e, h0', by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r290e_wellFormed, hrows, honly, hcpuF, rfl, hrand, ?_⟩
  intro hPG
  rw [hdom0] at hPG
  obtain ⟨-, hpos⟩ := hPG
  obtain ⟨hendsB, -, -, -, -⟩ := hpos loopAdvB
    (loopAdvB_valid hexecs) (fun _ => loopAdvB_once)
  have hb := hendsB 0 10 1 2 (by rw [hends]; exact List.mem_singleton_self _) 20
  have hp : probB (M.decl r290e) (fun _ => 0) loopAdvB
      (fun hh => StepsWithoutEndB (M.execsB r290e h0') (M.decl r290e).outside
        (fun _ => 0) 0 10 (beforeHwB hh)) 20 = 1 :=
    probB_loop_eq_one (fun h' hr' hlen =>
      stepsB_of_reached hr' hlen (Nat.le_refl 10))
  rw [hp] at hb
  norm_num at hb

open Classical in
/-- NV:292, kind `1`: a refused well-formed text with a `terminates` bound only,
    breaking the probabilistic guarantees over B. -/
theorem k3m1_nv292_k1 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r290t = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) 1 ∧
      h.cpuFaults = false ∧
      ¬ ProbGuaranteesB (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated h.freshRandom 0
        (M.initDom p) := by
  obtain ⟨h0, hplat, -, hcpuF, -, hblindH, -, -, -, -, -, -, hdur, htouch, -, htc, hholds⟩ :=
    refHwExists
  set h0' : Hw := { h0 with freshRandom := false } with hh0'def
  have hholds' : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 18, 19, 20, 24, 27] : List Nat), (catalogue i).holds h0' := by
    intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hholds 3 List.mem_cons_self
    · exact hholds 5 (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hholds 10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hholds 12 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact hholds 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · exact hholds 19 (by decide)
    · exact hholds 20 (by decide)
    · exact hholds 24 (by decide)
    · exact hholds 27 (by decide)
  have hrows : M.rowsHold r290t h0' :=
    rowsHold_r290 (r290t_rowsOf hE) (r290t_os (M := M)) hplat hholds' hblindH
  have hends : (M.decl r290t).ends = [] := by
    show (Decl.ofText (printTextOf r290tD r290S)).ends = []
    rw [decl_ends_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    rfl
  have ht : (M.decl r290t).terminates 0 = true := by
    show (Decl.ofText (printTextOf r290tD r290S)).terminates 0 = true
    rw [decl_terminates_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    rfl
  have hx : ∀ c, (M.decl r290t).expected c = none := by
    intro c
    show (Decl.ofText (printTextOf r290tD r290S)).expected c = none
    rw [decl_expected_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    rfl
  have hpv : ∀ q, (M.decl r290t).privacy q = none := by
    intro q
    show (Decl.ofText (printTextOf r290tD r290S)).privacy q = none
    rw [decl_privacy_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    rfl
  have hg : ∀ q, (M.decl r290t).guess q = none := by
    intro q
    show (Decl.ofText (printTextOf r290tD r290S)).guess q = none
    rw [decl_guess_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    rfl
  have honly : ProbOnly (M.decl r290t) 1 :=
    ⟨fun _ => hends, fun hk => (hk rfl).elim, fun _ => hx, fun _ => hpv, fun _ => hg⟩
  have hexecs : ∀ n, M.execsB r290t h0' (prefixExec n) :=
    fun n => execsB_loop_prefix (r290t_code hE) r290t_outside (r290t_entry hE)
      r290t_domains r290t_durable_none (show h0'.dur = (fun _ _ _ => 1) from hdur) (show h0'.touch = (fun _ _ _ => 0) from htouch) (show h0'.timingCell = (fun _ => 0) from htc) n
  have hdom0 : M.initDom r290t = fun _ => 0 := funext r290t_domains
  refine ⟨r290t, h0', by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r290t_wellFormed, hrows, honly, hcpuF, ?_⟩
  intro hPG
  rw [hdom0] at hPG
  obtain ⟨-, hpos⟩ := hPG
  obtain ⟨-, htermB, -, -, -⟩ := hpos loopAdvB
    (loopAdvB_valid hexecs) (fun _ => loopAdvB_once)
  obtain ⟨n, hn⟩ := htermB 0 ht (1 / 2) (by norm_num)
  have hb := hn (2 * n)
  have hp : probB (M.decl r290t) (fun _ => 0) loopAdvB
      (fun hh => StepsWithoutEndB (M.execsB r290t h0') (M.decl r290t).outside
        (fun _ => 0) 0 n (beforeHwB hh)) (2 * n) = 1 :=
    probB_loop_eq_one (fun h' hr' hlen =>
      stepsB_of_reached hr' hlen (Nat.le_refl n))
  rw [hp] at hb
  norm_num at hb

open Classical in
/-- NV:292, kind `2`: a refused well-formed text with an `expected` bound only,
    breaking the probabilistic guarantees over B. -/
theorem k3m1_nv292_k2 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r290x = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) 2 ∧
      h.cpuFaults = false ∧
      ¬ ProbGuaranteesB (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated h.freshRandom 0
        (M.initDom p) := by
  obtain ⟨h0, hplat, -, hcpuF, -, hblindH, -, -, -, -, -, -, hdur, htouch, -, htc, hholds⟩ :=
    refHwExists
  set h0' : Hw := { h0 with freshRandom := false } with hh0'def
  have hholds' : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 18, 19, 20, 24, 27] : List Nat), (catalogue i).holds h0' := by
    intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hholds 3 List.mem_cons_self
    · exact hholds 5 (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hholds 10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hholds 12 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact hholds 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · exact hholds 19 (by decide)
    · exact hholds 20 (by decide)
    · exact hholds 24 (by decide)
    · exact hholds 27 (by decide)
  have hrows : M.rowsHold r290x h0' :=
    rowsHold_r290 (r290x_rowsOf hE) (r290x_os (M := M)) hplat hholds' hblindH
  have hends : (M.decl r290x).ends = [] := by
    show (Decl.ofText (printTextOf r290xD r290S)).ends = []
    rw [decl_ends_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have ht : ∀ c, (M.decl r290x).terminates c = false := by
    intro c
    show (Decl.ofText (printTextOf r290xD r290S)).terminates c = false
    rw [decl_terminates_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have hx : (M.decl r290x).expected 0 = some 1 := by
    show (Decl.ofText (printTextOf r290xD r290S)).expected 0 = some 1
    rw [decl_expected_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have hpv : ∀ q, (M.decl r290x).privacy q = none := by
    intro q
    show (Decl.ofText (printTextOf r290xD r290S)).privacy q = none
    rw [decl_privacy_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have hg : ∀ q, (M.decl r290x).guess q = none := by
    intro q
    show (Decl.ofText (printTextOf r290xD r290S)).guess q = none
    rw [decl_guess_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have honly : ProbOnly (M.decl r290x) 2 :=
    ⟨fun _ => hends, fun _ => ht, fun hk => (hk rfl).elim, fun _ => hpv, fun _ => hg⟩
  have hexecs : ∀ n, M.execsB r290x h0' (prefixExec n) :=
    fun n => execsB_loop_prefix (r290x_code hE) r290x_outside (r290x_entry hE)
      r290x_domains r290x_durable_none (show h0'.dur = (fun _ _ _ => 1) from hdur) (show h0'.touch = (fun _ _ _ => 0) from htouch) (show h0'.timingCell = (fun _ => 0) from htc) n
  have hdom0 : M.initDom r290x = fun _ => 0 := funext r290x_domains
  refine ⟨r290x, h0', by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r290x_wellFormed, hrows, honly, hcpuF, ?_⟩
  intro hPG
  rw [hdom0] at hPG
  obtain ⟨-, hpos⟩ := hPG
  obtain ⟨-, -, hexpB, -, -⟩ := hpos loopAdvB
    (loopAdvB_valid hexecs) (fun _ => loopAdvB_once)
  have hb := hexpB 0 1 hx 4
  have he : expB (M.decl r290x) (fun _ => 0) loopAdvB
      (fun hh => ((lastExec (fun _ => 0) (beforeHwB hh)).actsOf 0 : ℚ)) 4 = 2 :=
    expB_loop_eq (fun h' hr' hlen => by
      have hcf : ∀ x ∈ h', ∀ i, x.event i ≠ some .crash ∧
          ∀ l v, x.event i ≠ some (.fault l v) := by
        intro x hx i
        obtain ⟨mm, rfl⟩ := (loopAdvB_reached hr').1 x hx
        exact ⟨fun hh => (noLoop_crash hh).elim, fun l v hh => (noLoop_fault hh).elim⟩
      rw [beforeHwB_eq_of_crashfree hcf, (loopAdvB_reached hr').2, hlen]
      show ((prefixExec (2 * 2)).actsOf 0 : ℚ) = 2
      rw [actsOf_prefixExec_even]
      norm_num)
  rw [he] at hb
  norm_num at hb

end Gabbro.Core.Goal.M1.RefNamed
