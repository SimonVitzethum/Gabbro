module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Shares296Class

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The progresses refuter over B (NV:281): the silent constant/jump loop of NV:296.
  The two-step execution neither waits (it stands at the constant) nor can be extended
  to a synchronising event, since its instructions are silent.
-/

/-- NV:281: a refused well-formed text breaking progress over B. -/
theorem k3m1_nv281 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r294 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧
      ¬ ProgressesB (M.execsB p h) (M.code p) h (fun c =>
        (M.decl p).outside c || deviceCtx p c)
        (deviceCtx p) := by
  obtain ⟨h, hplat, -, hcpuF, -, hblindH, -, -, -, -, -, -, hdurEq, htouchEq, -, htcellEq,
    hholds⟩ := refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by simp only [hdurEq]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by simp only [htouchEq]
  have htcell : ∀ d, h.timingCell d = 0 := fun d => by simp only [htcellEq]
  have hrows : M.rowsHold r294 h := by
    refine ⟨?_, hplat, ?_⟩
    · intro i hi
      rw [r294_rowsOf hE] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · have hmem7 : (7 : Nat) ∈ [3, 5, 7, 10, 12, 15] :=
          List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 List.mem_cons_self)
        exact hholds 7 hmem7
      · have hmem3 : (3 : Nat) ∈ [3, 5, 7, 10, 12, 15] := List.mem_cons_self
        exact hholds 3 hmem3
    · have hos : osOfText r294 = 0 := by
        show osOfText (printTextOf r294D r294S) = 0
        rw [osOfText_printTextOf r294_declPrintable r294_textOk r294_ne]
        rfl
      rw [hblindH, hos]
      rfl
  have houtside : ∀ c, (M.decl r294).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf r294D r294S)).outside c = false
    rw [decl_outside_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl
  refine ⟨r294, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r294_wellFormed, hrows, hcpuF, ?_⟩
  intro hprog
  have hx0 : M.execsB r294 h (Execution.ofList [] (fun _ => 0) none) :=
    execsB296_empty hE
  have hy : M.execsB r294 h x296 := execsB296 hE hdur htouch htcell
  have hExtends : (Execution.ofList [] (fun _ => 0) none).Extends x296 := by
    refine ⟨Nat.zero_le _, rfl, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i j hi _ => absurd hi (Nat.not_lt_zero i)⟩
  have hNoCrash : ∀ i, (Execution.ofList [] (fun _ => 0) none).size ≤ i →
      x296.event i ≠ some .crash := by
    intro i _ hi
    have hc := evs296_cases hi
    rcases hc with h1 | h1 <;> simp only [tickEvN, touchEvN, reduceCtorEq] at h1
  have hNotEnded : x296.NotEnded 0 := by
    intro i hi
    rcases hi with h1 | ⟨c₀, hs, h1⟩
    · have hc := evs296_cases h1
      rcases hc with h2 | h2 <;> simp only [tickEvN, touchEvN, reduceCtorEq] at h2
    · have hc := evs296_cases h1
      rcases hc with h2 | h2 <;> simp only [tickEvN, touchEvN, reduceCtorEq] at h2
  have hdev : ∀ c, deviceCtx r294 c = false := fun c => by
    simp only [deviceCtx, r294_devices, List.any_nil]
  have hprog1 := hprog.1 _ hx0 0
    (by simp only [houtside 0, hdev 0, Bool.false_or]) (Or.inl rfl) _ hy hExtends
    hNoCrash hNotEnded
  rcases hprog1 with hw | ⟨z, hzB, -, -, ⟨i, _, hadv⟩⟩
  · cases hw with
    | answer _ _ _ _ hinstr _ _ _ =>
      obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r294_code_cases hE hinstr
      · cases h1
      · cases h1
    | lock _ _ _ _ hinstr _ _ =>
      obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r294_code_cases hE hinstr
      · cases h1
      · cases h1
    | join _ _ _ _ hinstr _ _ =>
      obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r294_code_cases hE hinstr
      · cases h1
      · cases h1
    | poll _ _ _ _ hinstr _ _ _ _ _ _ _ _ _ =>
      obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r294_code_cases hE hinstr
      · cases h1
      · cases h1
    | pollAsked _ _ _ _ hinstr _ _ _ _ _ _ _ _ _ _ _ =>
      obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r294_code_cases hE hinstr
      · cases h1
      · cases h1
    | preempt _ _ _ _ hinstr _ _ =>
      obtain (⟨-, h1⟩ | ⟨-, h1⟩) := r294_code_cases hE hinstr
      · cases h1
      · cases h1
  · obtain ⟨e, hevent, hctx, hsync, -⟩ := hadv
    have hofw : e.ofHw = false := by
      cases e <;> simp_all only [Ev.synchronizes, Ev.ofHw]
    obtain ⟨-, -, -, -, -, -, -, -, hforall, -⟩ := hzB.1
    obtain ⟨evs0, hev0, hth, -⟩ := hforall 0
    have hthread := (hth (houtside 0)).1
    have hmem : (i, e) ∈ evs0 := hev0.1 i e hevent (Or.inl ⟨hctx, hofw⟩)
    have hpcInit : (TCtl.init (M.code r294) 0).pc = 1 := by
      simp only [TCtl.init, r294_entry_all hE 0]
    have hclass := (thread296_class hE houtside hthread
      (Or.inr (Or.inl hpcInit))).2 (i, e) hmem
    simp only [hdev, Bool.or_false, Bool.not_false, Bool.and_true] at hsync
    change e.synchronizes (M.decl r294).outside = false at hclass
    simp only [hsync, Bool.true_eq_false] at hclass

end Gabbro.Core.Goal.M1.RefNamed
